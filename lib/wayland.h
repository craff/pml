/* What Wayland sends with its messages: files. */
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>

typedef union { struct cmsghdr h; char b[CMSG_SPACE(4 * sizeof(int))]; } pml_wayland_files;

/* Send [n] bytes of [s], with a file that contains [m] bytes of [t]. */
static int64_t pml_wayland_send(int c, const char *s, const char *t, uint64_t n, uint64_t m) {
#ifdef __linux__
  int memfd_create(const char *, unsigned);
  int f = memfd_create("pml", 1);       /* closed by exec */
#else
  char name[] = "/tmp/pmlXXXXXX";
  int f = mkstemp(name);
  if (f >= 0) unlink(name);
#endif
  if (f < 0) return -errno;
  int e = 0;
  for (uint64_t i = 0; !e && i < m;) {
    ssize_t k = write(f, t + i, m - i);
    if (k < 0) e = errno; else i += (uint64_t)k;
  }
  pml_wayland_files u; memset(&u, 0, sizeof u);
  struct iovec v = { (void *)(uintptr_t)s, n };
  struct msghdr h; memset(&h, 0, sizeof h);
  h.msg_iov = &v; h.msg_iovlen = 1; h.msg_control = u.b; h.msg_controllen = CMSG_SPACE(sizeof(int));
  u.h.cmsg_level = SOL_SOCKET; u.h.cmsg_type = SCM_RIGHTS; u.h.cmsg_len = CMSG_LEN(sizeof(int));
  memcpy(CMSG_DATA(&u.h), &f, sizeof(int));
  ssize_t r = e ? -1 : sendmsg(c, &h, MSG_NOSIGNAL);
  if (!e && r < 0) e = errno;
  close(f);
  return e ? -(int64_t)e : (int64_t)r;
}

static int pml_wayland_file = -1;       /* the last file that was received */

static int64_t pml_wayland_receive(int c, char *t, uint64_t n) {
  pml_wayland_files u;
  struct iovec v = { t, n };
  struct msghdr h; memset(&h, 0, sizeof h);
  h.msg_iov = &v; h.msg_iovlen = 1; h.msg_control = u.b; h.msg_controllen = sizeof u.b;
  ssize_t r = recvmsg(c, &h, 0);
  if (r < 0) return -errno;
  for (struct cmsghdr *m = CMSG_FIRSTHDR(&h); m; m = CMSG_NXTHDR(&h, m))
    if (m->cmsg_level == SOL_SOCKET && m->cmsg_type == SCM_RIGHTS)
      for (size_t i = 0; CMSG_LEN((i + 1) * sizeof(int)) <= m->cmsg_len; i++) {
        if (pml_wayland_file >= 0) close(pml_wayland_file);
        memcpy(&pml_wayland_file, (char *)CMSG_DATA(m) + i * sizeof(int), sizeof(int));
      }
  return r;
}

static int64_t pml_wayland_keymap(char *t, uint64_t n) {
  int64_t r = -EBADF;
  if (pml_wayland_file >= 0) {
    r = pread(pml_wayland_file, t, n, 0);
    if (r < 0) r = -errno;
    close(pml_wayland_file); pml_wayland_file = -1;
  }
  return r;
}
