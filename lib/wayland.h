/* What Wayland sends with its messages: files. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>

typedef union { struct cmsghdr h; char b[CMSG_SPACE(4 * sizeof(int))]; } pml_wayland_files;

/* Send [n] bytes of [s] with the file [f]. */
static int64_t pml_wayland_send_file(int c, const char *s, uint64_t n, int f) {
  pml_wayland_files u; memset(&u, 0, sizeof u);
  struct iovec v = { (void *)(uintptr_t)s, n };
  struct msghdr h; memset(&h, 0, sizeof h);
  h.msg_iov = &v; h.msg_iovlen = 1; h.msg_control = u.b; h.msg_controllen = CMSG_SPACE(sizeof(int));
  u.h.cmsg_level = SOL_SOCKET; u.h.cmsg_type = SCM_RIGHTS; u.h.cmsg_len = CMSG_LEN(sizeof(int));
  memcpy(CMSG_DATA(&u.h), &f, sizeof(int));
  ssize_t r = sendmsg(c, &h, MSG_NOSIGNAL);
  return r < 0 ? -errno : r;
}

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
  int64_t r = e ? -e : pml_wayland_send_file(c, s, n, f);
  close(f);
  return r;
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

/* Send [n] bytes of [s] with one side of a pair of sockets, where another program will write. The result is the other side. */
static int pml_wayland_ask(int c, const char *s, uint64_t n) {
  int p[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, p)) return -errno;
  for (int i = 0; i < 2; i++) fcntl(p[i], F_SETFD, FD_CLOEXEC);
  fcntl(p[0], F_SETFL, O_NONBLOCK);
  int64_t r = pml_wayland_send_file(c, s, n, p[1]);
  close(p[1]);
  if (r == (int64_t)n) return p[0];
  close(p[0]);
  return r < 0 ? (int)r : -EAGAIN;
}

/* Write [n] bytes of [t] in the last file that was received. Another thread does it: the program that reads may be slow. */
struct pml_wayland_gift { int file; size_t size; char *text; };
static void *pml_wayland_write(void *a) {
  struct pml_wayland_gift *g = (struct pml_wayland_gift *)a;
  for (size_t i = 0; i < g->size;) {
    ssize_t k = write(g->file, g->text + i, g->size - i);
    if (k < 0 && errno != EINTR) break;
    if (k > 0) i += (size_t)k;
  }
  close(g->file); free(g->text); free(g);
  return 0;
}
static int pml_wayland_give(const char *t, uint64_t n) {
  int f = pml_wayland_file;
  pml_wayland_file = -1;
  if (f < 0) return -EBADF;
  struct pml_wayland_gift *g = (struct pml_wayland_gift *)malloc(sizeof *g);
  char *u = (char *)malloc(n + 1);
  pthread_t id;
  sigset_t all, old;
  if (!g || !u) { free(g); free(u); close(f); return -ENOMEM; }
  memcpy(u, t, n); g->file = f; g->size = n; g->text = u;
  /* the thread has no signal: the other program may close its side */
  sigfillset(&all); pthread_sigmask(SIG_SETMASK, &all, &old);
  int e = pthread_create(&id, 0, pml_wayland_write, g);
  pthread_sigmask(SIG_SETMASK, &old, 0);
  if (e) { close(f); free(u); free(g); return -e; }
  pthread_detach(id);
  return 0;
}
