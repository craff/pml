/* A window of macOS: the first thread owns it, and writes the events on a socket. It never calls PML, which runs in another
   thread. The functions of the system are found when the program runs: its headers are not needed. */
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

typedef struct pml_object *pml_id;
typedef struct { double x, y; } pml_point;
typedef struct { double x, y, width, height; } pml_rectangle;

struct pml_window {
  int server, client, error, ready, width, height, last_width, last_height;
  char *title;
  pml_id window, view, layer;
  const char *cursor;                   /* the form of the mouse */
  char *pasted;                         /* the text of the clipboard */
};
struct pml_picture { struct pml_window *w; char *pixels; size_t size, across, down; };

/* One window is asked at a time. */
static struct {
  pthread_mutex_t lock;
  pthread_cond_t wake;
  int started;
  void *send, *send_large;              /* to call a method; the second one when the result is a large structure */
  pml_id (*get_class)(const char *);
  pml_id (*name)(const char *);
  void (*later)(void *, void *, void (*)(void *));
  void *first_thread;                   /* the queue of the first thread */
} pml_mac = { PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0, 0, 0, 0, 0, 0, 0 };

#define PML_FIND(type, name) ((type)dlsym(RTLD_DEFAULT, name))
#define PML_SEND(result, ...) ((result (*)(pml_id, pml_id, ##__VA_ARGS__))pml_mac.send)
#define PML_NAME(s) pml_mac.name(s)
static pml_id pml_get(pml_id o, const char *m) { return PML_SEND(pml_id)(o, PML_NAME(m)); }
static void pml_set(pml_id o, const char *m, pml_id x) { PML_SEND(void, pml_id)(o, PML_NAME(m), x); }
static void pml_flag(pml_id o, const char *m, signed char x) { PML_SEND(void, signed char)(o, PML_NAME(m), x); }
static pml_rectangle pml_bounds(pml_id o) {
  return ((pml_rectangle (*)(pml_id, pml_id))pml_mac.send_large)(o, PML_NAME("bounds"));
}
static double pml_scale(struct pml_window *w) { return PML_SEND(double)(w->window, PML_NAME("backingScaleFactor")); }

/* If the socket is full, the event is lost. */
static void pml_window_event(struct pml_window *w, int kind, int a, int b, int c) {
  int32_t t[4] = { kind, a, b, c };
  if (w) { ssize_t r = send(w->server, t, sizeof t, 0); (void)r; }
}

static struct pml_window *pml_window_of(pml_id view) {
  void *v = 0;
  PML_FIND(void *(*)(pml_id, const char *, void **), "object_getInstanceVariable")(view, "pml", &v);
  return (struct pml_window *)v;
}
static void pml_mouse(pml_id view, pml_id event, int kind, int button) {
  struct pml_window *w = pml_window_of(view);
  pml_point p = PML_SEND(pml_point)(event, PML_NAME("locationInWindow"));
  double k = pml_scale(w), h = pml_bounds(view).height;
  pml_window_event(w, kind, (int)(p.x * k), (int)((h - p.y) * k), button);
}
static void pml_point_now(void *arg) { pml_get(pml_get(pml_mac.get_class("NSCursor"), ((struct pml_window *)arg)->cursor), "set"); }
/* The system puts its arrow again when the mouse comes back in the window. */
static void pml_moved(pml_id v, pml_id s, pml_id e)  { (void)s; pml_mouse(v, e, 1, 0); pml_point_now(pml_window_of(v)); }
static void pml_down1(pml_id v, pml_id s, pml_id e)  { (void)s; pml_mouse(v, e, 2, 1); }
static void pml_up1(pml_id v, pml_id s, pml_id e)    { (void)s; pml_mouse(v, e, 3, 1); }
static void pml_down2(pml_id v, pml_id s, pml_id e)  { (void)s; pml_mouse(v, e, 2, 2); }
static void pml_up2(pml_id v, pml_id s, pml_id e)    { (void)s; pml_mouse(v, e, 3, 2); }
static void pml_down3(pml_id v, pml_id s, pml_id e)  { (void)s; pml_mouse(v, e, 2, 3); }
static void pml_up3(pml_id v, pml_id s, pml_id e)    { (void)s; pml_mouse(v, e, 3, 3); }
static void pml_key(pml_id v, pml_id s, pml_id e) {
  (void)s;
  unsigned long f = PML_SEND(unsigned long)(e, PML_NAME("modifierFlags"));
  int shift = f >> 17 & 1, alt = f >> 19 & 1, command = f >> 20 & 1;
  pml_id t = pml_get(e, command ? "charactersIgnoringModifiers" : "characters");
  unsigned long n = PML_SEND(unsigned long)(t, PML_NAME("length"));
  int c = n ? PML_SEND(unsigned short, unsigned long)(t, PML_NAME("characterAtIndex:"), 0) : 0;
  if (n > 1 && c >> 10 == 0x36) c = 0x10000 + ((c & 0x3ff) << 10) + (PML_SEND(unsigned short, unsigned long)(t, PML_NAME("characterAtIndex:"), 1) & 0x3ff);
  pml_window_event(pml_window_of(v), 0, PML_SEND(unsigned short)(e, PML_NAME("keyCode")), c, shift + 2 * command + 4 * alt);
}
static signed char pml_yes(pml_id v, pml_id s) { (void)v; (void)s; return 1; }
static signed char pml_should_close(pml_id v, pml_id s, pml_id o) {
  (void)s; (void)o; pml_window_event(pml_window_of(v), 6, 0, 0, 0); return 0;
}
/* The size, or the number of pixels for the same size. */
static void pml_resized(pml_id v, pml_id s, pml_id o) {
  struct pml_window *w = pml_window_of(v); (void)s; (void)o;
  double k = pml_scale(w); pml_rectangle r = pml_bounds(v); int x = (int)(r.width * k), y = (int)(r.height * k);
  if (x == w->last_width && y == w->last_height) return;
  w->last_width = x; w->last_height = y;
  PML_SEND(void, double)(w->layer, PML_NAME("setContentsScale:"), k);
  pml_window_event(w, 5, x, y, 0);
}

static void pml_wheel(pml_id v, pml_id s, pml_id e)  {
  double d = PML_SEND(double)(e, PML_NAME("scrollingDeltaY"));
  (void)s; if (d != 0) pml_mouse(v, e, 2, d > 0 ? 4 : 5);
}
static void pml_create(void *arg) {
  struct pml_window *w = (struct pml_window *)arg;
  static pml_id view_class;
  pml_id app = pml_get(pml_mac.get_class("NSApplication"), "sharedApplication");
  if (!view_class) {
    view_class = PML_FIND(pml_id (*)(pml_id, const char *, size_t), "objc_allocateClassPair")(pml_mac.get_class("NSView"), "PmlView", 0);
    signed char (*add)(pml_id, pml_id, void *, const char *) = PML_FIND(signed char (*)(pml_id, pml_id, void *, const char *), "class_addMethod");
    PML_FIND(signed char (*)(pml_id, const char *, size_t, uint8_t, const char *), "class_addIvar")(view_class, "pml", sizeof(void *), 3, "^v");
    const struct { const char *name; void (*f)(pml_id, pml_id, pml_id); } l[] = {
      { "mouseMoved:", pml_moved }, { "mouseDragged:", pml_moved }, { "rightMouseDragged:", pml_moved }, { "otherMouseDragged:", pml_moved },
      { "mouseDown:", pml_down1 }, { "mouseUp:", pml_up1 }, { "otherMouseDown:", pml_down2 }, { "otherMouseUp:", pml_up2 },
      { "rightMouseDown:", pml_down3 }, { "rightMouseUp:", pml_up3 }, { "scrollWheel:", pml_wheel }, { "keyDown:", pml_key },
      { "windowDidResize:", pml_resized }, { "windowDidChangeBackingProperties:", pml_resized } };
    for (size_t i = 0; i < sizeof l / sizeof *l; i++) add(view_class, PML_NAME(l[i].name), (void *)l[i].f, "v@:@");
    add(view_class, PML_NAME("acceptsFirstResponder"), (void *)pml_yes, "c@:");
    add(view_class, PML_NAME("windowShouldClose:"), (void *)pml_should_close, "c@:@");
    PML_FIND(void (*)(pml_id), "objc_registerClassPair")(view_class);
  }
  pml_rectangle r = { 0, 0, (double)w->width, (double)w->height };
  /* a title, and the buttons to close, minimize and resize */
  w->window = PML_SEND(pml_id, pml_rectangle, unsigned long, unsigned long, signed char)
    (pml_get(pml_mac.get_class("NSWindow"), "alloc"), PML_NAME("initWithContentRect:styleMask:backing:defer:"), r, 15, 2, 0);
  w->view = PML_SEND(pml_id, pml_rectangle)(pml_get(view_class, "alloc"), PML_NAME("initWithFrame:"), r);
  PML_FIND(void *(*)(pml_id, const char *, void *), "object_setInstanceVariable")(w->view, "pml", w);
  w->layer = pml_get(pml_get(pml_mac.get_class("CALayer"), "layer"), "retain");
  pml_id place = PML_SEND(pml_id, const char *)(pml_mac.get_class("NSString"), PML_NAME("stringWithUTF8String:"), "topLeft");
  pml_id title = PML_SEND(pml_id, const char *)(pml_mac.get_class("NSString"), PML_NAME("stringWithUTF8String:"), w->title);
  pml_set(w->layer, "setContentsGravity:", place);
  pml_set(w->view, "setLayer:", w->layer); pml_flag(w->view, "setWantsLayer:", 1);
  if (title) pml_set(w->window, "setTitle:", title);
  pml_flag(w->window, "setReleasedWhenClosed:", 0); pml_flag(w->window, "setAcceptsMouseMovedEvents:", 1);
  pml_set(w->window, "setContentView:", w->view); pml_set(w->window, "setDelegate:", w->view);
  pml_get(w->window, "center"); pml_set(w->window, "makeFirstResponder:", w->view); pml_set(w->window, "makeKeyAndOrderFront:", 0);
  pml_flag(app, "activateIgnoringOtherApps:", 1);
  pthread_mutex_lock(&pml_mac.lock); w->ready = 1; pthread_cond_broadcast(&pml_mac.wake); pthread_mutex_unlock(&pml_mac.lock);
  pml_resized(w->view, 0, 0);
}

static void pml_free(void *info, const void *data, size_t size) { (void)info; (void)size; free((void *)(uintptr_t)data); }
static void pml_put(void *arg) {
  struct pml_picture *p = (struct pml_picture *)arg;
  void *colors = PML_FIND(void *(*)(void), "CGColorSpaceCreateDeviceRGB")();
  void *data = PML_FIND(void *(*)(void *, const void *, size_t, void (*)(void *, const void *, size_t)), "CGDataProviderCreateWithData")
    (0, p->pixels, p->size, pml_free);
  /* blue, green, red and nothing */
  void *image = PML_FIND(void *(*)(size_t, size_t, size_t, size_t, size_t, void *, uint32_t, void *, const double *, int, int32_t), "CGImageCreate")
    (p->across, p->down, 8, 32, 4 * p->across, colors, 6u | 2u << 12, data, 0, 0, 0);
  pml_id moves = pml_mac.get_class("CATransaction");
  pml_get(moves, "begin"); pml_flag(moves, "setDisableActions:", 1);
  pml_set(p->w->layer, "setContents:", (pml_id)image); pml_get(moves, "commit");
  void (*release)(void *) = PML_FIND(void (*)(void *), "CFRelease");
  if (image) release(image);
  release(data); release(colors); free(p);
}

/* The events are read on [client], if [error] is 0. */
static struct pml_window *pml_window_open(const char *title, uint64_t n, uint64_t width, uint64_t height) {
  struct pml_window *w = (struct pml_window *)calloc(1, sizeof *w);
  int s[2], yes = 1;
  w->width = (int)width; w->height = (int)height; w->cursor = "arrowCursor"; w->title = (char *)calloc(n + 1, 1); memcpy(w->title, title, n);
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, s)) { w->error = errno; return w; }
  w->server = s[0]; w->client = s[1];
  for (int i = 0; i < 2; i++) { fcntl(s[i], F_SETFL, O_NONBLOCK); fcntl(s[i], F_SETFD, FD_CLOEXEC); }
  setsockopt(s[0], SOL_SOCKET, SO_NOSIGPIPE, &yes, sizeof yes);
  pthread_mutex_lock(&pml_mac.lock);
  if (!pml_mac.started) { pml_mac.started = 1; pthread_cond_broadcast(&pml_mac.wake); }
  while (pml_mac.started == 1) pthread_cond_wait(&pml_mac.wake, &pml_mac.lock);
  if (pml_mac.started == 3) w->error = ENOSYS;
  else {
    pml_mac.later(pml_mac.first_thread, w, pml_create);
    while (!w->ready) pthread_cond_wait(&pml_mac.wake, &pml_mac.lock);
  }
  pthread_mutex_unlock(&pml_mac.lock);
  return w;
}

static int pml_window_show(struct pml_window *w, const char *pixels, uint64_t size, uint64_t across, uint64_t down) {
  struct pml_picture *p = (struct pml_picture *)malloc(sizeof *p);
  char *copy = (char *)malloc(size + 1);
  if (!p || !copy) { free(p); free(copy); return ENOMEM; }
  memcpy(copy, pixels, size);
  p->w = w; p->pixels = copy; p->size = size; p->across = across; p->down = down;
  pml_mac.later(pml_mac.first_thread, p, pml_put);
  return 0;
}

/* The form [k] of lib/pointer.pml. */
static int pml_window_point(struct pml_window *w, uint64_t k) {
  static const char *const forms[] = { "arrowCursor", "pointingHandCursor", "IBeamCursor", "openHandCursor", "resizeLeftRightCursor", "resizeUpDownCursor" };
  w->cursor = forms[k < 6 ? k : 0];
  pml_mac.later(pml_mac.first_thread, w, pml_point_now);
  return 0;
}

/* The text of the clipboard: the first thread uses it. */
struct pml_text { struct pml_window *w; char *text; size_t size; };
static const char *pml_text_type = "public.utf8-plain-text";
static pml_id pml_string(const char *s) {
  return PML_SEND(pml_id, const char *)(pml_mac.get_class("NSString"), PML_NAME("stringWithUTF8String:"), s);
}
static void pml_copy(void *arg) {
  struct pml_text *t = (struct pml_text *)arg;
  pml_id board = pml_get(pml_mac.get_class("NSPasteboard"), "generalPasteboard"), s = pml_string(t->text);
  PML_SEND(long)(board, PML_NAME("clearContents"));
  if (s) PML_SEND(signed char, pml_id, pml_id)(board, PML_NAME("setString:forType:"), s, pml_string(pml_text_type));
}
static void pml_paste(void *arg) {
  struct pml_text *t = (struct pml_text *)arg;
  pml_id board = pml_get(pml_mac.get_class("NSPasteboard"), "generalPasteboard");
  pml_id s = PML_SEND(pml_id, pml_id)(board, PML_NAME("stringForType:"), pml_string(pml_text_type));
  const char *u = s ? PML_SEND(const char *)(s, PML_NAME("UTF8String")) : 0;
  if (u) { t->text = strdup(u); t->size = t->text ? strlen(u) : 0; }
}
static void pml_now(void *arg, void (*f)(void *)) {
  PML_FIND(void (*)(void *, void *, void (*)(void *)), "dispatch_sync_f")(pml_mac.first_thread, arg, f);
}
static int pml_window_copy(struct pml_window *w, const char *s, uint64_t n) {
  struct pml_text t = { w, (char *)calloc(n + 1, 1), n };
  if (!t.text) return ENOMEM;
  memcpy(t.text, s, n); pml_now(&t, pml_copy); free(t.text);
  return 0;
}
/* The number of bytes of the text, which is kept for [pml_window_take]. */
static uint64_t pml_window_ask(struct pml_window *w) {
  struct pml_text t = { w, 0, 0 };
  pml_now(&t, pml_paste); free(w->pasted); w->pasted = t.text;
  return t.size;
}
static void pml_window_take(struct pml_window *w, char *t, uint64_t n) { if (w->pasted) memcpy(t, w->pasted, n); free(w->pasted); w->pasted = 0; }

#ifndef __cplusplus
/* The system accepts windows only in the first thread: the program goes to another one. */
void pml_first_thread(void *(*program)(void *)) {
  pthread_t id;
  if (pthread_create(&id, 0, program, 0)) return;
  pthread_mutex_lock(&pml_mac.lock);
  while (!pml_mac.started) pthread_cond_wait(&pml_mac.wake, &pml_mac.lock);
  pthread_mutex_unlock(&pml_mac.lock);
  int ok = dlopen("/System/Library/Frameworks/AppKit.framework/AppKit", RTLD_NOW | RTLD_GLOBAL)
    && dlopen("/System/Library/Frameworks/QuartzCore.framework/QuartzCore", RTLD_NOW | RTLD_GLOBAL);
  pml_id app = 0;
  if (ok) {
    pml_mac.send = dlsym(RTLD_DEFAULT, "objc_msgSend");
    void *large = dlsym(RTLD_DEFAULT, "objc_msgSend_stret");
    pml_mac.send_large = large ? large : pml_mac.send;      /* only for x86_64 */
    pml_mac.get_class = PML_FIND(pml_id (*)(const char *), "objc_getClass");
    pml_mac.name = PML_FIND(pml_id (*)(const char *), "sel_registerName");
    pml_mac.later = PML_FIND(void (*)(void *, void *, void (*)(void *)), "dispatch_async_f");
    pml_mac.first_thread = dlsym(RTLD_DEFAULT, "_dispatch_main_q");
    app = pml_get(pml_mac.get_class("NSApplication"), "sharedApplication");
    PML_SEND(void, long)(app, PML_NAME("setActivationPolicy:"), 0);
  }
  pthread_mutex_lock(&pml_mac.lock); pml_mac.started = app ? 2 : 3; pthread_cond_broadcast(&pml_mac.wake); pthread_mutex_unlock(&pml_mac.lock);
  if (app) pml_get(app, "run");
  for (;;) pause();
}
#endif
