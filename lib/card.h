/* Drawing with the graphics card, by OpenGL: version 3.3 or more, or OpenGL ES 3. The pictures are read back, or
   put in a window of the system. The functions are found when the program runs, so that it
   also runs, and can be compiled, without them. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <winsock2.h>
#include <windows.h>
#define PML_GL __stdcall
#else
#include <dlfcn.h>
#include <pthread.h>
#define PML_GL
#endif

#define PML_CARD_FUNCTIONS(F) \
  F(unsigned, CreateShader, (unsigned)) F(void, ShaderSource, (unsigned, int, const char *const *, const int *)) \
  F(void, CompileShader, (unsigned)) F(void, GetShaderiv, (unsigned, unsigned, int *)) \
  F(void, GetShaderInfoLog, (unsigned, int, int *, char *)) F(void, DeleteShader, (unsigned)) \
  F(unsigned, CreateProgram, (void)) F(void, AttachShader, (unsigned, unsigned)) F(void, LinkProgram, (unsigned)) \
  F(void, GetProgramiv, (unsigned, unsigned, int *)) F(void, GetProgramInfoLog, (unsigned, int, int *, char *)) \
  F(void, UseProgram, (unsigned)) F(void, DeleteProgram, (unsigned)) F(int, GetUniformLocation, (unsigned, const char *)) \
  F(void, Uniform4fv, (int, int, const float *)) F(void, GenVertexArrays, (int, unsigned *)) F(void, BindVertexArray, (unsigned)) \
  F(void, GenFramebuffers, (int, unsigned *)) F(void, BindFramebuffer, (unsigned, unsigned)) \
  F(unsigned, CheckFramebufferStatus, (unsigned)) F(void, Viewport, (int, int, int, int)) F(void, Enable, (unsigned)) \
  F(void, Disable, (unsigned)) F(void, ClearColor, (float, float, float, float)) F(void, Clear, (unsigned)) F(void, DrawArrays, (unsigned, int, int)) \
  F(void, DrawArraysInstanced, (unsigned, int, int, int)) F(void, Uniform2f, (int, float, float)) \
  F(void, ReadPixels, (int, int, int, int, unsigned, unsigned, void *)) F(unsigned, GetError, (void)) F(const unsigned char *, GetString, (unsigned)) \
  F(void, BlitFramebuffer, (int, int, int, int, int, int, int, int, unsigned, unsigned)) \
  F(void, GenTextures, (int, unsigned *)) F(void, BindTexture, (unsigned, unsigned)) F(void, ActiveTexture, (unsigned)) \
  F(void, TexImage2D, (unsigned, int, int, int, int, int, unsigned, unsigned, const void *)) F(void, TexParameteri, (unsigned, unsigned, int)) \
  F(void, TexSubImage2D, (unsigned, int, int, int, int, int, unsigned, unsigned, const void *)) F(void, Scissor, (int, int, int, int)) \
  F(void, BlendFunc, (unsigned, unsigned)) \
  F(void, FramebufferTexture2D, (unsigned, unsigned, unsigned, unsigned, int)) F(void, Uniform1i, (int, int))

enum { PML_CARD_PROGRAMS = 64, PML_CARD_LOG = 2000, PML_CARD_SETS = 4, PML_CARD_TOOLS = 4 };

struct pml_card_target { unsigned frame, colors, depths; int width, height; };
/* What a scene needs. Pictures with their depths: each layer of the transparent objects reads the one before, so there are two. [flat] has one
   point for each pixel, and [fine] has 4. [small] is the mean, and [edges] and [more] are the places where there is something to draw. The
   picture [last] is the one of the scene with this [hash]. */
struct pml_card_set { struct pml_card_target flat[2], fine[2], small, edges, more, *last; uint64_t hash, date; int width, height; };
struct pml_card {
#define F(result, name, args) result (PML_GL *name) args;
  PML_CARD_FUNCTIONS(F)
#undef F
  int started, ready, es;
  unsigned array;
  struct pml_card_set sets[PML_CARD_SETS];
  unsigned tools[PML_CARD_TOOLS];
  void *display, *surface, *context;
  /* The window where the card draws, if [screen] is not 0: what is behind the scenes, in [sides][0], then the scenes, and what is in front of them,
     in [sides][1]. [place] is the corner of a picture in the window. */
  uint64_t window, visual;
  void *screen;
  struct pml_card_target sides[2];
  int across, down;                     /* the size of the window */
  float place[2];
  void *use;                            /* to change the context of the thread */
  /* the last programs, with their texts: a picture that moves keeps them */
  struct { uint64_t hash, date; size_t size; char *text; unsigned program; } programs[PML_CARD_PROGRAMS];
  uint64_t date;
  char name[200];                       /* the name of the card, given by OpenGL */
  char log[PML_CARD_LOG];
};

/* One thread uses the card at a time, and the context does not stay in a thread: a task may go on in another one. */
static int pml_card_enter(struct pml_card *c);
static void pml_card_leave(struct pml_card *c);

static void pml_card_error(struct pml_card *c, const char *s) { if (!c->log[0]) { strncpy(c->log, s, PML_CARD_LOG - 1); } }

#ifdef _WIN32
static SRWLOCK pml_card_mutex = SRWLOCK_INIT;
static void pml_card_lock(void) { AcquireSRWLockExclusive(&pml_card_mutex); }
static void pml_card_unlock(void) { ReleaseSRWLockExclusive(&pml_card_mutex); }
static void *pml_card_find(struct pml_card *c, const char *name) {
  void *f = (void *)(uintptr_t)((PROC(WINAPI *)(LPCSTR))c->use)(name);
  if ((uintptr_t)f + 1 < 5) f = (void *)(uintptr_t)GetProcAddress(GetModuleHandleA("opengl32.dll"), name);
  return f;
}
static int pml_card_start(struct pml_card *c) {
  HMODULE l = LoadLibraryA("opengl32.dll");
  if (!l) return 0;
  HWND w = c->window ? (HWND)(uintptr_t)c->window : CreateWindowExA(0, "STATIC", "", WS_POPUP, 0, 0, 1, 1, 0, 0, GetModuleHandleA(0), 0);
  HDC d = GetDC(w);
  PIXELFORMATDESCRIPTOR p; memset(&p, 0, sizeof p);
  p.nSize = sizeof p; p.nVersion = 1; p.dwFlags = PFD_DRAW_TO_WINDOW | PFD_SUPPORT_OPENGL | (c->window ? PFD_DOUBLEBUFFER : 0); p.iPixelType = PFD_TYPE_RGBA; p.cColorBits = 32;
  HMODULE g = LoadLibraryA("gdi32.dll");
  int (WINAPI *choose)(HDC, const PIXELFORMATDESCRIPTOR *) = (int (WINAPI *)(HDC, const PIXELFORMATDESCRIPTOR *))(uintptr_t)GetProcAddress(g, "ChoosePixelFormat");
  BOOL (WINAPI *set)(HDC, int, const PIXELFORMATDESCRIPTOR *) = (BOOL (WINAPI *)(HDC, int, const PIXELFORMATDESCRIPTOR *))(uintptr_t)GetProcAddress(g, "SetPixelFormat");
  HGLRC (WINAPI *create)(HDC) = (HGLRC (WINAPI *)(HDC))(uintptr_t)GetProcAddress(l, "wglCreateContext");
  c->display = (void *)d; c->surface = (void *)(uintptr_t)GetProcAddress(l, "wglMakeCurrent"); c->use = (void *)(uintptr_t)GetProcAddress(l, "wglGetProcAddress");
  if (c->window) c->screen = (void *)(uintptr_t)GetProcAddress(g, "SwapBuffers");
  return choose && set && create && set(d, choose(d, &p), &p) && (c->context = (void *)create(d));
}
static void pml_card_swap(struct pml_card *c) { ((BOOL (WINAPI *)(HDC))c->screen)((HDC)c->display); }
static int pml_card_enter(struct pml_card *c) {
  return ((BOOL (WINAPI *)(HDC, HGLRC))c->surface)((HDC)c->display, (HGLRC)c->context);
}
static void pml_card_leave(struct pml_card *c) { ((BOOL (WINAPI *)(HDC, HGLRC))c->surface)(0, 0); }

#else
static pthread_mutex_t pml_card_mutex = PTHREAD_MUTEX_INITIALIZER;
static void pml_card_lock(void) { pthread_mutex_lock(&pml_card_mutex); }
static void pml_card_unlock(void) { pthread_mutex_unlock(&pml_card_mutex); }
#ifdef __APPLE__
static void *pml_card_find(struct pml_card *c, const char *name) { (void)c; return dlsym(RTLD_DEFAULT, name); }
static int pml_card_start(struct pml_card *c) {
  void *l = dlopen("/System/Library/Frameworks/OpenGL.framework/OpenGL", RTLD_NOW | RTLD_GLOBAL), *format = 0;
  const int wanted[] = { 99, 0x3200, 8, 24, 73, 0 };        /* the profile 3.2 or more, the colors, and accelerated */
  int n = 0;
  if (!l) return 0;
  int (*choose)(const int *, void **, int *) = (int (*)(const int *, void **, int *))dlsym(l, "CGLChoosePixelFormat");
  int (*create)(void *, void *, void **) = (int (*)(void *, void *, void **))dlsym(l, "CGLCreateContext");
  c->use = dlsym(l, "CGLSetCurrentContext");
  return choose && create && c->use && !choose(wanted, &format, &n) && format && !create(format, 0, &c->context);
}
static void pml_card_swap(struct pml_card *c) { (void)c; }
static int pml_card_enter(struct pml_card *c) { return !((int (*)(void *))c->use)(c->context); }
static void pml_card_leave(struct pml_card *c) { ((int (*)(void *))c->use)(0); }

#else
static void *pml_card_egl, *(*pml_card_proc)(const char *);
static void *pml_card_find(struct pml_card *c, const char *name) { (void)c; return pml_card_proc(name); }
static int pml_card_enter(struct pml_card *c);
static void pml_card_leave(struct pml_card *c);
/* Does the processor draw, instead of a card? */
static int pml_card_is_slow(struct pml_card *c) {
  static const char *const slow[] = { "llvmpipe", "softpipe", "swrast", "SwiftShader", "Software" };
  const char *(*get)(unsigned) = (const char *(*)(unsigned))pml_card_proc("glGetString"), *s = 0;
  if (pml_card_enter(c) && get) s = get(0x1f01);
  int found = !s;
  for (size_t i = 0; s && i < sizeof slow / sizeof *slow; i++) if (strstr(s, slow[i])) found = 1;
  pml_card_leave(c);
  return found;
}
/* The window belongs to another connection to the server of X11, which EGL cannot use: it has its own one. */
static int pml_card_no_error(void *d, void *e) { (void)d; (void)e; return 0; }
static int pml_card_start_window(struct pml_card *c, void *l, void *(*platform)(unsigned, void *, const int *)) {
  void *x = dlopen("libX11.so.6", RTLD_NOW | RTLD_LOCAL), *configs[64], *d;
  void *(*open)(const char *) = x ? (void *(*)(const char *))dlsym(x, "XOpenDisplay") : 0;
  void *(*errors)(int (*)(void *, void *)) = x ? (void *(*)(int (*)(void *, void *)))dlsym(x, "XSetErrorHandler") : 0;
  unsigned (*start)(void *, int *, int *) = (unsigned (*)(void *, int *, int *))dlsym(l, "eglInitialize");
  unsigned (*bind)(unsigned) = (unsigned (*)(unsigned))dlsym(l, "eglBindAPI");
  unsigned (*choose)(void *, const int *, void **, int, int *) = (unsigned (*)(void *, const int *, void **, int, int *))dlsym(l, "eglChooseConfig");
  unsigned (*get)(void *, void *, int, int *) = (unsigned (*)(void *, void *, int, int *))dlsym(l, "eglGetConfigAttrib");
  void *(*create)(void *, void *, void *, const int *) = (void *(*)(void *, void *, void *, const int *))dlsym(l, "eglCreateContext");
  void *(*surface)(void *, void *, uintptr_t, const int *) = (void *(*)(void *, void *, uintptr_t, const int *))dlsym(l, "eglCreateWindowSurface");
  const int config[] = { 0x3033, 4, 0x3040, 0x40, 0x3024, 8, 0x3023, 8, 0x3022, 8, 0x3038 };  /* a window, for OpenGL ES 3, and the colors */
  const int version[] = { 0x3098, 3, 0x3038 };
  int n = 0;
  if (!open || !errors || !platform || !get || !surface || !(d = open(0))) return 0;
  errors(pml_card_no_error);
  c->display = platform(0x31d5, d, 0);
  if (!c->display || !start(c->display, 0, 0) || !bind(0x30a0) || !choose(c->display, config, configs, 64, &n)) return 0;
  for (int i = 0, v = 0; i < n; i++) {
    if (!get(c->display, configs[i], 0x302e, &v) || (uint64_t)v != c->visual) continue;
    c->context = create(c->display, configs[i], 0, version);
    c->screen = c->context ? surface(c->display, configs[i], (uintptr_t)c->window, 0) : 0;
    return c->screen != 0;
  }
  return 0;
}
static void pml_card_swap(struct pml_card *c) { ((unsigned (*)(void *, void *))dlsym(pml_card_egl, "eglSwapBuffers"))(c->display, c->screen); }
static int pml_card_start(struct pml_card *c) {
  void *l = pml_card_egl = dlopen("libEGL.so.1", RTLD_NOW | RTLD_LOCAL);
  if (!l) return 0;
#define E(result, name, args) result (*name) args = (result (*) args)dlsym(l, #name)
  E(void *, eglGetDisplay, (void *)); E(unsigned, eglInitialize, (void *, int *, int *)); E(unsigned, eglBindAPI, (unsigned));
  E(unsigned, eglChooseConfig, (void *, const int *, void **, int, int *)); E(void *, eglCreateContext, (void *, void *, void *, const int *));
#undef E
  c->use = dlsym(l, "eglMakeCurrent");
  pml_card_proc = (void *(*)(const char *))dlsym(l, "eglGetProcAddress");
  if (!eglGetDisplay || !eglInitialize || !eglBindAPI || !eglChooseConfig || !eglCreateContext || !c->use || !pml_card_proc) return 0;
  const int config[] = { 0x3033, 0, 0x3040, 0x40, 0x3038 };  /* any surface, for OpenGL ES 3 */
  const int version[] = { 0x3098, 3, 0x3038 };
  enum { DEVICES = 8 };
  void *devices[DEVICES], *slow_display = 0, *slow_context = 0; int count = 0;
  void *(*platform)(unsigned, void *, const int *) = (void *(*)(unsigned, void *, const int *))pml_card_proc("eglGetPlatformDisplayEXT");
  unsigned (*find)(int, void **, int *) = (unsigned (*)(int, void **, int *))pml_card_proc("eglQueryDevicesEXT");
  if (!platform || !find || !find(DEVICES, devices, &count)) count = 0;
  c->es = 1;
  if (c->window && pml_card_start_window(c, l, platform)) return 1;
  c->context = 0;
  /* each card, then the memory alone, then the server of windows: the first one that is not the processor */
  for (int i = 0; i < count + 2; i++) {
    void *f = 0, *context; int n = 0;
    c->display = i < count ? platform(0x313f, devices[i], 0) : i > count ? eglGetDisplay(0) : platform ? platform(0x31dd, 0, 0) : 0;
    if (!c->display || !eglInitialize(c->display, 0, 0) || !eglBindAPI(0x30a0)) continue;
    if (!eglChooseConfig(c->display, config, &f, 1, &n) || n < 1) f = 0;
    context = c->context = eglCreateContext(c->display, f, 0, version);
    if (!context) continue;
    if (!pml_card_is_slow(c)) break;
    if (!slow_context) { slow_display = c->display; slow_context = context; }
    c->context = 0;
  }
  if (!c->context) { c->display = slow_display; c->context = slow_context; }
  return c->context != 0;
}
static int pml_card_enter(struct pml_card *c) {
  return (int)((unsigned (*)(void *, void *, void *, void *))c->use)(c->display, c->screen, c->screen, c->context);
}
static void pml_card_leave(struct pml_card *c) { ((unsigned (*)(void *, void *, void *, void *))c->use)(c->display, 0, 0, 0); }
#endif
#endif

/* The card is only started when it is needed. */
static struct pml_card *pml_card_open(void) { return (struct pml_card *)calloc(1, sizeof(struct pml_card)); }

static void pml_card_new_target(struct pml_card *c, struct pml_card_target *t) {
  c->GenFramebuffers(1, &t->frame); c->GenTextures(1, &t->colors); c->GenTextures(1, &t->depths);
}
static void pml_card_find_all(struct pml_card *c) {
  if (!pml_card_start(c)) { pml_card_error(c, "no OpenGL on this machine"); return; }
  if (pml_card_enter(c)) {
    int ok = 1;
#define F(result, name, args) \
    { void *f = pml_card_find(c, "gl" #name); if (!f) { pml_card_error(c, "gl" #name " is missing"); ok = 0; } c->name = (result (PML_GL *) args)(uintptr_t)f; }
    PML_CARD_FUNCTIONS(F)
#undef F
    if (ok) {
      c->GenVertexArrays(1, &c->array); c->BindVertexArray(c->array);
      for (int i = 0; i < PML_CARD_SETS; i++) {
        struct pml_card_set *s = c->sets + i;
        struct pml_card_target *const all[] = { s->flat, s->flat + 1, s->fine, s->fine + 1, &s->small, &s->edges, &s->more };
        for (int j = 0; j < 7; j++) pml_card_new_target(c, all[j]);
      }
      pml_card_new_target(c, c->sides); pml_card_new_target(c, c->sides + 1);
      const unsigned char *name = c->GetString(0x1f01);
      if (name) strncpy(c->name, (const char *)name, sizeof c->name - 1);
      c->ready = 1;
    }
  } else pml_card_error(c, "the context of OpenGL cannot be used");
  pml_card_leave(c);
}
/* If this is 0, there is no card, and [log] says why. */
static int pml_card_ready(struct pml_card *c) {
  pml_card_lock();
  if (!c->started) { c->started = 1; pml_card_find_all(c); }
  pml_card_unlock();
  return c->ready;
}

static unsigned pml_card_shader(struct pml_card *c, unsigned kind, const char *text, size_t n) {
  const char *parts[2] = { c->es ? "#version 300 es\n" : "#version 330 core\n", text };
  const int sizes[2] = { -1, (int)n };
  unsigned s = c->CreateShader(kind); int ok = 0;
  c->ShaderSource(s, 2, parts, sizes); c->CompileShader(s); c->GetShaderiv(s, 0x8b81, &ok);
  if (!ok) { char log[PML_CARD_LOG] = ""; c->GetShaderInfoLog(s, PML_CARD_LOG, 0, log); pml_card_error(c, log[0] ? log : "a shader is wrong"); }
  return s;
}

static unsigned pml_card_program(struct pml_card *c, const char *vertex, size_t m, const char *text, size_t n) {
  uint64_t h = 14695981039346656037ull; int old = 0;
  for (size_t i = 0; i < n; i++) h = (h ^ (unsigned char)text[i]) * 1099511628211ull;
  c->date++;
  for (int i = 0; i < PML_CARD_PROGRAMS; i++) {
    if (c->programs[i].text && c->programs[i].hash == h && c->programs[i].size == n && !memcmp(c->programs[i].text, text, n)) {
      c->programs[i].date = c->date; return c->programs[i].program;
    }
    if (c->programs[i].date < c->programs[old].date) old = i;
  }
  unsigned v = pml_card_shader(c, 0x8b31, vertex, m), f = pml_card_shader(c, 0x8b30, text, n), p = c->CreateProgram();
  int ok = 0;
  c->AttachShader(p, v); c->AttachShader(p, f); c->LinkProgram(p); c->GetProgramiv(p, 0x8b82, &ok);
  c->DeleteShader(v); c->DeleteShader(f);
  if (!ok) { char log[PML_CARD_LOG] = ""; c->GetProgramInfoLog(p, PML_CARD_LOG, 0, log); pml_card_error(c, log); c->DeleteProgram(p); return 0; }
  if (c->programs[old].text) { c->DeleteProgram(c->programs[old].program); free(c->programs[old].text); }
  c->programs[old].text = (char *)malloc(n + 1); memcpy(c->programs[old].text, text, n);
  c->programs[old].hash = h; c->programs[old].size = n; c->programs[old].date = c->date; c->programs[old].program = p;
  return p;
}

static void pml_card_texture(struct pml_card *c, unsigned t, int w, int h, int kind, unsigned format, unsigned type, unsigned place) {
  const unsigned textures = 0x0de1;
  c->BindTexture(textures, t); c->TexImage2D(textures, 0, kind, w, h, 0, format, type, 0);
  c->TexParameteri(textures, 0x2801, 0x2600); c->TexParameteri(textures, 0x2800, 0x2600);      /* no mean of several points */
  c->TexParameteri(textures, 0x2802, 0x812f); c->TexParameteri(textures, 0x2803, 0x812f);
  c->FramebufferTexture2D(0x8d40, place, textures, t, 0);
}
/* Draw in this target, which has this size from now on. */
static int pml_card_in(struct pml_card *c, struct pml_card_target *t, int w, int h, int has_depths) {
  c->BindFramebuffer(0x8d40, t->frame);
  if (t->width != w || t->height != h) {
    t->width = w; t->height = h; c->ActiveTexture(0x84c0);
    pml_card_texture(c, t->colors, w, h, 0x8058, 0x1908, 0x1401, 0x8ce0);
    if (has_depths) pml_card_texture(c, t->depths, w, h, 0x8cac, 0x1902, 0x1406, 0x8d00);
    if (c->CheckFramebufferStatus(0x8d40) != 0x8cd5) { t->width = 0; pml_card_error(c, "this size is refused"); return 0; }
  }
  c->Viewport(0, 0, w, h);
  return 1;
}
static void pml_card_give(struct pml_card *c, int place, unsigned texture) { c->ActiveTexture(0x84c0 + place); c->BindTexture(0x0de1, texture); }

/* A tile has [TILE] x [TILE] points of a picture. The first program finds the tiles where a transparent object was seen, so that there may be
   something behind, and the second one the tiles with different colors, which need more points. The third one puts both pictures together. The last
   one draws a picture in the window, whose first line is the lowest one. */
enum { TILE = 16 };
#define PML_CARD_TOOL "precision highp float; precision highp sampler2D; uniform sampler2D a, b, d; uniform vec2 place, size; out vec4 color;\n"
static const char *const pml_card_tools[PML_CARD_TOOLS] = {
  PML_CARD_TOOL "void main() { ivec2 n = textureSize(a, 0), t = ivec2(gl_FragCoord.xy) * 16; color = vec4(0.0);\n"
  "for (int i = 0; i < 256; i++) { ivec2 q = t + ivec2(i & 15, i >> 4); if (q.x >= n.x || q.y >= n.y) continue;\n"
  "if (texelFetch(b, q, 0).r < 1.0 && texelFetch(a, q, 0).a <= 0.998) { color = vec4(1.0); return; } } }\n",
  PML_CARD_TOOL "void main() { ivec2 n = textureSize(a, 0) - 1, t = ivec2(gl_FragCoord.xy) * 8; color = vec4(0.0);\n"
  "for (int i = 0; i < 81; i++) { ivec2 q = min(t + ivec2(i % 9, i / 9), n); vec4 e = texelFetch(a, q, 0);\n"
  "vec4 f = max(abs(e - texelFetch(a, max(q - ivec2(1, 0), 0), 0)), abs(e - texelFetch(a, max(q - ivec2(0, 1), 0), 0)));\n"
  "if (max(max(f.r, f.g), max(f.b, f.a)) > 0.04) { color = vec4(1.0); return; } } }\n",
  PML_CARD_TOOL "void main() { ivec2 q = ivec2(gl_FragCoord.xy); if (texelFetch(d, q / 8, 0).r == 0.0) { color = texelFetch(a, q, 0); return; }\n"
  "q *= 2; color = 0.25 * (texelFetch(b, q, 0) + texelFetch(b, q + ivec2(1, 0), 0) + texelFetch(b, q + ivec2(0, 1), 0) + texelFetch(b, q + ivec2(1, 1), 0)); }\n",
  PML_CARD_TOOL "void main() { ivec2 q = ivec2(gl_FragCoord.xy); q.y = int(size.y) - 1 - q.y; color = texelFetch(a, q - ivec2(place), 0).bgra; }\n" };
static void pml_card_tool(struct pml_card *c, int k, const char *vertex, uint64_t m, unsigned a, unsigned b, unsigned d) {
  if (!c->tools[k]) c->tools[k] = pml_card_program(c, vertex, m, pml_card_tools[k], strlen(pml_card_tools[k]));
  unsigned p = c->tools[k];
  if (!p) return;
  c->UseProgram(p); c->Disable(0x0b71);
  c->Uniform1i(c->GetUniformLocation(p, "a"), 0); c->Uniform1i(c->GetUniformLocation(p, "b"), 1); c->Uniform1i(c->GetUniformLocation(p, "d"), 2);
  c->Uniform2f(c->GetUniformLocation(p, "grid"), 0, 0);
  c->Uniform2f(c->GetUniformLocation(p, "place"), c->place[0], c->place[1]);
  c->Uniform2f(c->GetUniformLocation(p, "size"), (float)c->across, (float)c->down);
  pml_card_give(c, 0, a); pml_card_give(c, 1, b); pml_card_give(c, 2, d);
  c->DrawArrays(4, 0, 3); c->Enable(0x0b71);
}

/* What is drawn: the texts are one after the other in [texts], and the variables in [values]. [sizes] has the size of the text and the
   number of vectors of 4 variables of each object. */
struct pml_card_scene { const char *vertex; uint64_t m, count; const char *texts; const float *values; const uint64_t *sizes; };
/* Draw all the objects in one layer, only in the tiles of [tiles] if it is not 0. */
static void pml_card_objects(struct pml_card *c, struct pml_card_scene s, int layer, int w, int h, unsigned tiles) {
  const int across = (w + TILE - 1) / TILE, down = (h + TILE - 1) / TILE;
  for (uint64_t i = 0; i < s.count; i++) {
    unsigned p = pml_card_program(c, s.vertex, s.m, s.texts, s.sizes[2 * i]);
    if (!p) break;
    c->UseProgram(p);
    if (s.sizes[2 * i + 1]) c->Uniform4fv(c->GetUniformLocation(p, "u"), (int)s.sizes[2 * i + 1], s.values);
    if (layer >= 0) {
      c->Uniform1i(c->GetUniformLocation(p, "layer"), layer); c->Uniform1i(c->GetUniformLocation(p, "depths"), 0);
      c->Uniform1i(c->GetUniformLocation(p, "colors"), 1);
    }
    c->Uniform1i(c->GetUniformLocation(p, "tiles"), 2);
    c->Uniform2f(c->GetUniformLocation(p, "grid"), tiles ? (float)w / TILE : 0, tiles ? (float)h / TILE : 0);
    if (tiles) c->DrawArraysInstanced(4, 0, 6, across * down); else c->DrawArrays(4, 0, 3);
    s.texts += s.sizes[2 * i]; s.values += 4 * s.sizes[2 * i + 1];
  }
}
/* All the layers, in the two pictures [t]. The result is the one that is complete. */
static struct pml_card_target *pml_card_scene(struct pml_card *c, struct pml_card_scene s, struct pml_card_target *t, struct pml_card_target *more, int w, int h, int layers, unsigned tiles) {
  if (!pml_card_in(c, t, w, h, 1)) return 0;
  c->Clear(0x4100); pml_card_give(c, 2, tiles);
  pml_card_give(c, 0, t[1].depths); pml_card_give(c, 1, t[1].colors);
  pml_card_objects(c, s, layers > 1 ? 0 : -1, w, h, tiles);
  for (int i = 1; i < layers; i++) {
    struct pml_card_target *old = t + 1 - i % 2, *next = t + i % 2;
    if (!pml_card_in(c, more, (w + TILE - 1) / TILE, (h + TILE - 1) / TILE, 0)) return 0;
    pml_card_tool(c, 0, s.vertex, s.m, old->colors, old->depths, 0);
    if (!pml_card_in(c, next, w, h, 1)) return 0;
    /* what was seen is still seen where there is nothing more */
    c->BindFramebuffer(0x8ca8, old->frame); c->BlitFramebuffer(0, 0, w, h, 0, 0, w, h, 0x4000, 0x2600);
    c->Clear(0x100);
    pml_card_give(c, 0, old->depths); pml_card_give(c, 1, old->colors); pml_card_give(c, 2, more->colors);
    pml_card_objects(c, s, i, w, h, more->colors);
  }
  return t + (layers > 1 ? (layers - 1) % 2 : 0);
}

/* A number for all that the picture depends on. */
static uint64_t pml_card_hash(uint64_t h, const void *data, size_t n) {
  const unsigned char *t = (const unsigned char *)data; uint64_t k;
  for (; n >= 8; n -= 8, t += 8) { memcpy(&k, t, 8); h = (h ^ k) * 1099511628211ull; h ^= h >> 29; }
  for (; n; n--, t++) h = (h ^ *t) * 1099511628211ull;
  return h;
}
/* The set of pictures that has this scene already, or the oldest one, and rather one with this size. */
static struct pml_card_set *pml_card_choose(struct pml_card *c, uint64_t hash, int w, int h) {
  struct pml_card_set *best = c->sets;
  int good = 0;
  for (int i = 0; i < PML_CARD_SETS; i++) {
    struct pml_card_set *s = c->sets + i; int same = s->width == w && s->height == h;
    if (same && s->last && s->hash == hash) return s;
    if (same > good || (same == good && s->date < best->date)) { best = s; good = same; }
  }
  best->hash = hash; best->width = w; best->height = h; best->last = 0;
  return best;
}
/* Draw the scene, unless it is already there. If [smooth], a pixel is the mean of 4 points where the colors change. With more than one of
   [layers], the texts are the ones for transparent objects. */
static struct pml_card_target *pml_card_picture(struct pml_card *c, int w, int h, int smooth, int layers, struct pml_card_scene s) {
  size_t texts = 0, values = 0; const int kind[2] = { smooth, layers };
  for (uint64_t i = 0; i < s.count; i++) { texts += s.sizes[2 * i]; values += s.sizes[2 * i + 1]; }
  uint64_t hash = pml_card_hash(14695981039346656037ull, kind, sizeof kind);
  hash = pml_card_hash(pml_card_hash(pml_card_hash(hash, s.texts, texts), s.sizes, 16 * s.count), s.values, 16 * values);
  struct pml_card_set *t = pml_card_choose(c, hash, w, h);
  t->date = ++c->date;
  if (t->last) return t->last;
  c->BindVertexArray(c->array); c->Enable(0x0b71); c->Disable(0x0be2); c->Disable(0x0bd0); c->Disable(0x0c11); c->ClearColor(0, 0, 0, 0);
  struct pml_card_target *last = pml_card_scene(c, s, t->flat, &t->more, w, h, layers, 0);
  if (last && smooth && pml_card_in(c, &t->edges, (w + TILE / 2 - 1) / (TILE / 2), (h + TILE / 2 - 1) / (TILE / 2), 0)) {
    pml_card_tool(c, 1, s.vertex, s.m, last->colors, 0, 0);
    struct pml_card_target *fine = pml_card_scene(c, s, t->fine, &t->more, 2 * w, 2 * h, layers, t->edges.colors);
    if (fine && pml_card_in(c, &t->small, w, h, 0)) { pml_card_tool(c, 2, s.vertex, s.m, last->colors, fine->colors, t->edges.colors); last = &t->small; }
  }
  if (!c->log[0]) t->last = last;
  return last;
}

static int pml_card_begin(struct pml_card *c) {
  if (!pml_card_ready(c)) return 0;
  pml_card_lock(); c->log[0] = 0;
  if (pml_card_enter(c)) return 1;
  pml_card_error(c, "the context of OpenGL cannot be used"); pml_card_leave(c); pml_card_unlock();
  return 0;
}
/* The result is 0, or 1 if [log] has an error. */
static int pml_card_end(struct pml_card *c) {
  if (c->GetError()) pml_card_error(c, "an error of OpenGL");
  int r = c->log[0] != 0;
  pml_card_leave(c); pml_card_unlock();
  return r;
}
/* Draw the scene in [pixels], 4 bytes for each pixel. */
static int pml_card_draw(struct pml_card *c, char *pixels, uint64_t width, uint64_t height, int scale, uint64_t layers, const char *vertex, uint64_t m, uint64_t count,
                         const char *texts, const float *values, const uint64_t *sizes) {
  if (!pml_card_begin(c)) return 1;
  const struct pml_card_scene s = { vertex, m, count, texts, values, sizes };
  struct pml_card_target *last = pml_card_picture(c, (int)width, (int)height, scale > 1, (int)layers, s);
  if (last) { c->BindFramebuffer(0x8ca8, last->frame); c->ReadPixels(0, 0, (int)width, (int)height, 0x1908, 0x1401, pixels); }
  return pml_card_end(c);
}

/* The card draws in this window of the system from now on, if the result is 1. It must not have been used before. [visual] is the kind of its colors on X11. */
static int pml_card_window(struct pml_card *c, uint64_t window, uint64_t visual) {
  if (!c->started) { c->window = window; c->visual = visual; }
  return pml_card_ready(c) && c->screen;
}
/* Draw this picture in the window, with its corner at [x] and [y]. Its colors are already multiplied by its last byte. */
static void pml_card_paste(struct pml_card *c, unsigned texture, int64_t x, int64_t y, const char *vertex, uint64_t m) {
  c->BindFramebuffer(0x8d40, 0); c->Viewport(0, 0, c->across, c->down); c->BindVertexArray(c->array);
  c->Enable(0x0be2); c->BlendFunc(1, 0x0303);
  c->place[0] = (float)x; c->place[1] = (float)y;
  pml_card_tool(c, 3, vertex, m, texture, 0, 0);
  c->Disable(0x0be2);
}
/* Change a part of what is behind the scenes, or in front of them if [side] is 1. The window has [across] x [down] pixels. */
static int pml_card_side(struct pml_card *c, int side, const char *pixels, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t across, uint64_t down) {
  if (!pml_card_begin(c)) return 1;
  c->across = (int)across; c->down = (int)down;
  if (pml_card_in(c, c->sides + side, (int)across, (int)down, 0) && w && h) {
    pml_card_give(c, 0, c->sides[side].colors); c->TexSubImage2D(0x0de1, 0, (int)x, (int)y, (int)w, (int)h, 0x1908, 0x1401, pixels);
  }
  return pml_card_end(c);
}
/* Begin a picture of the window, or end it and show it. */
static int pml_card_back(struct pml_card *c, const char *vertex, uint64_t m) {
  if (!pml_card_begin(c)) return 1;
  pml_card_paste(c, c->sides[0].colors, 0, 0, vertex, m);
  return pml_card_end(c);
}
static int pml_card_front(struct pml_card *c, const char *vertex, uint64_t m) {
  if (!pml_card_begin(c)) return 1;
  pml_card_paste(c, c->sides[1].colors, 0, 0, vertex, m);
  pml_card_swap(c);
  return pml_card_end(c);
}
/* Put a scene between both, with its corner at [x] and [y]. Nothing is drawn out of the box [left], [top], [w] and [h]. */
static int pml_card_put(struct pml_card *c, int64_t x, int64_t y, uint64_t left, uint64_t top, uint64_t w, uint64_t h, uint64_t width, uint64_t height, int scale,
                        uint64_t layers, const char *vertex, uint64_t m, uint64_t count, const char *texts, const float *values, const uint64_t *sizes) {
  if (!pml_card_begin(c)) return 1;
  const struct pml_card_scene s = { vertex, m, count, texts, values, sizes };
  struct pml_card_target *last = pml_card_picture(c, (int)width, (int)height, scale > 1, (int)layers, s);
  if (last) {
    c->Enable(0x0c11); c->Scissor((int)left, c->down - (int)(top + h), (int)w, (int)h);
    pml_card_paste(c, last->colors, x, y, vertex, m); c->Disable(0x0c11);
  }
  return pml_card_end(c);
}
