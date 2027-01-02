/* Drawing with the graphics card, by OpenGL: version 3.3 or more, or OpenGL ES 3. Nothing is shown: the picture is read back. The functions
   are found when the program runs, so that it also runs, and can be compiled, without them. */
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
  F(void, Uniform1fv, (int, int, const float *)) F(void, GenVertexArrays, (int, unsigned *)) F(void, BindVertexArray, (unsigned)) \
  F(void, GenFramebuffers, (int, unsigned *)) F(void, BindFramebuffer, (unsigned, unsigned)) \
  F(void, GenRenderbuffers, (int, unsigned *)) F(void, BindRenderbuffer, (unsigned, unsigned)) \
  F(void, RenderbufferStorage, (unsigned, unsigned, int, int)) F(void, FramebufferRenderbuffer, (unsigned, unsigned, unsigned, unsigned)) \
  F(unsigned, CheckFramebufferStatus, (unsigned)) F(void, Viewport, (int, int, int, int)) F(void, Enable, (unsigned)) \
  F(void, Disable, (unsigned)) F(void, ClearColor, (float, float, float, float)) F(void, Clear, (unsigned)) F(void, DrawArrays, (unsigned, int, int)) \
  F(void, ReadPixels, (int, int, int, int, unsigned, unsigned, void *)) F(unsigned, GetError, (void)) F(const unsigned char *, GetString, (unsigned)) \
  F(void, BlitFramebuffer, (int, int, int, int, int, int, int, int, unsigned, unsigned)) \
  F(void, GenTextures, (int, unsigned *)) F(void, BindTexture, (unsigned, unsigned)) F(void, ActiveTexture, (unsigned)) \
  F(void, TexImage2D, (unsigned, int, int, int, int, int, unsigned, unsigned, const void *)) F(void, TexParameteri, (unsigned, unsigned, int)) \
  F(void, FramebufferTexture2D, (unsigned, unsigned, unsigned, unsigned, int)) F(void, Uniform1i, (int, int))

enum { PML_CARD_PROGRAMS = 64, PML_CARD_LOG = 2000 };

struct pml_card {
#define F(result, name, args) result (PML_GL *name) args;
  PML_CARD_FUNCTIONS(F)
#undef F
  int started, ready, width, height, scale, es;
  unsigned array, frame, colors, depths;
  unsigned small, small_colors;         /* the picture, if the one of [frame] has [scale] x [scale] points for each pixel */
  /* two pictures with their depths, for the layers of transparent objects: each layer reads the one before */
  unsigned layers[2], layer_colors[2], layer_depths[2];
  int layer_width, layer_height;
  void *display, *surface, *context;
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
  HWND w = CreateWindowExA(0, "STATIC", "", WS_POPUP, 0, 0, 1, 1, 0, 0, GetModuleHandleA(0), 0);
  HDC d = GetDC(w);
  PIXELFORMATDESCRIPTOR p; memset(&p, 0, sizeof p);
  p.nSize = sizeof p; p.nVersion = 1; p.dwFlags = PFD_DRAW_TO_WINDOW | PFD_SUPPORT_OPENGL; p.iPixelType = PFD_TYPE_RGBA; p.cColorBits = 32;
  HMODULE g = LoadLibraryA("gdi32.dll");
  int (WINAPI *choose)(HDC, const PIXELFORMATDESCRIPTOR *) = (int (WINAPI *)(HDC, const PIXELFORMATDESCRIPTOR *))(uintptr_t)GetProcAddress(g, "ChoosePixelFormat");
  BOOL (WINAPI *set)(HDC, int, const PIXELFORMATDESCRIPTOR *) = (BOOL (WINAPI *)(HDC, int, const PIXELFORMATDESCRIPTOR *))(uintptr_t)GetProcAddress(g, "SetPixelFormat");
  HGLRC (WINAPI *create)(HDC) = (HGLRC (WINAPI *)(HDC))(uintptr_t)GetProcAddress(l, "wglCreateContext");
  c->display = (void *)d; c->surface = (void *)(uintptr_t)GetProcAddress(l, "wglMakeCurrent"); c->use = (void *)(uintptr_t)GetProcAddress(l, "wglGetProcAddress");
  return choose && set && create && set(d, choose(d, &p), &p) && (c->context = (void *)create(d));
}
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
  c->es = 1;
  return c->context != 0;
}
static int pml_card_enter(struct pml_card *c) {
  return (int)((unsigned (*)(void *, void *, void *, void *))c->use)(c->display, 0, 0, c->context);
}
static void pml_card_leave(struct pml_card *c) { ((unsigned (*)(void *, void *, void *, void *))c->use)(c->display, 0, 0, 0); }
#endif
#endif

/* The card is only started when it is needed. */
static struct pml_card *pml_card_open(void) { return (struct pml_card *)calloc(1, sizeof(struct pml_card)); }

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
      c->GenFramebuffers(1, &c->frame); c->GenRenderbuffers(1, &c->colors); c->GenRenderbuffers(1, &c->depths);
      c->GenFramebuffers(1, &c->small); c->GenRenderbuffers(1, &c->small_colors);
      c->GenFramebuffers(2, c->layers); c->GenTextures(2, c->layer_colors); c->GenTextures(2, c->layer_depths);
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

static void pml_card_texture(struct pml_card *c, unsigned t, int kind, unsigned format, unsigned type, unsigned place) {
  const unsigned textures = 0x0de1;
  c->BindTexture(textures, t); c->TexImage2D(textures, 0, kind, c->layer_width, c->layer_height, 0, format, type, 0);
  c->TexParameteri(textures, 0x2801, 0x2600); c->TexParameteri(textures, 0x2800, 0x2600);      /* no mean of several points */
  c->TexParameteri(textures, 0x2802, 0x812f); c->TexParameteri(textures, 0x2803, 0x812f);
  c->FramebufferTexture2D(0x8d40, place, textures, t, 0);
}
/* The size of the pictures of the layers. */
static int pml_card_layers(struct pml_card *c, int width, int height) {
  if (c->layer_width != width || c->layer_height != height) {
    c->layer_width = width; c->layer_height = height; c->ActiveTexture(0x84c0);
    for (int i = 0; i < 2; i++) {
      c->BindFramebuffer(0x8d40, c->layers[i]);
      pml_card_texture(c, c->layer_colors[i], 0x8058, 0x1908, 0x1401, 0x8ce0); pml_card_texture(c, c->layer_depths[i], 0x8cac, 0x1902, 0x1406, 0x8d00);
      if (c->CheckFramebufferStatus(0x8d40) != 0x8cd5) { c->layer_width = 0; return 0; }
    }
  }
  return 1;
}
/* Draw all the objects, in one layer. */
static void pml_card_objects(struct pml_card *c, const char *vertex, uint64_t m, uint64_t count, const char *texts, const float *values,
                             const uint64_t *sizes, int layer) {
  for (uint64_t i = 0; i < count; i++) {
    unsigned p = pml_card_program(c, vertex, m, texts, sizes[2 * i]);
    if (!p) break;
    c->UseProgram(p);
    if (sizes[2 * i + 1]) c->Uniform1fv(c->GetUniformLocation(p, "u"), (int)sizes[2 * i + 1], values);
    if (layer >= 0) {
      c->Uniform1i(c->GetUniformLocation(p, "layer"), layer); c->Uniform1i(c->GetUniformLocation(p, "depths"), 0);
      c->Uniform1i(c->GetUniformLocation(p, "colors"), 1);
    }
    c->DrawArrays(4, 0, 3);
    texts += sizes[2 * i]; values += sizes[2 * i + 1];
  }
}

/* Draw [count] objects in [pixels], 4 bytes for each pixel. The texts are one after the other in [texts], and the variables in [values]:
   [sizes] has the size of the text and the number of variables of each object. With [scale] = 2, a pixel is the mean of 4 points.
   With more than one of [layers], the texts are the ones for transparent objects. The result is 0, or 1 if [log] has an error. */
static int pml_card_draw_all(struct pml_card *c, char *pixels, uint64_t w, uint64_t h, int scale, uint64_t layers, const char *vertex, uint64_t m, uint64_t count,
                         const char *texts, const float *values, const uint64_t *sizes) {
  const unsigned frames = 0x8d40, renders = 0x8d41;
  const int width = (int)w * scale, height = (int)h * scale;
  c->log[0] = 0;
  if (!pml_card_enter(c)) { pml_card_error(c, "the context of OpenGL cannot be used"); pml_card_leave(c); return 1; }
  c->BindVertexArray(c->array); c->BindFramebuffer(frames, c->frame);
  if (c->width != width || c->height != height || c->scale != scale) {
    c->BindRenderbuffer(renders, c->colors); c->RenderbufferStorage(renders, 0x8058, width, height);
    c->BindRenderbuffer(renders, c->depths); c->RenderbufferStorage(renders, 0x8cac, width, height);
    c->FramebufferRenderbuffer(frames, 0x8ce0, renders, c->colors); c->FramebufferRenderbuffer(frames, 0x8d00, renders, c->depths);
    if (scale > 1) {
      c->BindRenderbuffer(renders, c->small_colors); c->RenderbufferStorage(renders, 0x8058, (int)w, (int)h);
      c->BindFramebuffer(frames, c->small); c->FramebufferRenderbuffer(frames, 0x8ce0, renders, c->small_colors); c->BindFramebuffer(frames, c->frame);
    }
    c->width = width; c->height = height; c->scale = scale;
  }
  if (c->CheckFramebufferStatus(frames) != 0x8cd5 || (layers > 1 && !pml_card_layers(c, width, height))) { pml_card_error(c, "this size is refused"); c->width = 0; }
  else {
    c->Viewport(0, 0, width, height); c->Enable(0x0b71); c->Disable(0x0be2); c->Disable(0x0bd0);
    c->ClearColor(0, 0, 0, 0);
    unsigned last = c->frame;
    if (layers <= 1) { c->BindFramebuffer(frames, last); c->Clear(0x4100); pml_card_objects(c, vertex, m, count, texts, values, sizes, -1); }
    else for (int i = 0; i < (int)layers; i++) {
      int old = 1 - i % 2;
      last = c->layers[i % 2];
      c->BindFramebuffer(frames, last);
      if (i) {
        /* what was seen is still seen where there is nothing more */
        c->BindFramebuffer(0x8ca8, c->layers[old]); c->BlitFramebuffer(0, 0, width, height, 0, 0, width, height, 0x4000, 0x2600);
        c->BindFramebuffer(frames, last);
      }
      c->Clear(i ? 0x100 : 0x4100);
      c->ActiveTexture(0x84c0); c->BindTexture(0x0de1, c->layer_depths[old]); c->ActiveTexture(0x84c1); c->BindTexture(0x0de1, c->layer_colors[old]);
      pml_card_objects(c, vertex, m, count, texts, values, sizes, i);
    }
    if (scale > 1) {
      /* the large picture is read and [small] is written, and then [small] is read */
      c->BindFramebuffer(0x8ca8, last); c->BindFramebuffer(0x8ca9, c->small); c->BlitFramebuffer(0, 0, width, height, 0, 0, (int)w, (int)h, 0x4000, 0x2601);
      c->BindFramebuffer(0x8ca8, c->small);
    }
    else c->BindFramebuffer(0x8ca8, last);
    c->ReadPixels(0, 0, (int)w, (int)h, 0x1908, 0x1401, pixels);
    if (c->GetError()) pml_card_error(c, "an error of OpenGL");
  }
  pml_card_leave(c);
  return c->log[0] != 0;
}
static int pml_card_draw(struct pml_card *c, char *pixels, uint64_t width, uint64_t height, int scale, uint64_t layers, const char *vertex, uint64_t m, uint64_t count,
                         const char *texts, const float *values, const uint64_t *sizes) {
  if (!pml_card_ready(c)) return 1;
  pml_card_lock();
  int r = pml_card_draw_all(c, pixels, width, height, scale, layers, vertex, m, count, texts, values, sizes);
  pml_card_unlock();
  return r;
}
