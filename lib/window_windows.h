/* A window of Windows: a thread owns it, and writes the events on a socket. It never calls PML. */
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct pml_window {
  SOCKET server, client;
  HWND window;
  HANDLE ready;
  WCHAR title[256];
  int width, height, error;
  CRITICAL_SECTION lock;
  int by_card;                          /* the card draws in the window, and there is no last picture */
  char *pixels;                         /* the last picture */
  int across, down;
  size_t size;
  int high;                             /* the first half of a letter in UTF-16 */
  HCURSOR cursor;                       /* the form of the mouse */
  char *pasted;                         /* the text of the clipboard */
};

/* If the socket is full, the event is lost. */
static void pml_window_event(struct pml_window *w, int kind, int a, int b, int c) {
  int32_t t[4] = { kind, a, b, c };
  if (w) send(w->server, (const char *)t, sizeof t, 0);
}

/* Two connected sockets: [client] is the one that [server] has accepted. */
static int pml_window_pair(struct pml_window *w) {
  WSADATA d;
  struct sockaddr_in a, me, him;
  int n = sizeof a, one = 1;
  unsigned long yes = 1;
  memset(&a, 0, sizeof a); a.sin_family = AF_INET; a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (WSAStartup(MAKEWORD(2, 2), &d)) return WSAEAFNOSUPPORT;
  SOCKET l = socket(AF_INET, SOCK_STREAM, 0);
  w->client = socket(AF_INET, SOCK_STREAM, 0); w->server = INVALID_SOCKET;
  int ok = !bind(l, (struct sockaddr *)&a, n) && !listen(l, 8) && !getsockname(l, (struct sockaddr *)&a, &n)
    && !connect(w->client, (struct sockaddr *)&a, n) && !getsockname(w->client, (struct sockaddr *)&me, &n);
  while (ok) {
    w->server = accept(l, (struct sockaddr *)&him, &n);
    if (w->server == INVALID_SOCKET) ok = 0;
    else if (him.sin_port == me.sin_port && him.sin_addr.s_addr == me.sin_addr.s_addr) break;
    else closesocket(w->server);        /* another program */
  }
  int e = ok ? 0 : WSAGetLastError();
  closesocket(l);
  if (ok) {
    ioctlsocket(w->server, (long)FIONBIO, &yes); ioctlsocket(w->client, (long)FIONBIO, &yes);
    setsockopt(w->server, IPPROTO_TCP, TCP_NODELAY, (const char *)&one, sizeof one);
  }
  return e;
}

/* 1 for Shift, 2 for Control and 4 for Alt. AltGr is Control and Alt, and it only writes letters. */
static int pml_window_held(void) {
  int s = GetKeyState(VK_SHIFT) < 0, c = GetKeyState(VK_CONTROL) < 0, a = GetKeyState(VK_MENU) < 0;
  return c && a ? s : s + 2 * c + 4 * a;
}

static LRESULT CALLBACK pml_window_message(HWND h, UINT m, WPARAM a, LPARAM b) {
  struct pml_window *w = (struct pml_window *)GetWindowLongPtrW(h, GWLP_USERDATA);
  int x = (short)LOWORD(b), y = (short)HIWORD(b);
  int button = m == WM_LBUTTONDOWN || m == WM_LBUTTONUP ? 1 : m == WM_MBUTTONDOWN || m == WM_MBUTTONUP ? 2 : 3;
  switch (m) {
  case WM_NCCREATE:
    SetWindowLongPtrW(h, GWLP_USERDATA, (LONG_PTR)((CREATESTRUCTW *)b)->lpCreateParams);
    break;
  case WM_KEYDOWN: case WM_SYSKEYDOWN:
    /* the letter of the key alone, for the shortcuts */
    pml_window_event(w, 0, (int)a, (int)(MapVirtualKeyW((UINT)a, MAPVK_VK_TO_CHAR) & 0x7fff), pml_window_held());
    break;
  case WM_CHAR:
    if (IS_HIGH_SURROGATE(a)) { w->high = (int)a; return 0; }
    pml_window_event(w, 7, IS_LOW_SURROGATE(a) ? 0x10000 + ((w->high & 0x3ff) << 10) + (int)(a & 0x3ff) : (int)a, 0, pml_window_held());
    return 0;
  case WM_MOUSEMOVE: pml_window_event(w, 1, x, y, 0); return 0;
  case WM_LBUTTONDOWN: case WM_MBUTTONDOWN: case WM_RBUTTONDOWN:
    SetCapture(h); pml_window_event(w, 2, x, y, button); return 0;
  case WM_LBUTTONUP: case WM_MBUTTONUP: case WM_RBUTTONUP:
    if (!(a & (MK_LBUTTON | MK_MBUTTON | MK_RBUTTON))) ReleaseCapture();
    pml_window_event(w, 3, x, y, button); return 0;
  case WM_MOUSEWHEEL: {                 /* the place is the one on the screen */
    POINT p = { x, y };
    ScreenToClient(h, &p); pml_window_event(w, 2, (int)p.x, (int)p.y, (short)HIWORD(a) > 0 ? 4 : 5);
    return 0;
  }
  case WM_SETCURSOR:
    if (!w || LOWORD(b) != HTCLIENT) break;
    SetCursor(w->cursor); return 1;
  case WM_ERASEBKGND: return 1;
  case WM_PAINT: {
    PAINTSTRUCT p;
    HDC c = BeginPaint(h, &p);
    EnterCriticalSection(&w->lock);
    if (w->pixels) {
      BITMAPINFO i; memset(&i, 0, sizeof i);
      i.bmiHeader.biSize = sizeof i.bmiHeader; i.bmiHeader.biWidth = w->across; i.bmiHeader.biHeight = -w->down;
      i.bmiHeader.biPlanes = 1; i.bmiHeader.biBitCount = 32; i.bmiHeader.biCompression = BI_RGB;
      SetDIBitsToDevice(c, 0, 0, (DWORD)w->across, (DWORD)w->down, 0, 0, 0, (UINT)w->down, w->pixels, &i, DIB_RGB_COLORS);
    }
    LeaveCriticalSection(&w->lock);
    EndPaint(h, &p);
    if (w->by_card) pml_window_event(w, 4, 0, 0, 0);
    return 0; }
  case WM_SIZE:
    if (a != SIZE_MINIMIZED) pml_window_event(w, 5, LOWORD(b), HIWORD(b), 0);
    return 0;
  case WM_CLOSE: pml_window_event(w, 6, 0, 0, 0); return 0;
  }
  return DefWindowProcW(h, m, a, b);
}

static DWORD WINAPI pml_window_thread(void *arg) {
  struct pml_window *w = (struct pml_window *)arg;
  WNDCLASSW c; memset(&c, 0, sizeof c);
  SetProcessDPIAware();
  c.style = CS_OWNDC;
  c.lpfnWndProc = pml_window_message; c.hInstance = GetModuleHandleW(0); c.lpszClassName = L"pml";
  c.hCursor = LoadCursorW(0, (LPCWSTR)IDC_ARROW);
  w->cursor = c.hCursor;
  RegisterClassW(&c);                   /* fails if it is not the first window: the class is already there */
  RECT r = { 0, 0, w->width, w->height };
  AdjustWindowRect(&r, WS_OVERLAPPEDWINDOW, 0);
  w->window = CreateWindowExW(0, L"pml", w->title, WS_OVERLAPPEDWINDOW, CW_USEDEFAULT, CW_USEDEFAULT,
                              r.right - r.left, r.bottom - r.top, 0, 0, c.hInstance, w);
  w->error = w->window ? 0 : (int)GetLastError();
  SetEvent(w->ready);
  if (w->error) return 0;
  ShowWindow(w->window, SW_SHOW);
  MSG m;
  while (GetMessageW(&m, 0, 0, 0) > 0) { TranslateMessage(&m); DispatchMessageW(&m); }
  return 0;
}

/* The events are read on [client], if [error] is 0. */
static struct pml_window *pml_window_open(const char *title, uint64_t n, uint64_t width, uint64_t height) {
  struct pml_window *w = (struct pml_window *)calloc(1, sizeof *w);
  w->width = (int)width; w->height = (int)height;
  MultiByteToWideChar(CP_UTF8, 0, title, (int)n, w->title, 255);
  InitializeCriticalSection(&w->lock);
  w->error = pml_window_pair(w);
  if (w->error) return w;
  w->ready = CreateEventW(0, 0, 0, 0);
  HANDLE t = CreateThread(0, 0, pml_window_thread, w, 0, 0);
  if (t) { WaitForSingleObject(w->ready, INFINITE); CloseHandle(t); } else w->error = (int)GetLastError();
  return w;
}

static int pml_window_show(struct pml_window *w, const char *pixels, uint64_t size, uint64_t across, uint64_t down) {
  EnterCriticalSection(&w->lock);
  if (size > w->size) { free(w->pixels); w->pixels = (char *)malloc(size); w->size = w->pixels ? size : 0; }
  if (w->pixels) { memcpy(w->pixels, pixels, size); w->across = (int)across; w->down = (int)down; }
  LeaveCriticalSection(&w->lock);
  return InvalidateRect(w->window, 0, 0) ? 0 : (int)GetLastError();
}

/* The form [k] of lib/pointer.pml. The thread of the window changes it, if the mouse is there. */
static int pml_window_point(struct pml_window *w, uint64_t k) {
  static const int forms[] = { 32512, 32649, 32513, 32646, 32644, 32645 };
  w->cursor = LoadCursorW(0, (LPCWSTR)(uintptr_t)forms[k < 6 ? k : 0]);
  POINT p;
  if (GetCursorPos(&p) && WindowFromPoint(p) == w->window) SetCursorPos(p.x, p.y);
  return 0;
}

/* The text of the clipboard. Windows wants "\r\n" at the end of the lines, and UTF-16. */
static int pml_window_copy(struct pml_window *w, const char *s, uint64_t n) {
  size_t more = 0, j = 0;
  for (uint64_t i = 0; i < n; i++) more += s[i] == '\n';
  char *t = (char *)malloc(n + more + 1);
  if (!t) return ERROR_OUTOFMEMORY;
  for (uint64_t i = 0; i < n; i++) { if (s[i] == '\n') t[j++] = '\r'; t[j++] = s[i]; }
  int k = MultiByteToWideChar(CP_UTF8, 0, t, (int)j, 0, 0), e = 0;
  HGLOBAL g = GlobalAlloc(GMEM_MOVEABLE, ((size_t)k + 1) * sizeof(WCHAR));
  WCHAR *u = g ? (WCHAR *)GlobalLock(g) : 0;
  if (u) { MultiByteToWideChar(CP_UTF8, 0, t, (int)j, u, k); u[k] = 0; GlobalUnlock(g); }
  free(t);
  if (!u || !OpenClipboard(w->window)) { e = (int)GetLastError(); if (g) GlobalFree(g); return e; }
  EmptyClipboard();
  if (!SetClipboardData(CF_UNICODETEXT, g)) { e = (int)GetLastError(); GlobalFree(g); }
  CloseClipboard();
  return e;
}
/* The number of bytes of the text, which is kept for [pml_window_take]. */
static uint64_t pml_window_ask(struct pml_window *w) {
  int n = 0;
  free(w->pasted); w->pasted = 0;
  if (!OpenClipboard(w->window)) return 0;
  HANDLE g = GetClipboardData(CF_UNICODETEXT);
  const WCHAR *u = g ? (const WCHAR *)GlobalLock(g) : 0;
  if (u) {
    n = WideCharToMultiByte(CP_UTF8, 0, u, -1, 0, 0, 0, 0);
    w->pasted = (char *)malloc((size_t)n + 1);
    if (w->pasted) n = WideCharToMultiByte(CP_UTF8, 0, u, -1, w->pasted, n, 0, 0);
    GlobalUnlock(g);
  }
  CloseClipboard();
  return w->pasted && n > 0 ? (uint64_t)n - 1 : 0;
}
static void pml_window_take(struct pml_window *w, char *t, uint64_t n) { if (w->pasted) memcpy(t, w->pasted, n); free(w->pasted); w->pasted = 0; }
