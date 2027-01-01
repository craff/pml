/* {5 Ctrl-C} */

/* The program asks for these functions in the C code of its files: without them, a signal stops it at once. The
   second signal always does. */
static _Atomic int interrupted;

/* What to call when a signal comes, only once. The lock is also taken by the signal: its thread must not have it. */
static int interrupt_lock;
static void (*on_interrupt)(intptr_t, int);
static intptr_t interrupt_arg = -1;

static void call_interrupt(void) {
  void (*f)(intptr_t, int) = on_interrupt;
  if (f && interrupted) { on_interrupt = 0; f(interrupt_arg, 0); }
}
static void interrupt(void) {
  interrupted = 1;
  while (__atomic_exchange_n(&interrupt_lock, 1, __ATOMIC_ACQUIRE));
  call_interrupt();
  __atomic_store_n(&interrupt_lock, 0, __ATOMIC_RELEASE);
}
/* Without [f], forget the function if it has the argument [who]: the result is 1 if it was already called. It is not
   running any more at the end. */
static int set_interrupt(void (*f)(intptr_t, int), intptr_t who) {
  while (__atomic_exchange_n(&interrupt_lock, 1, __ATOMIC_ACQUIRE));
  int same = interrupt_arg == who, called = same && interrupted && !on_interrupt;
  if (f) { on_interrupt = f; interrupt_arg = who; call_interrupt(); }
  else if (same) { on_interrupt = 0; interrupt_arg = -1; }
  __atomic_store_n(&interrupt_lock, 0, __ATOMIC_RELEASE);
  return called;
}

#ifdef _WIN32
static BOOL WINAPI on_signal(DWORD type) {
  if (type != CTRL_C_EVENT && type != CTRL_BREAK_EVENT) return FALSE;
  if (interrupted) return FALSE;
  interrupt();
  return TRUE;
}
void pml_catch_interrupt(void) { SetConsoleCtrlHandler(on_signal, TRUE); }
int pml_on_interrupt(void (*f)(intptr_t, int), intptr_t who) { return set_interrupt(f, who); }
#else
static const int stop_signals[2] = { SIGINT, SIGTERM };
static sigset_t stop_set(void) {
  sigset_t s;
  sigemptyset(&s);
  for (int i = 0; i < 2; i++) sigaddset(&s, stop_signals[i]);
  return s;
}
static void on_signal(int signal_number) {
  int e = errno;
  for (int i = 0; i < 2; i++) signal(stop_signals[i], SIG_DFL);
  interrupt();
  errno = e;
}
/* A signal that is ignored when the program starts stays ignored: a shell does it for a program in the background. */
void pml_catch_interrupt(void) {
  struct sigaction a = { .sa_handler = on_signal, .sa_flags = SA_RESTART, .sa_mask = stop_set() }, old;
  for (int i = 0; i < 2; i++)
    if (!sigaction(stop_signals[i], 0, &old) && old.sa_handler != SIG_IGN) sigaction(stop_signals[i], &a, 0);
}
int pml_on_interrupt(void (*f)(intptr_t, int), intptr_t who) {
  sigset_t s = stop_set(), old;
  pthread_sigmask(SIG_BLOCK, &s, &old);
  int called = set_interrupt(f, who);
  pthread_sigmask(SIG_SETMASK, &old, 0);
  return called;
}
#endif
int pml_is_interrupted(void) { return interrupted; }

