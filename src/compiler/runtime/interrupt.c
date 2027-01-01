/* {5 Ctrl-C} */

/* The program asks for these functions in the C code of its files: without them, a signal stops it at once. The
   second signal always does. */
static _Atomic int interrupted;
static void (*_Atomic on_interrupt)(intptr_t, int);
static _Atomic intptr_t interrupt_arg;

static void interrupt(void) {
  interrupted = 1;
  void (*f)(intptr_t, int) = on_interrupt;
  if (f) f(interrupt_arg, 0);
}

#ifdef _WIN32
static BOOL WINAPI on_signal(DWORD type) {
  if (type != CTRL_C_EVENT && type != CTRL_BREAK_EVENT) return FALSE;
  if (interrupted) return FALSE;
  interrupt();
  return TRUE;
}
void pml_catch_interrupt(void) { SetConsoleCtrlHandler(on_signal, TRUE); }
#else
static void on_signal(int signal) { interrupt(); }
void pml_catch_interrupt(void) {
  struct sigaction a = { .sa_handler = on_signal, .sa_flags = SA_RESTART | SA_RESETHAND };
  sigaction(SIGINT, &a, 0);
  sigaction(SIGTERM, &a, 0);
}
#endif
int pml_is_interrupted(void) { return interrupted; }

/* [f] is called with [who] in the signal, or now if it is too late. */
void pml_on_interrupt(void (*f)(intptr_t, int), intptr_t who) {
  interrupt_arg = who;
  on_interrupt = f;
  if (f && interrupted) f(who, 0);
}

