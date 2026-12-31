// Tasks for the parallel programs, as in pool.ml: a shared stack of tasks, and a thread that
// waits for a result runs other tasks. The number of threads is given by PML_WORKERS.
#include <pthread.h>
#include <stdlib.h>
#include <unistd.h>

// The first field of a structure with the arguments and the result.
typedef struct task { void (*run)(struct task *); struct task *next; int done; } task;

static pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static task *tasks;
static int stopped;

static void fork_task(task *t, void (*run)(task *)) {
  t->run = run;
  t->done = 0;
  pthread_mutex_lock(&mutex);
  t->next = tasks;
  tasks = t;
  pthread_cond_signal(&changed);
  pthread_mutex_unlock(&mutex);
}
// Run tasks until *finished.
static void work(int *finished) {
  pthread_mutex_lock(&mutex);
  while (!*finished) {
    task *t = tasks;
    if (!t) { pthread_cond_wait(&changed, &mutex); continue; }
    tasks = t->next;
    pthread_mutex_unlock(&mutex);
    t->run(t);
    pthread_mutex_lock(&mutex);
    t->done = 1;
    pthread_cond_broadcast(&changed);
  }
  pthread_mutex_unlock(&mutex);
}
static void join_task(task *t) { work(&t->done); }
// The same, but only t is run by this thread: another task could need the one that waits.
__attribute__((unused)) static void join_only(task *t) {
  pthread_mutex_lock(&mutex);
  task **p = &tasks;
  while (*p && *p != t) p = &(*p)->next;
  if (*p) {
    *p = t->next;
    pthread_mutex_unlock(&mutex);
    t->run(t);
    pthread_mutex_lock(&mutex);
    t->done = 1;
    pthread_cond_broadcast(&changed);
  }
  while (!t->done) pthread_cond_wait(&changed, &mutex);
  pthread_mutex_unlock(&mutex);
}

// Compute f(0), ..., f(n - 1), with a task for size of them.
typedef struct { task t; int first, last; void (*f)(int); } block_task;
static void run_block(task *t) {
  block_task *p = (block_task *)t;
  for (int i = p->first; i < p->last; i++) p->f(i);
}
__attribute__((unused)) static void parallel_for(int n, int size, void (*f)(int)) {
  int nb = (n + size - 1) / size;
  block_task *blocks = malloc(nb * sizeof(block_task));
  for (int c = 0; c < nb; c++) {
    blocks[c].first = c * size;
    blocks[c].last = c == nb - 1 ? n : (c + 1) * size;
    blocks[c].f = f;
    fork_task(&blocks[c].t, run_block);
  }
  for (int c = 0; c < nb; c++) join_task(&blocks[c].t);
  free(blocks);
}

static void *worker(void *arg) { work(&stopped); return arg; }
static void run_pool(void (*f)(void)) {
  char *s = getenv("PML_WORKERS");
  int n = s ? atoi(s) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  pthread_t *threads = malloc(n * sizeof(pthread_t));
  pthread_attr_t attr;   // room for the deep recursions
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, (size_t)1 << 30);
  for (int i = 1; i < n; i++) pthread_create(&threads[i], &attr, worker, 0);
  f();
  pthread_mutex_lock(&mutex);
  stopped = 1;
  pthread_cond_broadcast(&changed);
  pthread_mutex_unlock(&mutex);
  for (int i = 1; i < n; i++) pthread_join(threads[i], 0);
  free(threads);
}
