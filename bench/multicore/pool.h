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

static void *worker(void *arg) { work(&stopped); return arg; }
static void run_pool(void (*f)(void)) {
  char *s = getenv("PML_WORKERS");
  int n = s ? atoi(s) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  pthread_t *threads = malloc(n * sizeof(pthread_t));
  for (int i = 1; i < n; i++) pthread_create(&threads[i], 0, worker, 0);
  f();
  pthread_mutex_lock(&mutex);
  stopped = 1;
  pthread_cond_broadcast(&changed);
  pthread_mutex_unlock(&mutex);
  for (int i = 1; i < n; i++) pthread_join(threads[i], 0);
  free(threads);
}
