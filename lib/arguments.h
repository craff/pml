/* The arguments of the program. The system gives them to this function before it starts [main]. */
#ifdef _WIN32
#include <stdlib.h>
#define pml_arguments_count __argc
#define pml_arguments __argv
#else
static int pml_arguments_count;
static char **pml_arguments;
__attribute__((constructor)) static void pml_arguments_start(int n, char **v) { pml_arguments_count = n; pml_arguments = v; }
#endif
