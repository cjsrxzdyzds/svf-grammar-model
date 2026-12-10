#include "aliascheck.h"

struct S { int a; int b; };

struct S *g;

__attribute__((noinline)) int main(int argc, char **argv)
{
    struct S o;
    long i = argc;
    g = &o;
    char *q = (char *)g + i;
    MAYALIAS(q, &o.b);
    return 0;
}
