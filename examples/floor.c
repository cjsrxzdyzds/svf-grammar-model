#include "aliascheck.h"
struct S { int *x; int *y; };
int main(int argc, char **argv)
{
    struct S s;
    struct S *a = &s;
    int **q = (int **)((char *)a + 8 * (argc > 0));
    int **r = &a->y;
    MAYALIAS(q, r);
    return 0;
}
