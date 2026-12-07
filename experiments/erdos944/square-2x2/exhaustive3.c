/* Enumerate every ten-set containing zero in squareGraph 3 2 2. */
#include <stdint.h>
#include <stdio.h>

enum { SIDE = 3, ORDER = 4 * SIDE * SIDE + 1, SIZE = SIDE * SIDE + 1 };

static int adjacent[ORDER][ORDER];
static int minimum = SIZE * (SIZE - 1) / 2;
static unsigned long subsets;

static void enumerate(int chosen[SIZE], int size, int start, int edges) {
    if (size == SIZE) {
        ++subsets;
        if (edges < minimum) minimum = edges;
        return;
    }
    for (int x = start; x <= ORDER - (SIZE - size); ++x) {
        int added = 0;
        for (int i = 0; i < size; ++i) added += adjacent[x][chosen[i]];
        chosen[size] = x;
        enumerate(chosen, size + 1, x + 1, edges + added);
    }
}

int main(void) {
    /* Two translated tiles intersect exactly when their origins differ by
       a short displacement. Build adjacency independently from this test. */
    uint64_t tiles[ORDER] = {0};
    for (int x = 0; x < ORDER; ++x) {
        for (int i = 0; i < SIDE; ++i) {
            for (int j = 0; j < SIDE; ++j) {
                int site = (x + i + 2 * SIDE * j) % ORDER;
                tiles[x] |= UINT64_C(1) << site;
            }
        }
    }
    for (int x = 0; x < ORDER; ++x) {
        for (int y = 0; y < ORDER; ++y) adjacent[x][y] = (tiles[x] & tiles[y]) == 0;
    }

    int chosen[SIZE] = {0};
    enumerate(chosen, 1, 1, 0);
    printf("s=3 unpruned sets=%lu minimum=%d\n", subsets, minimum);
    return subsets == 94143280UL && minimum == SIDE ? 0 : 1;
}
