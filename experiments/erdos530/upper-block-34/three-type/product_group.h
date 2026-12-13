/* Arithmetic for the three-type searches. With no factors the group is Z/N.
   Otherwise the factors, listed least significant coordinate first, give
   a product of cyclic groups. Each unit acts by multiplication in each
   coordinate. Together with translations these maps form an affine group. */
#ifndef THREE_TYPE_PRODUCT_GROUP_H
#define THREE_TYPE_PRODUCT_GROUP_H

#include <stdio.h>
#include <stdlib.h>

static unsigned char group_sum[128][128], group_diff[128][128];
static unsigned char group_scale[128][128];
static int group_unit_count;

static inline int group_add(int a, int b) { return group_sum[a][b]; }
static inline int group_sub(int a, int b) { return group_diff[a][b]; }

static inline int group_affine(int unit, int point, int translation) {
    return group_add(group_scale[unit][point], translation);
}

static int group_gcd(int a, int b) {
    while (b != 0) {
        int next = a % b;
        a = b;
        b = next;
    }
    return a;
}

static int init_group(int order, int factor_count, char **factors) {
    int radix[7];  /* 2^7 is the largest supported order. */
    int explicit_factors = factor_count != 0;
    if (factor_count == 0) {
        radix[0] = order;
        factor_count = 1;
    } else {
        int remaining = order;
        if (factor_count > 7) return 0;
        for (int i = 0; i < factor_count; i++) {
            char *end;
            long factor = strtol(factors[i], &end, 10);
            if (*end != '\0' || factor < 2 || factor > remaining || remaining % factor != 0)
                return 0;
            radix[i] = (int)factor;
            remaining /= radix[i];
        }
        if (remaining != 1) return 0;
    }

    group_unit_count = 0;
    for (int x = 0; x < order; x++) {
        int is_unit = 1;
        int digit[7];
        int place = 1;
        for (int i = 0; i < factor_count; i++) {
            digit[i] = x / place % radix[i];
            if (group_gcd(digit[i], radix[i]) != 1) is_unit = 0;
            place *= radix[i];
        }
        for (int y = 0; y < order; y++) {
            int sum = 0, diff = 0, scaled = 0;
            place = 1;
            for (int i = 0; i < factor_count; i++) {
                int base = radix[i], a = digit[i];
                int b = y / place % base;
                sum += place * ((a + b) % base);
                diff += place * ((a + base - b) % base);
                scaled += place * ((a * b) % base);
                place *= base;
            }
            group_sum[x][y] = sum;
            group_diff[x][y] = diff;
            if (is_unit) group_scale[group_unit_count][y] = scaled;
        }
        if (is_unit) group_unit_count++;
    }
    if (explicit_factors) {
        printf("group = C%d", radix[0]);
        for (int i = 1; i < factor_count; i++) printf(" x C%d", radix[i]);
        printf("\n");
    }
    return 1;
}
#endif
