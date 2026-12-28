// Generated: the C side of `cabi.vst`. Each function counts what arrived wrong.
#include <stdarg.h>
typedef struct {
    unsigned char f0;
    signed char f1;
    unsigned char f2;
} Bytes3;
typedef struct {
    short f0;
    short f1;
    short f2;
} Halves;
typedef struct {
    int f0;
    int f1;
} Pair32;
typedef struct {
    long f0;
    long f1;
} Pair64;
typedef struct {
    long f0;
    signed char f1;
} IntByte;
typedef struct {
    float f0;
    float f1;
} Floats2;
typedef struct {
    float f0;
    float f1;
    float f2;
} Floats3;
typedef struct {
    float f0;
    float f1;
    float f2;
    float f3;
} Floats4;
typedef struct {
    float f0[5];
} Floats5;
typedef struct {
    double f0;
} Doubles1;
typedef struct {
    double f0;
    double f1;
} Doubles2;
typedef struct {
    double f0;
    double f1;
    double f2;
} Doubles3;
typedef struct {
    int f0;
    float f1;
} IntFloat;
typedef struct {
    float f0;
    int f1;
} FloatInt;
typedef struct {
    double f0;
    long f1;
} DoubleInt;
typedef struct {
    long f0;
    double f1;
} IntDouble;
typedef struct {
    float f0;
    float f1;
    int f2;
} FloatsInt;
typedef struct {
    float f0;
    double f1;
} FloatDouble;
typedef struct {
    int f0[5];
} Array5;
typedef struct {
    long f0;
    long f1;
    long f2;
    long f3;
} Big;
Bytes3 c_Bytes3_near(long a0, Bytes3 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 1) + (s.f1 != 4) + (s.f2 != 7) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    return s;
}
Bytes3 v_Bytes3_near(long, Bytes3, long, int *);
Bytes3 c_Bytes3_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Bytes3 s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 1) + (s.f1 != 4) + (s.f2 != 7) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    return s;
}
Bytes3 v_Bytes3_late(long, long, long, long, long, double, double, double, double, double, double, double, Bytes3, long, int *);
Halves c_Halves_near(long a0, Halves s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 8) + (s.f1 != 11) + (s.f2 != 14) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    return s;
}
Halves v_Halves_near(long, Halves, long, int *);
Pair32 c_Pair32_near(long a0, Pair32 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 15) + (s.f1 != 18) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Pair32 v_Pair32_near(long, Pair32, long, int *);
Pair64 c_Pair64_near(long a0, Pair64 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 22) + (s.f1 != 25) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Pair64 v_Pair64_near(long, Pair64, long, int *);
Pair64 c_Pair64_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Pair64 s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 22) + (s.f1 != 25) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Pair64 v_Pair64_late(long, long, long, long, long, double, double, double, double, double, double, double, Pair64, long, int *);
IntByte c_IntByte_near(long a0, IntByte s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 29) + (s.f1 != 32) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
IntByte v_IntByte_near(long, IntByte, long, int *);
Floats2 c_Floats2_near(long a0, Floats2 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 36) + (s.f1 != 39) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Floats2 v_Floats2_near(long, Floats2, long, int *);
Floats2 c_Floats2_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Floats2 s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 36) + (s.f1 != 39) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Floats2 v_Floats2_late(long, long, long, long, long, double, double, double, double, double, double, double, Floats2, long, int *);
Floats3 c_Floats3_near(long a0, Floats3 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 43) + (s.f1 != 46) + (s.f2 != 49) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    return s;
}
Floats3 v_Floats3_near(long, Floats3, long, int *);
Floats4 c_Floats4_near(long a0, Floats4 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 50) + (s.f1 != 3) + (s.f2 != 6) + (s.f3 != 9) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    s.f3 += 1;
    return s;
}
Floats4 v_Floats4_near(long, Floats4, long, int *);
Floats4 c_Floats4_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Floats4 s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 50) + (s.f1 != 3) + (s.f2 != 6) + (s.f3 != 9) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    s.f3 += 1;
    return s;
}
Floats4 v_Floats4_late(long, long, long, long, long, double, double, double, double, double, double, double, Floats4, long, int *);
Floats5 c_Floats5_near(long a0, Floats5 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0[0] != 7) + (s.f0[1] != 10) + (s.f0[2] != 13) + (s.f0[3] != 16) + (s.f0[4] != 19) + (after != 99);
    s.f0[0] += 1;
    s.f0[1] += 1;
    s.f0[2] += 1;
    s.f0[3] += 1;
    s.f0[4] += 1;
    return s;
}
Floats5 v_Floats5_near(long, Floats5, long, int *);
Doubles1 c_Doubles1_near(long a0, Doubles1 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 14) + (after != 99);
    s.f0 += 1;
    return s;
}
Doubles1 v_Doubles1_near(long, Doubles1, long, int *);
Doubles2 c_Doubles2_near(long a0, Doubles2 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 21) + (s.f1 != 24) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Doubles2 v_Doubles2_near(long, Doubles2, long, int *);
Doubles2 c_Doubles2_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Doubles2 s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 21) + (s.f1 != 24) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
Doubles2 v_Doubles2_late(long, long, long, long, long, double, double, double, double, double, double, double, Doubles2, long, int *);
Doubles3 c_Doubles3_near(long a0, Doubles3 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 28) + (s.f1 != 31) + (s.f2 != 34) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    return s;
}
Doubles3 v_Doubles3_near(long, Doubles3, long, int *);
IntFloat c_IntFloat_near(long a0, IntFloat s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 35) + (s.f1 != 38) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
IntFloat v_IntFloat_near(long, IntFloat, long, int *);
IntFloat c_IntFloat_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, IntFloat s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 35) + (s.f1 != 38) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
IntFloat v_IntFloat_late(long, long, long, long, long, double, double, double, double, double, double, double, IntFloat, long, int *);
FloatInt c_FloatInt_near(long a0, FloatInt s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 42) + (s.f1 != 45) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
FloatInt v_FloatInt_near(long, FloatInt, long, int *);
DoubleInt c_DoubleInt_near(long a0, DoubleInt s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 49) + (s.f1 != 2) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
DoubleInt v_DoubleInt_near(long, DoubleInt, long, int *);
DoubleInt c_DoubleInt_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, DoubleInt s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 49) + (s.f1 != 2) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
DoubleInt v_DoubleInt_late(long, long, long, long, long, double, double, double, double, double, double, double, DoubleInt, long, int *);
IntDouble c_IntDouble_near(long a0, IntDouble s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 6) + (s.f1 != 9) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
IntDouble v_IntDouble_near(long, IntDouble, long, int *);
FloatsInt c_FloatsInt_near(long a0, FloatsInt s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 13) + (s.f1 != 16) + (s.f2 != 19) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    return s;
}
FloatsInt v_FloatsInt_near(long, FloatsInt, long, int *);
FloatDouble c_FloatDouble_near(long a0, FloatDouble s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 20) + (s.f1 != 23) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    return s;
}
FloatDouble v_FloatDouble_near(long, FloatDouble, long, int *);
Array5 c_Array5_near(long a0, Array5 s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0[0] != 27) + (s.f0[1] != 30) + (s.f0[2] != 33) + (s.f0[3] != 36) + (s.f0[4] != 39) + (after != 99);
    s.f0[0] += 1;
    s.f0[1] += 1;
    s.f0[2] += 1;
    s.f0[3] += 1;
    s.f0[4] += 1;
    return s;
}
Array5 v_Array5_near(long, Array5, long, int *);
Array5 c_Array5_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Array5 s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0[0] != 27) + (s.f0[1] != 30) + (s.f0[2] != 33) + (s.f0[3] != 36) + (s.f0[4] != 39) + (after != 99);
    s.f0[0] += 1;
    s.f0[1] += 1;
    s.f0[2] += 1;
    s.f0[3] += 1;
    s.f0[4] += 1;
    return s;
}
Array5 v_Array5_late(long, long, long, long, long, double, double, double, double, double, double, double, Array5, long, int *);
Big c_Big_near(long a0, Big s, long after, int *bad) {
    *bad += (a0 != 1) + (s.f0 != 34) + (s.f1 != 37) + (s.f2 != 40) + (s.f3 != 43) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    s.f3 += 1;
    return s;
}
Big v_Big_near(long, Big, long, int *);
Big c_Big_late(long a0, long a1, long a2, long a3, long a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11, Big s, long after, int *bad) {
    *bad += (a0 != 1) + (a1 != 2) + (a2 != 3) + (a3 != 4) + (a4 != 5) + (a5 != 6) + (a6 != 7) + (a7 != 8) + (a8 != 9) + (a9 != 10) + (a10 != 11) + (a11 != 12) + (s.f0 != 34) + (s.f1 != 37) + (s.f2 != 40) + (s.f3 != 43) + (after != 99);
    s.f0 += 1;
    s.f1 += 1;
    s.f2 += 1;
    s.f3 += 1;
    return s;
}
Big v_Big_late(long, long, long, long, long, double, double, double, double, double, double, double, Big, long, int *);
typedef union { long whole; double real; } Either;
typedef union { float one; float two[2]; } Reals;
Either c_either(Either e) { e.whole += 1; return e; }
Reals c_reals(Reals r) { r.two[1] += 1; return r; }
enum colour { red = 3, blue = 9 };
int c_colour(int c) { return c == red ? blue : red; }
int *c_maybe(int *p) { if (p) *p += 1; return p; }
void c_bump(Pair32 *p) { p->f0 += 1; p->f1 += 2; }
_Bool c_not(_Bool b) { return !b; }
unsigned char c_low(unsigned char x, signed char y, short z, unsigned int w) { return x + y + z + w; }
double c_sum(int count, ...) {
    va_list list;
    va_start(list, count);
    double total = 0;
    for (int i = 0; i < count; i++) {
        total += va_arg(list, int);
        total += va_arg(list, long);
        total += va_arg(list, double);
        total += *va_arg(list, int *);
    }
    va_end(list);
    return total;
}
void v_bump(Pair32 *p);

int c_checks(void) {
    int bad = 0;
    Bytes3 s0 = { 1, 4, 7 };
    Bytes3 got0 = v_Bytes3_near(1, s0, 99, &bad);
    bad += (got0.f0 != 2) + (got0.f1 != 5) + (got0.f2 != 8);
    Bytes3 s1 = { 1, 4, 7 };
    Bytes3 got1 = v_Bytes3_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s1, 99, &bad);
    bad += (got1.f0 != 2) + (got1.f1 != 5) + (got1.f2 != 8);
    Halves s2 = { 8, 11, 14 };
    Halves got2 = v_Halves_near(1, s2, 99, &bad);
    bad += (got2.f0 != 9) + (got2.f1 != 12) + (got2.f2 != 15);
    Pair32 s3 = { 15, 18 };
    Pair32 got3 = v_Pair32_near(1, s3, 99, &bad);
    bad += (got3.f0 != 16) + (got3.f1 != 19);
    Pair64 s4 = { 22, 25 };
    Pair64 got4 = v_Pair64_near(1, s4, 99, &bad);
    bad += (got4.f0 != 23) + (got4.f1 != 26);
    Pair64 s5 = { 22, 25 };
    Pair64 got5 = v_Pair64_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s5, 99, &bad);
    bad += (got5.f0 != 23) + (got5.f1 != 26);
    IntByte s6 = { 29, 32 };
    IntByte got6 = v_IntByte_near(1, s6, 99, &bad);
    bad += (got6.f0 != 30) + (got6.f1 != 33);
    Floats2 s7 = { 36, 39 };
    Floats2 got7 = v_Floats2_near(1, s7, 99, &bad);
    bad += (got7.f0 != 37) + (got7.f1 != 40);
    Floats2 s8 = { 36, 39 };
    Floats2 got8 = v_Floats2_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s8, 99, &bad);
    bad += (got8.f0 != 37) + (got8.f1 != 40);
    Floats3 s9 = { 43, 46, 49 };
    Floats3 got9 = v_Floats3_near(1, s9, 99, &bad);
    bad += (got9.f0 != 44) + (got9.f1 != 47) + (got9.f2 != 50);
    Floats4 s10 = { 50, 3, 6, 9 };
    Floats4 got10 = v_Floats4_near(1, s10, 99, &bad);
    bad += (got10.f0 != 51) + (got10.f1 != 4) + (got10.f2 != 7) + (got10.f3 != 10);
    Floats4 s11 = { 50, 3, 6, 9 };
    Floats4 got11 = v_Floats4_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s11, 99, &bad);
    bad += (got11.f0 != 51) + (got11.f1 != 4) + (got11.f2 != 7) + (got11.f3 != 10);
    Floats5 s12 = { {7, 10, 13, 16, 19} };
    Floats5 got12 = v_Floats5_near(1, s12, 99, &bad);
    bad += (got12.f0[0] != 8) + (got12.f0[1] != 11) + (got12.f0[2] != 14) + (got12.f0[3] != 17) + (got12.f0[4] != 20);
    Doubles1 s13 = { 14 };
    Doubles1 got13 = v_Doubles1_near(1, s13, 99, &bad);
    bad += (got13.f0 != 15);
    Doubles2 s14 = { 21, 24 };
    Doubles2 got14 = v_Doubles2_near(1, s14, 99, &bad);
    bad += (got14.f0 != 22) + (got14.f1 != 25);
    Doubles2 s15 = { 21, 24 };
    Doubles2 got15 = v_Doubles2_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s15, 99, &bad);
    bad += (got15.f0 != 22) + (got15.f1 != 25);
    Doubles3 s16 = { 28, 31, 34 };
    Doubles3 got16 = v_Doubles3_near(1, s16, 99, &bad);
    bad += (got16.f0 != 29) + (got16.f1 != 32) + (got16.f2 != 35);
    IntFloat s17 = { 35, 38 };
    IntFloat got17 = v_IntFloat_near(1, s17, 99, &bad);
    bad += (got17.f0 != 36) + (got17.f1 != 39);
    IntFloat s18 = { 35, 38 };
    IntFloat got18 = v_IntFloat_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s18, 99, &bad);
    bad += (got18.f0 != 36) + (got18.f1 != 39);
    FloatInt s19 = { 42, 45 };
    FloatInt got19 = v_FloatInt_near(1, s19, 99, &bad);
    bad += (got19.f0 != 43) + (got19.f1 != 46);
    DoubleInt s20 = { 49, 2 };
    DoubleInt got20 = v_DoubleInt_near(1, s20, 99, &bad);
    bad += (got20.f0 != 50) + (got20.f1 != 3);
    DoubleInt s21 = { 49, 2 };
    DoubleInt got21 = v_DoubleInt_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s21, 99, &bad);
    bad += (got21.f0 != 50) + (got21.f1 != 3);
    IntDouble s22 = { 6, 9 };
    IntDouble got22 = v_IntDouble_near(1, s22, 99, &bad);
    bad += (got22.f0 != 7) + (got22.f1 != 10);
    FloatsInt s23 = { 13, 16, 19 };
    FloatsInt got23 = v_FloatsInt_near(1, s23, 99, &bad);
    bad += (got23.f0 != 14) + (got23.f1 != 17) + (got23.f2 != 20);
    FloatDouble s24 = { 20, 23 };
    FloatDouble got24 = v_FloatDouble_near(1, s24, 99, &bad);
    bad += (got24.f0 != 21) + (got24.f1 != 24);
    Array5 s25 = { {27, 30, 33, 36, 39} };
    Array5 got25 = v_Array5_near(1, s25, 99, &bad);
    bad += (got25.f0[0] != 28) + (got25.f0[1] != 31) + (got25.f0[2] != 34) + (got25.f0[3] != 37) + (got25.f0[4] != 40);
    Array5 s26 = { {27, 30, 33, 36, 39} };
    Array5 got26 = v_Array5_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s26, 99, &bad);
    bad += (got26.f0[0] != 28) + (got26.f0[1] != 31) + (got26.f0[2] != 34) + (got26.f0[3] != 37) + (got26.f0[4] != 40);
    Big s27 = { 34, 37, 40, 43 };
    Big got27 = v_Big_near(1, s27, 99, &bad);
    bad += (got27.f0 != 35) + (got27.f1 != 38) + (got27.f2 != 41) + (got27.f3 != 44);
    Big s28 = { 34, 37, 40, 43 };
    Big got28 = v_Big_late(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, s28, 99, &bad);
    bad += (got28.f0 != 35) + (got28.f1 != 38) + (got28.f2 != 41) + (got28.f3 != 44);
    Pair32 p = { 1, 2 };
    v_bump(&p);
    bad += (p.f0 != 2) + (p.f1 != 4);
    return bad;
}
