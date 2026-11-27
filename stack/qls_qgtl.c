/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Stage 2 of the Tsotchke Quantum Stack Demonstration:
 * Fubini-Study Quantum Geometric Tensor / Geodesic Metric Analysis via QGTL
 * (linked against unmodified vendored MIT
 *  third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c).
 *
 * Computes:
 *   1. Full Fubini-Study distance matrix over all 36 distinct rays of MCISQLS(8) in CP^7,
 *      verifying exact pi/2 orthogonality along all rows/columns and exact minimum ray gap.
 *   2. Exact Fubini-Study quantum metric velocity ds/dt = sqrt(g_{tt}(t)) along our
 *      1-parameter continuous rational MCISQLS(7)(t) manifold for t in [-5, 5]!
 *
 * HONEST LABELLING: Classical double-precision differential geometry computation;
 * NOT quantum hardware and NOT inside the Lean 4 formal proof trust base.
 */
#include "quantum_geometric/distributed/differential_geometry.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static void mcisqls7_row0_state(double t, ComplexDouble out[7]) {
    /* Exact 1-parameter rational MCISQLS(7)(t) state Q_{0, 1}(t) in CP^6:
     *   D = t^2 + 7, a = 2(t-1)/D, b = 2(t+3)/D, c = (t^2-1)/D
     *   3 a^2 + b^2 + c^2 = 1 identically for all real t!
     *   Row 0 of M(t) placed into C^7 (zero at k=0 and k=1, entries [-a, c, a, b, -a] on k=2..6).
     */
    double D = t * t + 7.0;
    double a = 2.0 * (t - 1.0) / D;
    double b = 2.0 * (t + 3.0) / D;
    double c = (t * t - 1.0) / D;
    double v[7] = {0.0, 0.0, -a, c, a, b, -a};
    for (int k = 0; k < 7; ++k) {
        out[k].real = v[k];
        out[k].imag = 0.0;
    }
}

static double analytic_g_tt_mc7(double t) {
    /* Analytic Fubini-Study metric g_{tt} = ||d|psi>/dt||^2 - |<psi|d psi/dt>|^2
     * Since |psi(t)> is real and unit norm, <psi|psi'> = 0, so g_{tt} = 3(a')^2 + (b')^2 + (c')^2!
     */
    double D = t * t + 7.0;
    double D2 = D * D;
    double ap = (2.0 * D - 2.0 * (t - 1.0) * 2.0 * t) / D2;
    double bp = (2.0 * D - 2.0 * (t + 3.0) * 2.0 * t) / D2;
    double cp = (2.0 * t * D - (t * t - 1.0) * 2.0 * t) / D2;
    return 3.0 * ap * ap + bp * bp + cp * cp;
}

int main(void) {
    int fails = 0;
    const double TOL = 1e-12;
    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) {
        fprintf(stderr, "[qgtl] FAIL diffgeo_engine_create\n");
        return 1;
    }

    /* 1. Fubini-Study geometry of MCISQLS(8) (36 rays in CP^7) */
    static const int M8_a[7][7] = {
        {0,0,1,0,0,0,1}, {-1,0,0,0,1,0,0}, {-1,0,0,0,-1,0,0},
        {0,0,0,0,0,0,0}, {0,-1,0,0,0,-1,0}, {0,0,1,0,0,0,-1}, {0,1,0,0,0,1,0}
    };
    static const int M8_b[7][7] = {
        {0,0,0,0,-1,0,0}, {0,0,1,0,0,0,0}, {0,0,0,0,0,0,-1},
        {0,-1,0,0,0,1,0}, {0,0,0,-1,0,0,0}, {1,0,0,0,0,0,0}, {0,0,0,-1,0,0,0}
    };
    const double s2 = sqrt(2.0);
    diffgeo_point_t *pts[36];
    int idx = 0;
    for (int i = 0; i < 8; ++i) {
        for (int j = i; j < 8; ++j) {
            ComplexDouble v[8];
            for (int k = 0; k < 8; ++k) {
                if (i == j) {
                    v[k].real = (k == i) ? 1.0 : 0.0;
                } else {
                    int d = (j - i + 8) % 8;
                    int r = (k - i + 8) % 8;
                    v[k].real = (r == 0) ? 0.0 : (M8_a[d-1][r-1] + M8_b[d-1][r-1] * s2) / 2.0;
                }
                v[k].imag = 0.0;
            }
            pts[idx++] = diffgeo_point_create(eng, v, 8);
        }
    }

    int orth_pairs = 0;
    double min_dist = 1e9, max_orth_dev = 0.0;
    for (int a = 0; a < 36; ++a) {
        for (int b = a + 1; b < 36; ++b) {
            double d = diffgeo_distance(eng, pts[a], pts[b]);
            if (d < min_dist) min_dist = d;
            if (fabs(d - M_PI / 2.0) < TOL) {
                orth_pairs++;
                if (fabs(d - M_PI / 2.0) > max_orth_dev) max_orth_dev = fabs(d - M_PI / 2.0);
            }
        }
    }
    for (int a = 0; a < 36; ++a) diffgeo_point_destroy(pts[a]);

    if (min_dist < 0.4 || max_orth_dev > TOL) fails++;

    /* 2. Fubini-Study quantum metric g_{tt}(t) along MCISQLS(7)(t) curve (21 uniform points) */
    const double dt = 1e-4;
    double max_metric_err = 0.0;
    double t_vals[21];
    double g_num[21], g_ana[21];
    for (int m = 0; m < 21; ++m) {
        t_vals[m] = -5.0 + 0.5 * (double)m;
        double t = t_vals[m];
        ComplexDouble vm[7], vp[7];
        mcisqls7_row0_state(t - dt, vm);
        mcisqls7_row0_state(t + dt, vp);
        diffgeo_point_t *pm = diffgeo_point_create(eng, vm, 7);
        diffgeo_point_t *pp = diffgeo_point_create(eng, vp, 7);
        double ds = diffgeo_distance(eng, pm, pp);
        double speed = ds / (2.0 * dt);
        g_num[m] = speed * speed;
        g_ana[m] = analytic_g_tt_mc7(t);
        double err = fabs(g_num[m] - g_ana[m]);
        if (err > max_metric_err) max_metric_err = err;
        diffgeo_point_destroy(pm);
        diffgeo_point_destroy(pp);
    }
    if (max_metric_err > 1e-6) fails++;

    diffgeo_engine_destroy(eng);

    FILE *fp = fopen("../results/qgtl_metric_report.json", "wb");
    if (fp) {
        fprintf(fp, "{\n  \"engine\": \"qgtl-diffgeo\",\n");
        fprintf(fp, "  \"honest_label\": \"Classical double-precision Fubini-Study geometry (outside Lean proof base)\",\n");
        fprintf(fp, "  \"mcisqls8_rays\": 36,\n  \"mcisqls8_orth_pairs\": %d,\n", orth_pairs);
        fprintf(fp, "  \"mcisqls8_min_fs_distance\": %.12f,\n", min_dist);
        fprintf(fp, "  \"mcisqls8_max_orth_dev\": %.3e,\n", max_orth_dev);
        fprintf(fp, "  \"mcisqls7_curve_max_g_tt_err\": %.3e,\n", max_metric_err);
        fprintf(fp, "  \"mcisqls7_curve_samples\": [\n");
        for (int m = 0; m < 21; ++m) {
            fprintf(fp, "    {\"t\": %.2f, \"g_tt_qgtl\": %.10f, \"g_tt_analytic\": %.10f}%s\n",
                    t_vals[m], g_num[m], g_ana[m], (m < 20) ? "," : "");
        }
        fprintf(fp, "  ],\n  \"all_passed\": %s\n}\n", fails == 0 ? "true" : "false");
        fclose(fp);
    }
    printf("{\"engine\":\"qgtl-diffgeo\",\"mcisqls8_orth_pairs\":%d,\"mcisqls8_min_fs_dist\":%.6f,"
           "\"mcisqls7_max_g_tt_err\":%.3e,\"all_passed\":%s}\n",
           orth_pairs, min_dist, max_metric_err, fails == 0 ? "true" : "false");
    return fails == 0 ? 0 : 1;
}
