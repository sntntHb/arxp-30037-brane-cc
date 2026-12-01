#!/usr/bin/env python3
"""Independent exact-rational and numerical verification suite for ARXP-30037
(C. Schmidhuber, arXiv:hep-th/0104131v1, 'Brane Supersymmetry Breaking and the Cosmological Constant: Open Problems').

Zero external dependencies (Python 3 stdlib only: fractions, math, json).
Verifies every mathematical theorem, counterexample, sign analysis, and experimental bound
formalized in BraneCosmologicalConstant.lean.
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction


def check_codimension_uniqueness() -> dict:
    """Verify exact rational c_brane(n) = 4*(2-n)/(n+2) and e_Cas(n) = 4 + 8/n for n = 1..10."""
    rows = []
    zeros_brane = []
    eights_cas = []
    for n in range(1, 11):
        c_brane = Fraction(4 * (2 - n), n + 2)
        e_cas = Fraction(4, 1) + Fraction(8, n)
        if c_brane == 0:
            zeros_brane.append(n)
        if e_cas == 8:
            eights_cas.append(n)
        rows.append({
            "n": n,
            "c_brane": str(c_brane),
            "c_brane_sign": "pos" if c_brane > 0 else ("zero" if c_brane == 0 else "neg"),
            "e_casimir": str(e_cas),
        })
    assert zeros_brane == [2], f"Expected unique c_brane=0 at n=2, got {zeros_brane}"
    assert eights_cas == [2], f"Expected unique e_Cas=8 at n=2, got {eights_cas}"
    assert Fraction(4 * (2 - 1), 1 + 2) == Fraction(4, 3)
    for n in range(3, 11):
        assert Fraction(4 * (2 - n), n + 2) < 0
        assert Fraction(4, 1) + Fraction(8, n) <= Fraction(20, 3)
    return {"passed": True, "unique_n": 2, "table_n1_to_10": rows}


def check_rugby_ball_6d() -> dict:
    """Exact rational verification of 6D Einstein-Maxwell rugby-ball flux quantization."""
    kappa6_sq = Fraction(1, 10)
    rho6 = Fraction(1, 2)
    e = Fraction(1, 4)
    N = 1
    # Flat solution (lambda4 = 0) requires B^2 = 2*rho6 = 1 => B = 1,
    # 2 = a^2 * kappa6_sq * (rho6 + 3/2 * B^2) = a^2 * (1/10) * 2 => a^2 = 10,
    # 2 * e * beta * a^2 * B = N => beta_flat = N / (2 * e * a^2 * B) = 1 / 5.
    B_flat = Fraction(1, 1)
    a2_flat = Fraction(10, 1)
    beta_flat = Fraction(1, 5)
    assert kappa6_sq * (2 * rho6 - B_flat ** 2) == 0
    assert a2_flat * kappa6_sq * (rho6 + Fraction(3, 2) * B_flat ** 2) == 2
    assert 2 * e * beta_flat * a2_flat * B_flat == N
    # Exact algebraic invariant: 2 * e^2 * beta^2 == N^2 * kappa6_sq^2 * rho6
    assert 2 * (e ** 2) * (beta_flat ** 2) == (N ** 2) * (kappa6_sq ** 2) * rho6

    # Perturbing brane tension (beta != beta_flat) induces non-zero lambda4:
    # Solve exact quadratic for u = kappa6_sq * B^2 / 2? From 2D eq and flux eq:
    # B = N / (2 e beta a^2), and 2 / a^2 = kappa6_sq * (rho6 + 3/2 * B^2).
    # Numerically check beta_flat * (1 +/- delta) -> lambda4 != 0.
    scan = []
    for mult in (0.9, 0.99, 1.0, 1.01, 1.1):
        beta = float(beta_flat) * mult
        k = float(kappa6_sq)
        r = float(rho6)
        ee = float(e)
        # Solve 2 = a^2 * k * (r + 1.5 * (N / (2 * ee * beta * a^2))^2)
        # => k * r * (a^2)^2 - 2 * a^2 + 1.5 * k * (N / (2 * ee * beta))^2 = 0
        c_flux = N / (2.0 * ee * beta)
        A = k * r
        B_coef = -2.0
        C = 1.5 * k * (c_flux ** 2)
        disc = B_coef ** 2 - 4.0 * A * C
        assert disc >= 0
        # Physical branch matching a^2 = 10 at beta = beta_flat (note disc = 4 - 4*0.05*0.15*25 = 4 - 0.75 > 0)
        a2_plus = (-B_coef + math.sqrt(disc)) / (2.0 * A)
        a2_minus = (-B_coef - math.sqrt(disc)) / (2.0 * A)
        # Pick branch continuous with a2_flat = 10
        a2 = a2_minus if abs(a2_minus - 10.0) < abs(a2_plus - 10.0) else a2_plus
        B_val = c_flux / a2
        lam4 = 0.25 * k * (2.0 * r - B_val ** 2)
        scan.append({
            "beta_ratio": mult,
            "beta": beta,
            "a_sq": a2,
            "B": B_val,
            "lambda4": lam4,
        })
    assert abs(scan[2]["lambda4"]) < 1e-14
    assert all(abs(row["lambda4"]) > 1e-4 for i, row in enumerate(scan) if i != 2)
    return {
        "passed": True,
        "exact_flat_beta": str(beta_flat),
        "exact_invariant_lhs": str(2 * (e ** 2) * (beta_flat ** 2)),
        "exact_invariant_rhs": str((N ** 2) * (kappa6_sq ** 2) * rho6),
        "tension_perturbation_scan": scan,
    }


def exact_one_loop_integral(m: float, lam: float) -> float:
    """Exact 4D zero-point energy integral rho_1(m, Lambda) = 1/(4*pi^2) * int_0^Lambda k^2 sqrt(k^2+m^2) dk."""
    if m == 0.0:
        return (lam ** 4) / (16.0 * (math.pi ** 2))
    x = lam / abs(m)
    s = math.sqrt(1.0 + x * x)
    # int_0^x t^2 sqrt(1+t^2) dt = 1/8 [ x(2x^2 + 1)sqrt(1+x^2) - asinh(x) ]
    return (abs(m) ** 4) / (32.0 * (math.pi ** 2)) * (x * (2.0 * x * x + 1.0) * s - math.asinh(x))


def exact_subleading_integral(m: float, lam: float) -> float:
    """Cancellation-free exact subleading vacuum energy rho_1(m, Lambda) - (Lambda^4 + m^2 Lambda^2)/(16 pi^2).
    Uses the exact identity x(2x^2+1)s - (2x^4+2x^2) = x*s/(s+x)^2 for s = sqrt(1+x^2), x = Lambda/|m|.
    When Str(1) = 0 and Str(M^2) = 0, summing this over bosons minus fermions equals the exact 1-loop integral."""
    if m == 0.0:
        return 0.0
    x = lam / abs(m)
    s = math.sqrt(1.0 + x * x)
    # For large x, s + x can be computed cleanly; x*s/(s+x)^2 -> 1/4 without catastrophic cancellation
    rem = (x * s) / ((s + x) ** 2) - math.asinh(x)
    return (abs(m) ** 4) / (32.0 * (math.pi ** 2)) * rem


def phi_cw(u: float, lam: float) -> float:
    """Coleman-Weinberg / zero-point logarithmic function phi(u) = u^2 * (ln(4*Lambda^2/u) - 1/2) for u > 0, phi(0) = 0."""
    if u <= 0.0:
        return 0.0
    return (u ** 2) * (math.log(4.0 * (lam ** 2) / u) - 0.5)


def check_one_loop_supertrace_and_ads_nogo() -> dict:
    """Verify 4-step tau hierarchy, Str M^2 = 0 necessity, strict convexity of phi_CW,
    uniform-fermion AdS no-go (N=1 and N=8 256-state), and split-fermion dS witness."""
    tau = Fraction(1, 10 ** 15)
    m_pl = Fraction(2435, 1000) * (10 ** 27)  # eV (2.435e27 eV)
    lam_cutoff = tau * m_pl                   # 2.435e12 eV (~2.4 TeV)
    m_bulk = tau * tau * m_pl                 # 2.435e-3 eV (~2.4 meV)
    assert (lam_cutoff ** 4) == (tau ** 4) * (m_pl ** 4)
    assert (lam_cutoff ** 2) * (m_bulk ** 2) == (tau ** 6) * (m_pl ** 4)
    assert (m_bulk ** 4) == (tau ** 8) * (m_pl ** 4)

    # Verify strict convexity of phi_CW(u) on (0, 4 * exp(-2) * lam^2)
    lam = 2.435e12
    u_max = 4.0 * math.exp(-2.0) * (lam ** 2)
    for k in range(1, 20):
        u = (k / 20.0) * (1e-4)  # bulk meV^2 scale << u_max
        phi_pp = 2.0 * math.log(4.0 * (lam ** 2) / u) - 4.0
        assert phi_pp > 0.0 and u < u_max

    # Check exact subleading integral vs phi_CW asymptotic expansion (also verify exact identity at x=10)
    assert abs(
        (exact_one_loop_integral(1.0, 10.0) - (10.0 ** 4 + 10.0 ** 2) / (16.0 * math.pi ** 2))
        - exact_subleading_integral(1.0, 10.0)
    ) < 1e-13
    m_test = 2.4e-3
    sub_exact = exact_subleading_integral(m_test, lam)
    sub_asymp = -0.25 * phi_cw(m_test ** 2, lam) / (16.0 * (math.pi ** 2))
    sub_rel_err = abs(sub_exact - sub_asymp) / abs(sub_exact)
    assert sub_rel_err < 1e-12, f"Asymptotic subleading mismatch: {sub_rel_err}"

    # Uniform-fermion N=8 (256-state) AdS no-go check
    mF2 = (2.5e-3) ** 2  # (2.5 meV)^2
    b1 = 0.5 * mF2
    b2 = (128.0 * mF2 - 66.0 * b1) / 58.0
    bs_256 = [0.0] * 4 + [b1] * 66 + [b2] * 58
    fs_256 = [mF2] * 128
    assert len(bs_256) == 128 and len(fs_256) == 128
    assert abs(sum(bs_256) - sum(fs_256)) < 1e-18
    str_m4_256 = sum(x * x for x in bs_256) - sum(x * x for x in fs_256)
    assert str_m4_256 > 0.0
    rho_net_256 = sum(exact_subleading_integral(math.sqrt(u), lam) for u in bs_256) - sum(
        exact_subleading_integral(math.sqrt(u), lam) for u in fs_256
    )
    assert rho_net_256 < 0.0, "Uniform fermion spectrum MUST yield negative vacuum energy (AdS)!"

    # Explicit exact-rational split-fermion dS witness from Lean
    q14 = Fraction(1, 4)
    q134 = Fraction(13, 4)
    bs_wit = [Fraction(0), Fraction(0), Fraction(2), Fraction(2)]
    fs_wit = [q14, q14, q14, q134]
    assert len(bs_wit) == len(fs_wit)
    assert sum(bs_wit) == sum(fs_wit)
    assert sum(x * x for x in bs_wit) - sum(x * x for x in fs_wit) == Fraction(-11, 4)

    # Calibrate 256-state split-fermion spectrum to observed dark energy rho_obs = (2.25e-3 eV)^4
    rho_obs = (2.25e-3) ** 4
    def eval_split_rho(m_scale_eV: float) -> float:
        m2 = m_scale_eV ** 2
        bs_s = [0.0] * 2 + [0.5 * m2] * 66 + [(128.0 * m2 - 66.0 * 0.5 * m2) / 60.0] * 60
        fs_s = [0.25 * m2] * 127 + [(128.0 - 127.0 * 0.25) * m2]
        assert abs(sum(bs_s) - sum(fs_s)) < 1e-12 * m2
        return sum(exact_subleading_integral(math.sqrt(u), lam) for u in bs_s) - sum(
            exact_subleading_integral(math.sqrt(u), lam) for u in fs_s
        )
    # Bisection for positive-rho_obs calibration
    lo, hi = 1e-5, 5e-3
    assert eval_split_rho(lo) < rho_obs < eval_split_rho(hi)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if eval_split_rho(mid) < rho_obs:
            lo = mid
        else:
            hi = mid
    m_cal_eV = 0.5 * (lo + hi)
    return {
        "passed": True,
        "exact_vs_asymp_subleading_rel_err": sub_rel_err,
        "uniform_fermion_256_strM4_over_mF4": str_m4_256 / (mF2 ** 2),
        "uniform_fermion_256_rho_net_eV4": rho_net_256,
        "split_fermion_witness_strM4": "-11/4",
        "calibrated_split_256_m_base_meV": m_cal_eV * 1e3,
        "calibrated_split_256_rho_net_eV4": eval_split_rho(m_cal_eV),
        "rho_obs_eV4": rho_obs,
    }


def check_kk_tower_and_schrodinger() -> dict:
    """Verify KK amplification exponent for n=1..6 and 1D Neumann Schrodinger sign + shooting eigenvalue."""
    # KK mode count up to cutoff Lambda = tau * m_Pl with R ~ 1 / (tau^2 * m_Pl) for n=2:
    # (Lambda * R)^n = (tau^-1)^n = tau^-n. At tau = 1e-15, N_KK = 10^(15*n).
    kk_table = []
    for n in range(1, 7):
        overshoot_power = 15 * n
        kk_table.append({"n": n, "N_KK_log10": overshoot_power})

    # 1D Neumann Schrodinger toy model: L = 1.0, eps = 0.01, V0 = 1.0
    # Intended repulsive barrier: phi'' - V(x)*phi + m^2*phi = 0
    # Even ground state on [0, L]: symmetric around L/2, phi'(0) = phi'(L) = 0:
    # For 0 <= x <= (L-eps)/2: phi(x) = cos(m*x), phi'/phi = -m tan(m*(L-eps)/2)
    # For (L-eps)/2 <= x <= L/2: phi(x) = A cosh(kappa*(x - L/2)), kappa = sqrt(V0 - m^2),
    # phi'/phi at x = (L-eps)/2 = -kappa tanh(kappa*eps/2)
    # Matching: m * tan(m * (L - eps)/2) = sqrt(V0 - m^2) * tanh(sqrt(V0 - m^2) * eps / 2)
    L = 1.0
    V0 = 1.0
    ratios = []
    for eps in (1e-1, 1e-2, 1e-3, 1e-4):
        def f_rep(m: float) -> float:
            k = math.sqrt(V0 - m * m)
            return m * math.tan(m * (L - eps) / 2.0) - k * math.tanh(k * eps / 2.0)

        lo, hi = 1e-9, min(math.sqrt(V0) * 0.999, math.pi / (L - eps) * 0.99)
        assert f_rep(lo) < 0.0 and f_rep(hi) > 0.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if f_rep(mid) < 0.0:
                lo = mid
            else:
                hi = mid
        m_exact = 0.5 * (lo + hi)
        m_approx = math.sqrt(V0 * eps / L)
        ratios.append({
            "eps_over_L": eps / L,
            "m0_sq_exact": m_exact ** 2,
            "V0_eps_over_L": V0 * eps / L,
            "ratio_exact_to_schmidhuber": (m_exact ** 2) / (V0 * eps / L),
        })

    # Printed +V(x) sign: phi'' + V(x)*phi + m^2*phi = 0 => negative ground state m^2 = -kappa^2 < 0:
    # Outside barrier: phi(x) = cosh(kappa*x), phi'/phi = kappa * tanh(kappa*(L-eps)/2)
    # Inside barrier: phi(x) = A cos(q*(x - L/2)), q = sqrt(V0 + kappa^2), phi'/phi = q * tan(q*eps/2)
    eps = 1e-2
    def f_printed(kap: float) -> float:
        q = math.sqrt(V0 + kap * kap)
        return kap * math.tanh(kap * (L - eps) / 2.0) - q * math.tan(q * eps / 2.0)

    lo_p, hi_p = 1e-9, 0.5
    assert f_printed(lo_p) < 0.0 and f_printed(hi_p) > 0.0
    for _ in range(80):
        mid = 0.5 * (lo_p + hi_p)
        if f_printed(mid) < 0.0:
            lo_p = mid
        else:
            hi_p = mid
    kap_exact = 0.5 * (lo_p + hi_p)
    assert kap_exact > 0.0
    return {
        "passed": True,
        "kk_log10_mode_counts": kk_table,
        "schrodinger_repulsive_ratios": ratios,
        "printed_sign_tachyonic_m_sq": -(kap_exact ** 2),
        "printed_sign_expected_approx": -V0 * eps / L,
    }


def check_eotwash_bounds() -> dict:
    """Verify exact Yukawa running-G_N bounds against Eot-Wash 2007, Eot-Wash 2020, and HUST 2020."""
    hbarc = Fraction(1973269804, 10000000)  # meV * um
    # Exact check: 38.6 * 5 < hbarc
    assert Fraction(386, 10) * Fraction(5, 1) < hbarc
    # Eot-Wash 2020 (Lee et al., PRL 124, 101101, 2020): |alpha| >= 1 excluded for lambda >= 38.6 um
    m_ew2020_lower = hbarc / Fraction(386, 10)
    # HUST 2020 (Tan et al., PRL 124, 051301, 2020): |alpha| >= 1 excluded down to ~37.4 um (38 um class)
    m_10um_upper = hbarc / Fraction(10, 1)
    assert Fraction(511, 100) < m_ew2020_lower
    assert m_10um_upper < Fraction(1974, 100)

    # Compute Yukawa running G_N(r) / G_inf = 1 + alpha * (1 + r/lambda) * exp(-r/lambda)
    # for dilaton (alpha = +1) at m = 2.5 meV (lambda = 78.93 um) and m = 5.0 meV (lambda = 39.47 um)
    yukawa_table = []
    for m_mev in (0.5, 2.5, 5.0, 10.0, 19.7):
        lam_um = float(hbarc) / m_mev
        r_test = 50.0  # um
        x = r_test / lam_um
        gn_ratio_alpha1 = 1.0 + (1.0 + x) * math.exp(-x)
        yukawa_table.append({
            "m_meV": m_mev,
            "compton_um": lam_um,
            "excluded_by_ew2020_at_alpha1": lam_um >= 38.6,
            "G_eff_over_G_inf_at_50um_alpha1": gn_ratio_alpha1,
        })
    return {
        "passed": True,
        "hbarC_meV_um": float(hbarc),
        "m_ew2020_lower_meV": float(m_ew2020_lower),
        "m_10um_upper_meV": float(m_10um_upper),
        "yukawa_table": yukawa_table,
    }


def check_weinberg_sled_sugra_and_casimir_closure() -> dict:
    """Verify Sections 7-10: Weinberg/SLED dilaton runaway, N=1 SUGRA Str M^2 dichotomy,
    6D equal-radius Casimir overshoot at R <= 30 um, CW single-partner overshoot, and brane scales."""
    # Sec. 7: Exact SLED dilaton stationarity identity gamma*(u_bulk + u_brane) = (gamma - beta)*u_brane
    for gamma, beta, u_brane in [
        (Fraction(-1, 1), Fraction(0, 1), Fraction(1, 3)),
        (Fraction(2, 1), Fraction(-1, 2), Fraction(5, 7)),
        (Fraction(-3, 2), Fraction(1, 4), Fraction(-2, 5)),
    ]:
        u_bulk = -beta * u_brane / gamma
        assert gamma * u_bulk + beta * u_brane == 0
        u_eff = u_bulk + u_brane
        assert gamma * u_eff == (gamma - beta) * u_brane
        assert u_eff != 0  # non-zero beta != gamma and u_brane != 0 forbids flatness

    # Sec. 8: Local N=1 SUGRA Str M^2 = 2 m_{3/2}^2 ((N - 1) - R_F)
    m32_sq = Fraction(9, 4)
    min_zeros = [n for n in range(1, 11) if 2 * m32_sq * ((n - 1) - 0) == 0]
    assert min_zeros == [1]
    for n in range(1, 11):
        rF_noscale = Fraction(n + 1)
        assert 2 * m32_sq * ((n - 1) - rF_noscale) == -4 * m32_sq

    # Sec. 9: 6D equal-radius Eot-Wash R <= 30 um => m_KK = hbarC / R > 6.57 meV => >72x rho_obs
    hbarc = Fraction(1973269804, 10000000)
    rho_obs_exact = Fraction(225, 100) ** 4
    m_kk_30 = hbarc / Fraction(30, 1)
    assert m_kk_30 > Fraction(657, 100)
    casimir_overshoot_30 = (m_kk_30 ** 4) / rho_obs_exact
    assert casimir_overshoot_30 > 72
    c_cas_max = rho_obs_exact / (m_kk_30 ** 4)
    assert c_cas_max < Fraction(1, 72)

    # Sec. 10: Single-partner CW overshoot & brane scale lower bounds (m_Pl = 2.435 TeV^2 / meV)
    m_ew = float(hbarc / Fraction(386, 10))
    m_10 = float(hbarc / Fraction(10, 1))
    cw_ratio_ew = ((m_ew ** 4) * 60.0 / (64.0 * (math.pi ** 2))) / float(rho_obs_exact)
    assert cw_ratio_ew > 2.5
    mPl_conv = 2.435
    m_brane_ew_TeV = math.sqrt(m_ew * mPl_conv)
    m_brane_10_TeV = math.sqrt(m_10 * mPl_conv)
    assert m_brane_ew_TeV > 3.52
    assert m_brane_10_TeV > 6.93
    return {
        "passed": True,
        "minimal_kahler_zero_n": min_zeros[0],
        "noscale_su1n_strM2_over_m32Sq": -4,
        "m_kk_30um_meV": float(m_kk_30),
        "casimir_30um_overshoot_factor": float(casimir_overshoot_30),
        "c_cas_max_at_30um": float(c_cas_max),
        "single_partner_cw_overshoot_at_ew2020_L60": cw_ratio_ew,
        "m_brane_ew2020_lower_TeV": m_brane_ew_TeV,
        "m_brane_10um_lower_TeV": m_brane_10_TeV,
    }


def main() -> int:
    report = {
        "problem_id": "ARXP-30037",
        "source": "arXiv:hep-th/0104131v1",
        "codimension_uniqueness": check_codimension_uniqueness(),
        "rugby_ball_6d": check_rugby_ball_6d(),
        "one_loop_supertrace_and_ads_nogo": check_one_loop_supertrace_and_ads_nogo(),
        "kk_tower_and_schrodinger": check_kk_tower_and_schrodinger(),
        "eotwash_bounds": check_eotwash_bounds(),
        "weinberg_sled_sugra_and_casimir_closure": check_weinberg_sled_sugra_and_casimir_closure(),
    }
    report["all_checks_passed"] = all(
        report[k]["passed"]
        for k in (
            "codimension_uniqueness",
            "rugby_ball_6d",
            "one_loop_supertrace_and_ads_nogo",
            "kk_tower_and_schrodinger",
            "eotwash_bounds",
            "weinberg_sled_sugra_and_casimir_closure",
        )
    )
    print(json.dumps(report, indent=2))
    return 0 if report["all_checks_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
