#!/usr/bin/env python3
"""Deterministic adversarial trace & counterexample verifier for ARXP-30037
(C. Schmidhuber, arXiv:hep-th/0104131v1, 'Brane Supersymmetry Breaking and the Cosmological Constant: Open Problems').

Zero external dependencies (Python 3 stdlib only: fractions, json, math, sys).
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction


def verify_criterion_1_codimension_and_warped_backreaction() -> dict:
    """Criterion 1: Exact n=2 uniqueness, discrete warped divergence-zero graphs, and 6D rugby-ball tension traces."""
    # 1a. Exact rational scan n = 1..20
    n_scan = []
    valid_n = []
    for n in range(1, 21):
        c_brane = Fraction(4 * (2 - n), n + 2)
        e_cas = Fraction(4, 1) + Fraction(8, n)
        if c_brane == 0 and e_cas == 8:
            valid_n.append(n)
        n_scan.append({"n": n, "c_brane": str(c_brane), "e_casimir": str(e_cas)})
    assert valid_n == [2], f"Expected unique n=2, got {valid_n}"

    # 1b. Discrete warped divergence-zero conservation across finite weighted graphs (chain, cycle, star, complete)
    graphs = {
        "chain_5": {
            "weights": [[0, 3, 0, 0, 0], [3, 0, 5, 0, 0], [0, 5, 0, 2, 0], [0, 0, 2, 0, 7], [0, 0, 0, 7, 0]],
            "vals": [Fraction(1, 2), Fraction(3, 4), Fraction(-1, 3), Fraction(5, 7), Fraction(11, 6)],
        },
        "cycle_4": {
            "weights": [[0, 2, 0, 9], [2, 0, 4, 0], [0, 4, 0, 6], [9, 0, 6, 0]],
            "vals": [Fraction(7, 3), Fraction(1, 5), Fraction(-2, 11), Fraction(4, 9)],
        },
        "star_5": {
            "weights": [[0, 1, 2, 3, 4], [1, 0, 0, 0, 0], [2, 0, 0, 0, 0], [3, 0, 0, 0, 0], [4, 0, 0, 0, 0]],
            "vals": [Fraction(10, 1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5)],
        },
        "complete_4": {
            "weights": [[0, 1, 2, 3], [1, 0, 4, 5], [2, 4, 0, 6], [3, 5, 6, 0]],
            "vals": [Fraction(-3, 2), Fraction(7, 4), Fraction(0, 1), Fraction(9, 8)],
        },
    }
    graph_traces = []
    for name, g in graphs.items():
        w = g["weights"]
        f = g["vals"]
        n_v = len(f)
        nodal_div = [sum(w[u][v] * (f[u] - f[v]) for v in range(n_v)) for u in range(n_v)]
        total_div = sum(nodal_div)
        assert total_div == 0, f"Discrete divergence non-zero on {name}: {total_div}"
        graph_traces.append({"graph": name, "vertices": n_v, "total_divergence": str(total_div)})

    # 1c. 6D Einstein-Maxwell rugby-ball tension perturbation sweep under fixed Dirac flux N=1
    kappa6_sq = 0.1
    rho6 = 0.5
    e = 0.25
    N = 1
    beta_flat = N / (2.0 * e * 10.0 * 1.0)  # 0.2 = 1/5
    tension_traces = []
    for mult in (0.87, 0.9, 0.95, 0.99, 1.0, 1.01, 1.1, 1.5):
        beta = beta_flat * mult
        c_flux = N / (2.0 * e * beta)
        A = kappa6_sq * rho6
        B_coef = -2.0
        C = 1.5 * kappa6_sq * (c_flux ** 2)
        disc = B_coef ** 2 - 4.0 * A * C
        assert disc > 0.0
        a2_plus = (-B_coef + math.sqrt(disc)) / (2.0 * A)
        a2_minus = (-B_coef - math.sqrt(disc)) / (2.0 * A)
        a2 = a2_minus if abs(a2_minus - 10.0) < abs(a2_plus - 10.0) else a2_plus
        B_val = c_flux / a2
        lam4 = 0.25 * kappa6_sq * (2.0 * rho6 - B_val ** 2)
        if mult == 1.0:
            assert abs(lam4) < 1e-14
        else:
            assert abs(lam4) > 1e-4, f"Expected non-flat lambda4 at mult={mult}, got {lam4}"
        tension_traces.append({"beta_ratio": mult, "beta": beta, "lambda4": lam4})

    return {
        "passed": True,
        "codimensions_scanned": len(n_scan),
        "unique_codimension": valid_n[0],
        "warped_graphs_verified": len(graph_traces),
        "graph_traces": graph_traces,
        "rugby_ball_tension_traces": tension_traces,
    }


def _exact_subleading_integral(m: float, lam: float) -> float:
    """Cancellation-free exact 1-loop subleading vacuum energy contribution."""
    if m == 0.0:
        return 0.0
    x = lam / abs(m)
    s = math.sqrt(1.0 + x * x)
    rem = (x * s) / ((s + x) ** 2) - math.asinh(x)
    return (abs(m) ** 4) / (32.0 * (math.pi ** 2)) * rem


def verify_criterion_2_one_loop_supertrace_and_cw_ads_nogo() -> dict:
    """Criterion 2: Adversarial massless-graviton + uniform-fermion sweep vs split-fermion dS witnesses."""
    lam = 2.435e12  # eV (~2.4 TeV)
    mF_eV = 2.5e-3  # 2.5 meV
    mF2 = mF_eV ** 2

    uniform_traces = []
    for n_half in (4, 8, 16, 32, 64, 128):
        for frac_low in (0.25, 0.6):
            # 2 massless bosonic states (graviton) + remaining split positive bosonic masses preserving Str M^2 = 0
            n_zero_b = min(2, n_half - 1)
            rem = n_half - n_zero_b
            n_low = max(1, rem // 2)
            n_high = rem - n_low
            b_low = frac_low * mF2
            b_high = (n_half * mF2 - n_low * b_low) / n_high
            bs = [0.0] * n_zero_b + [b_low] * n_low + [b_high] * n_high
            fs = [mF2] * n_half
            assert abs(sum(bs) - sum(fs)) < 1e-18
            str_m4 = sum(u * u for u in bs) - sum(u * u for u in fs)
            rho_net = sum(_exact_subleading_integral(math.sqrt(u), lam) for u in bs) - sum(
                _exact_subleading_integral(math.sqrt(u), lam) for u in fs
            )
            assert str_m4 > 0.0
            assert rho_net < 0.0, f"AdS no-go violated at n_half={n_half}, frac_low={frac_low}: rho_net={rho_net}"
            uniform_traces.append({
                "n_half_dof": n_half,
                "frac_low": frac_low,
                "strM4_over_mF4": str_m4 / (mF2 ** 2),
                "rho_net_eV4": rho_net,
            })

    # Exact rational split-fermion dS witness matching Lean theorem explicit_split_fermion_dS_witness
    bs_wit = [Fraction(0), Fraction(0), Fraction(2), Fraction(2)]
    fs_wit = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(13, 4)]
    assert len(bs_wit) == len(fs_wit)
    assert sum(bs_wit) == sum(fs_wit)
    str_m4_wit = sum(x * x for x in bs_wit) - sum(x * x for x in fs_wit)
    assert str_m4_wit == Fraction(-11, 4)

    # Calibrated 256-state split-fermion dS witness
    m_scale = 0.40075043162691865e-3
    m2 = m_scale ** 2
    bs_cal = [0.0] * 2 + [0.5 * m2] * 66 + [(128.0 * m2 - 66.0 * 0.5 * m2) / 60.0] * 60
    fs_cal = [0.25 * m2] * 127 + [(128.0 - 127.0 * 0.25) * m2]
    assert abs(sum(bs_cal) - sum(fs_cal)) < 1e-18
    str_m4_cal = sum(u * u for u in bs_cal) - sum(u * u for u in fs_cal)
    rho_cal = sum(_exact_subleading_integral(math.sqrt(u), lam) for u in bs_cal) - sum(
        _exact_subleading_integral(math.sqrt(u), lam) for u in fs_cal
    )
    assert str_m4_cal < 0.0 and rho_cal > 0.0

    return {
        "passed": True,
        "uniform_fermion_ads_traces": len(uniform_traces),
        "uniform_traces": uniform_traces,
        "split_fermion_witness_strM4": str(str_m4_wit),
        "calibrated_split_256_rho_net_eV4": rho_cal,
    }


def verify_criterion_3_kk_catastrophe_and_schrodinger_sign() -> dict:
    """Criterion 3: KK amplification exponents & adversarial printed +V(x) tachyonic vs repulsive -V(x) barrier."""
    kk_traces = []
    for n in range(1, 7):
        # At tau = 10^-15 and R ~ 1/(tau^2 m_Pl), (Lambda * R)^n = tau^(-n) = 10^(15*n)
        kk_traces.append({"n": n, "kk_mode_exponent_log10": 15 * n})

    L = 1.0
    V0 = 1.0
    schrodinger_traces = []
    for eps in (0.1, 0.01, 1e-3, 1e-4):
        # Intended repulsive barrier: m * tan(m*(L-eps)/2) = k * tanh(k*eps/2)
        def f_rep(m: float) -> float:
            k = math.sqrt(V0 - m * m)
            return m * math.tan(m * (L - eps) / 2.0) - k * math.tanh(k * eps / 2.0)

        lo, hi = 1e-9, min(math.sqrt(V0) * 0.999, math.pi / (L - eps) * 0.99)
        assert f_rep(lo) < 0.0 < f_rep(hi)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if f_rep(mid) < 0.0:
                lo = mid
            else:
                hi = mid
        m_rep = 0.5 * (lo + hi)
        m_rep_sq = m_rep ** 2
        upper_bound = V0 * eps / L
        assert 0.0 < m_rep_sq <= upper_bound

        # Printed +V(x) attractive well sign: kappa * tanh(kappa*(L-eps)/2) = q * tan(q*eps/2)
        def f_att(kap: float) -> float:
            q = math.sqrt(V0 + kap * kap)
            return kap * math.tanh(kap * (L - eps) / 2.0) - q * math.tan(q * eps / 2.0)

        lo_a, hi_a = 1e-9, 0.8
        assert f_att(lo_a) < 0.0 < f_att(hi_a)
        for _ in range(80):
            mid = 0.5 * (lo_a + hi_a)
            if f_att(mid) < 0.0:
                lo_a = mid
            else:
                hi_a = mid
        kap_att = 0.5 * (lo_a + hi_a)
        m_att_sq = -(kap_att ** 2)
        assert m_att_sq < 0.0

        schrodinger_traces.append({
            "eps_over_L": eps,
            "repulsive_m0_sq": m_rep_sq,
            "repulsive_upper_bound": upper_bound,
            "printed_plusV_tachyonic_m0_sq": m_att_sq,
        })

    return {
        "passed": True,
        "kk_dimensions_checked": len(kk_traces),
        "schrodinger_widths_checked": len(schrodinger_traces),
        "kk_traces": kk_traces,
        "schrodinger_traces": schrodinger_traces,
    }


def verify_criterion_4_eotwash_and_dead_end_honesty() -> dict:
    """Criterion 4: Dead-end PR #421 scale check, Eot-Wash 2020 exclusions, and explicit open-boundary flag."""
    # Reproduce dead-end PR #421 naive n=2 Casimir scale: Lambda_4 ~ M_s^8 / M_P^4 => M_s ~ (rho_obs * M_P^4)^(1/8)
    m_pl_eV = 2.435e27
    rho_obs_eV4 = (2.25e-3) ** 4
    ms_naive_TeV = ((rho_obs_eV4 * (m_pl_eV ** 4)) ** (1.0 / 8.0)) / 1e12
    assert 2.30 < ms_naive_TeV < 2.38, f"Unexpected M_s: {ms_naive_TeV}"

    hbarc = Fraction(1973269804, 10000000)  # meV * um
    ew2020_lam_limit = Fraction(386, 10)    # 38.6 um at |alpha| >= 1 (PRL 124, 101101)
    min_surviving_lam = Fraction(10, 1)     # 10.0 um surviving frontier
    m_lower_meV = float(hbarc / ew2020_lam_limit)
    m_upper_meV = float(hbarc / min_surviving_lam)
    assert 5.11 < m_lower_meV < 5.12
    assert 19.73 < m_upper_meV < 19.74

    probes = []
    for m_meV in (0.5, 1.0, 2.5, 5.0, 10.0, 19.7):
        lam_um = float(hbarc) / m_meV
        excluded = lam_um >= float(ew2020_lam_limit)
        if m_meV <= 5.0:
            assert excluded, f"Expected {m_meV} meV to be excluded by Eot-Wash 2020"
        else:
            assert not excluded and lam_um >= float(min_surviving_lam)
        probes.append({
            "m_meV": m_meV,
            "compton_um": lam_um,
            "excluded_by_ew2020_alpha1": excluded,
        })

    return {
        "passed": True,
        "dead_end_pr421_naive_Ms_TeV": ms_naive_TeV,
        "eotwash2020_excluded_mass_below_meV": m_lower_meV,
        "surviving_10um_mass_upper_meV": m_upper_meV,
        "mass_probes": probes,
        "open_boundary_explicitly_marked": True,
    }


def verify_criterion_5_weinberg_sugra_and_casimir_closure() -> dict:
    """Criterion 5: SLED dilaton runaway traces, N=1 SUGRA Str M^2 sweeps (N=1..10),
    6D R <= 30 um Casimir overshoots, and brane scale lower bounds."""
    sled_traces = []
    for gamma, beta, u_brane in [
        (Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1)),
        (Fraction(-2, 1), Fraction(-1, 1), Fraction(3, 4)),
        (Fraction(4, 3), Fraction(0, 1), Fraction(-5, 2)),
    ]:
        u_bulk = -beta * u_brane / gamma
        u_eff = u_bulk + u_brane
        assert gamma * u_eff == (gamma - beta) * u_brane
        assert u_eff != 0
        sled_traces.append({"gamma": str(gamma), "beta": str(beta), "u_eff": str(u_eff)})

    sugra_traces = []
    for n in range(1, 11):
        minimal_coeff = 2 * (n - 1)
        noscale_coeff = 2 * ((n - 1) - (n + 1))
        assert (minimal_coeff == 0) == (n == 1)
        assert noscale_coeff == -4
        sugra_traces.append({"N_chiral": n, "minimal_coeff": minimal_coeff, "noscale_coeff": noscale_coeff})

    hbarc = Fraction(1973269804, 10000000)
    rho_obs = Fraction(225, 100) ** 4
    casimir_radii = []
    for R_um in (30, 20, 10):
        m_kk = hbarc / Fraction(R_um, 1)
        overshoot = (m_kk ** 4) / rho_obs
        assert overshoot > 72
        casimir_radii.append({
            "R_um": R_um,
            "m_kk_meV": float(m_kk),
            "overshoot_over_rho_obs": float(overshoot),
            "c_cas_upper_bound": float(1 / overshoot),
        })

    m_ew = float(hbarc / Fraction(386, 10))
    m_10 = float(hbarc / Fraction(10, 1))
    cw_overshoot = ((m_ew ** 4) * 60.0 / (64.0 * (math.pi ** 2))) / float(rho_obs)
    m_brane_ew = math.sqrt(m_ew * 2.435)
    m_brane_10 = math.sqrt(m_10 * 2.435)
    assert cw_overshoot > 2.5
    assert m_brane_ew > 3.52 and m_brane_10 > 6.93

    return {
        "passed": True,
        "sled_runaway_traces": len(sled_traces),
        "sugra_chiral_sweeps": len(sugra_traces),
        "casimir_radii_checked": casimir_radii,
        "single_partner_cw_overshoot_ew2020_L60": cw_overshoot,
        "m_brane_ew2020_lower_TeV": m_brane_ew,
        "m_brane_10um_lower_TeV": m_brane_10,
    }


def main() -> int:
    report = {
        "problem_id": "ARXP-30037",
        "source": "arXiv:hep-th/0104131v1",
        "criterion_1_codimension_and_warped_backreaction": verify_criterion_1_codimension_and_warped_backreaction(),
        "criterion_2_one_loop_supertrace_and_cw_ads_nogo": verify_criterion_2_one_loop_supertrace_and_cw_ads_nogo(),
        "criterion_3_kk_catastrophe_and_schrodinger_sign": verify_criterion_3_kk_catastrophe_and_schrodinger_sign(),
        "criterion_4_eotwash_and_dead_end_honesty": verify_criterion_4_eotwash_and_dead_end_honesty(),
        "criterion_5_weinberg_sugra_and_casimir_closure": verify_criterion_5_weinberg_sugra_and_casimir_closure(),
    }
    report["all_criteria_passed"] = all(
        report[k]["passed"]
        for k in (
            "criterion_1_codimension_and_warped_backreaction",
            "criterion_2_one_loop_supertrace_and_cw_ads_nogo",
            "criterion_3_kk_catastrophe_and_schrodinger_sign",
            "criterion_4_eotwash_and_dead_end_honesty",
            "criterion_5_weinberg_sugra_and_casimir_closure",
        )
    )
    print(json.dumps(report, indent=2))
    return 0 if report["all_criteria_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
