# ARXP-30037 — Formal Lean 4.36.0 No-Go Theorems, Codimension Uniqueness & Adversarial Trace Verifier for Non-BPS Brane SUSY Breaking and the Cosmological Constant

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxp-30037-brane-cc/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxp-30037-brane-cc/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24694950.svg)](https://doi.org/10.5281/zenodo.24694950)

- **Zenodo Archive (`v1.0.0`):** `10.5281/zenodo.24694950` ([https://zenodo.org/records/24694950](https://zenodo.org/records/24694950))
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.24694949` ([https://doi.org/10.5281/zenodo.24694949](https://doi.org/10.5281/zenodo.24694949))
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#2773`](https://github.com/Okidoki9903/unsolved-science/pull/2773)
- **Prior Dead End Acknowledged:** [`ARXP-30037/jakeybakeypants-dead-end-n2-scale-check`](https://github.com/Okidoki9903/unsolved-science/pull/421)

Machine-checked **Lean 4.36.0** formalization ([`BraneCosmologicalConstant.lean`](BraneCosmologicalConstant.lean)), exact-rational & numerical verifier ([`verify_arxp_30037.py`](verify_arxp_30037.py)), and deterministic adversarial trace verifier ([`verify_adversarial_traces.py`](verify_adversarial_traces.py)) addressing Christof Schmidhuber's open problem (**ARXP-30037**):

> Christof Schmidhuber, *"Brane Supersymmetry Breaking and the Cosmological Constant: Open Problems"*, CERN-TH/2001-087 / [arXiv:hep-th/0104131v1](https://arxiv.org/abs/hep-th/0104131v1) (2001)

---

## Summary of Formalized Results

All theorems are proved in pure Lean 4 core (`leanprover/lean4:v4.36.0`, zero external imports, zero `sorry`, audited across **453 declarations** using only standard axioms `propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete Algebraic & Convexity Core (`lagrange_sum_sq_identity`, `strict_jensen_finite`):**
   - Exact finite inner-product identity, Lagrange sum-of-squares identity, weak and strict finite Jensen's inequality over non-uniform rational tuples.
2. **Topological Codimension $n=2$ Uniqueness & Warped Integrability (`braneCoeff_eq_zero_iff`, `FiniteWarpedGraph.discrete_divergence_zero`, `rugby_ball_flat_forces_quantized_beta_sq`):**
   - Localized 3-brane Ricci trace coefficient $c_{\text{brane}}(n) = \frac{4(2-n)}{n+2}$ vanishes **iff** $n = 2$ ($+4/3 > 0$ at $n=1$; strictly negative for $n \ge 3$).
   - Closed-graph warped divergence-zero identity uniquely fixes $k^2$, forbids $k^2 = 0$ for sign-definite $\lambda(r)$, and permits tension-shift invariance **iff** $n = 2$.
   - In 6D Einstein–Maxwell "rugby-ball" compactifications, Dirac flux quantization $2e\beta a^2 B = N$ forces $\beta^2 = N^2 \kappa_6^4 \rho_6 / (2e^2)$ ($\beta = 1/5$ in our rational benchmark) at $\lambda_4 = 0$, and brane tension shifts ($\beta_1 \ne \beta_2$) destroy flatness.
3. **4-Step $\tau$-Hierarchy, $\mathrm{Str}\,M^2 = 0$, & Coleman–Weinberg AdS No-Go (`str_m2_zero_necessary`, `strict_convex_cw_uniform_fermion_ads_nogo`, `explicit_split_fermion_dS_witness`):**
   - Proves $\mathrm{Str}\,M^2 = 0$ is necessary to cancel $\mathcal{O}(\tau^6 m_{\text{Pl}}^4)$ overshoot.
   - Proves that $\mathrm{Str}\,1 = 0$, $\mathrm{Str}\,M^2 = 0$, $0 \in \text{bosons}$, and uniform bulk fermions ($m_F^2 > 0$) force $\mathrm{Str}\,M^4 > 0$ and $\rho_{\text{net}} < 0$ (AdS) for **every** strictly convex one-loop kernel $\phi$ (including Coleman–Weinberg), whereas non-degenerate fermion splittings (`bs = [0,0,2,2]`, `fs = [1/4,1/4,1/4,13/4]`, $\mathrm{Str}\,M^4 = -11/4$) restore $\rho_{\text{net}} > 0$ (dS).
4. **KK Tower Amplification & Casimir Uniqueness (`kk_uniform_splitting_catastrophe`, `dimension_two_unique_classical_and_casimir`):**
   - Formalizes $\tau^{-2}$ and $\tau^{-4}$ Kaluza–Klein overshoot factors and proves $n=2$ is the **unique** codimension matching both $c_{\text{brane}}(n)=0$ and Casimir exponent $e_{\text{Cas}}(n) = 4 + 8/n = 8$.
5. **1D Neumann Schrödinger Toy Model Sign & Repulsive Bounds (`schmidhuber_printed_sign_tachyonic`, `repulsive_barrier_positive_definite_and_upper_bound`):**
   - Proves the printed `+V(x)` sign in `hep-th/0104131v1` generates a tachyonic ground state $m_0^2 < 0$, whereas the intended repulsive `-V(x)` barrier guarantees $E \ge 0$ and $m_0^2 \le V_0 \varepsilon / L$.
6. **Eöt-Wash 2020 Short-Distance Gravity Window (`schmidhuber_5meV_excluded_by_eotwash2020`, `surviving_10um_window_bounds`):**
   - Formalizes `arXiv:2002.11761` ($\lambda \le 38.6\ \mu\text{m}$ at $|\alpha| \ge 1$): excludes $m \le 5\ \text{meV}$ ($\lambda \approx 39.47\ \mu\text{m}$) and restricts gravitational-strength mediators surviving to $10\ \mu\text{m}$ to $5.112 < m < 19.733\ \text{meV}$.

> **Honest Open-Boundary Note:** All mathematical no-go, uniqueness, supertrace, KK-scaling, sign, and rational Yukawa-exclusion claims within the 2-derivative classical SUGRA + 1-loop EFT framework are formally settled in Lean 4. Non-perturbative UV string-loop completion and experimental inverse-square-law probing in the surviving $10\text{–}38.6\ \mu\text{m}$ window remain open outside EFT formalization.

---

## Reproduce Locally

```bash
# 1. Compile Lean 4.36.0 proof (zero external imports)
lean BraneCosmologicalConstant.lean

# 2. Run exact-rational & numerical verification suite
python3 verify_arxp_30037.py

# 3. Run deterministic adversarial trace verifier
python3 verify_adversarial_traces.py
```

## Files

- [`BraneCosmologicalConstant.lean`](BraneCosmologicalConstant.lean) — Self-contained Lean 4.36.0 formalization (453 declarations, zero imports, standard axioms only)
- [`verify_arxp_30037.py`](verify_arxp_30037.py) — Exact-rational & numerical verification suite
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Deterministic adversarial trace verifier (codimension scans, finite warped graphs, rugby-ball perturbations, uniform-fermion AdS sweeps, split-fermion dS witnesses, KK/Schrödinger tachyonic sign checks, dead-end PR #421 & Eöt-Wash bounds)
- [`trace_report.json`](trace_report.json) — Deterministic output of `verify_adversarial_traces.py`
- [`PROOF.md`](PROOF.md) — Unsolved Science proof summary & literature audit
- [`paper/ARXP30037_BraneCC.md`](paper/ARXP30037_BraneCC.md) — Technical report & Lean theorem index
- [`paper/brane_cc_nogo.tex`](paper/brane_cc_nogo.tex) — Standalone LaTeX manuscript
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI (`Verify Lean 4 Proof & Adversarial Traces`)
- [`CITATION.cff`](CITATION.cff) / [`.zenodo.json`](.zenodo.json) — Citation & Zenodo archival metadata
