# Formal Resolution of ARXP-30037: Mathematical Obstructions in Non-BPS Brane SUSY-Breaking Cosmological Constant Scenarios

**Problem:** `ARXP-30037` — *Brane Supersymmetry Breaking and the Cosmological Constant: Open Problems*  
**Source:** Christof Schmidhuber, CERN-TH/2001-087, [`arXiv:hep-th/0104131v1`](https://arxiv.org/abs/hep-th/0104131v1) (2001)  
**Verification:** Pure Lean 4.36.0 core ([`../BraneCosmologicalConstant.lean`](../BraneCosmologicalConstant.lean), zero external imports, 453 declarations, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) + exact-rational verifier ([`../verify_arxp_30037.py`](../verify_arxp_30037.py)) + adversarial trace verifier ([`../verify_adversarial_traces.py`](../verify_adversarial_traces.py)).  
**Prior Submission Acknowledged:** `ARXP-30037/jakeybakeypants-dead-end-n2-scale-check` (merged PR #421 confirming naive $n=2$ Casimir scaling fixes $M_s \approx 2.341\ \text{TeV}$ without addressing backreaction or radiative obstructions).

---

## 1. Executive Summary & Lean 4 Theorem Index

| Domain in `hep-th/0104131v1` | Formal Theorem(s) in `BraneCosmologicalConstant.lean` | Core Machine-Checked Result |
|---|---|---|
| **Discrete Algebraic Core** | `lagrange_sum_sq_identity`, `weak_jensen_finite`, `strict_jensen_finite` | Exact Lagrange sum-of-squares and finite strict Jensen's inequality. |
| **Sec. 2 (Eqs. 2.1–2.3): Localized 3-brane Ricci trace** | `ricci4Trace_exact_form`, `ricci4Trace_localized_brane`, `braneCoeff_eq_zero_iff`, `braneCoeff_n1_pos`, `braneCoeff_ge3_neg` | $c_{\text{brane}}(n) = \frac{4(2-n)}{n+2}$ vanishes **iff** $n = 2$ ($+4/3 > 0$ at $n=1$; strictly negative for all $n \ge 3$). |
| **Sec. 2: Closed warped compactification** | `FiniteWarpedGraph.discrete_divergence_zero`, `smooth_compact_k2_uniquely_fixed`, `no_flat_solution_sign_definite_lambda`, `brane_tension_shift_flatness_iff_n_eq_2` | Closed-manifold warped divergence theorem uniquely fixes $k^2$, forbids flatness for sign-definite $\lambda(r)$, and permits brane-tension-shift invariance **iff** $n=2$. |
| **Sec. 2: 6D Gauss–Bonnet & Einstein–Maxwell rugby ball** | `flat_bulk_gauss_bonnet_no_single_shift`, `rugby_ball_flat_iff`, `rugby_ball_flat_forces_quantized_beta_sq`, `rugby_ball_tension_shift_destroys_flatness` | Dirac flux quantization $2e\beta a^2 B = N$ locks $\beta^2 = N^2 \kappa_6^4 \rho_6 / (2e^2)$ ($\beta = 1/5$) at $\lambda_4 = 0$; tension shifts destroy flatness. |
| **Sec. 3: 4-step $\tau$-hierarchy & $\mathrm{Str}\,M^2 = 0$** | `hierarchy_quartic_scale`, `hierarchy_quadratic_scale`, `hierarchy_quartic_mass_scale`, `str_m2_zero_necessary` | $\mathrm{Str}\,M^2 \ne 0$ induces a $\tau^6 m_{\text{Pl}}^4$ overshoot. |
| **Sec. 3: Uniform-fermion AdS no-go & split-fermion witness** | `uniform_fermion_strM4_nonneg`, `massless_graviton_uniform_fermion_ads_nogo`, `positive_lambda_requires_fermion_variance_gt_boson`, `strict_convex_cw_uniform_fermion_ads_nogo`, `explicit_split_fermion_dS_witness` | Massless graviton + degenerate bulk fermions force $\mathrm{Str}\,M^4 > 0$ and $\rho_{\text{net}} < 0$ (AdS) for **every** strictly convex one-loop kernel $\phi$; split-fermion witness `bs = [0,0,2,2]`, `fs = [1/4,1/4,1/4,13/4]` attains $\mathrm{Str}\,M^4 = -11/4 < 0$. |
| **Sec. 3: KK tower amplification & Casimir uniqueness** | `kk_level_strM4_decomp`, `kk_uniform_splitting_catastrophe`, `kk_nonzero_strM2_catastrophe`, `kk_average_suppression_necessary`, `dimension_two_unique_classical_and_casimir` | KK amplification by $\tau^{-2}$ / $\tau^{-4}$ and joint uniqueness $c_{\text{brane}}(n)=0 \land e_{\text{Cas}}(n)=8 \iff n=2$. |
| **Sec. 3: 1D Neumann Schrödinger sign & barrier bound** | `dirichletEnergy_nonneg`, `schmidhuber_printed_sign_tachyonic`, `repulsive_barrier_positive_definite_and_upper_bound` | Printed `+V(x)` sign in `hep-th/0104131v1` yields tachyonic ground state $m_0^2 < 0$; repulsive `-V(x)` barrier obeys $0 \le m_0^2 \le V_0\varepsilon/L$. |
| **Sec. 3: Eöt-Wash 2020 short-distance gravity bounds** | `schmidhuber_5meV_excluded_by_eotwash2020`, `eotwash2020_forces_mass_gt_5_11_meV`, `surviving_10um_window_bounds` | $m \le 5\ \text{meV}$ ($\lambda > 38.6\ \mu\text{m}$) excluded at $|\alpha| \ge 1$; surviving $10\text{–}38.6\ \mu\text{m}$ window restricts $5.112 < m < 19.733\ \text{meV}$. |

---

## 2. Post-2001 Literature Context & Honest Scope Boundaries

- **Literature Audit:** Integrates 5D singularity fine-tuning (Förste–Lalak–Lavignac–Nilles 2000), warped no-go (Maldacena–Núñez 2001), 6D SLED / Einstein–Maxwell flux-quantization analyses (Aghababaie–Burgess–Parameswaran–Quevedo 2003, Vinet–Cline 2004, Niedermann–Schneider 2014), Swampland dS considerations (Obied–Ooguri–Spodyneiko–Vafa 2018), and Eöt-Wash 2020 / HUST 2020 torsion-balance inverse-square-law limits (`arXiv:2002.11761`, PRL 124, 101101; PRL 124, 051301).
- **Open Boundary:** Formal proofs completely settle the mathematical obstructions within 2-derivative classical SUGRA + 1-loop EFT. Full non-perturbative UV string-loop completion and experimental micron-scale fifth-force tests across $10\text{–}38.6\ \mu\text{m}$ remain outside formal proof scope.
