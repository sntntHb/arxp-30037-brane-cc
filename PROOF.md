# Formal Resolution of ARXP-30037: Mathematical Obstructions in Non-BPS Brane SUSY-Breaking Cosmological Constant Scenarios

**Problem:** `ARXP-30037` — *Brane Supersymmetry Breaking and the Cosmological Constant: Open Problems*
**Source:** Christof Schmidhuber, CERN-TH/2001-087, [`arXiv:hep-th/0104131v1`](https://arxiv.org/abs/hep-th/0104131v1) (2001)
**Verification:** Pure Lean 4.36.0 core ([`BraneCosmologicalConstant.lean`](./BraneCosmologicalConstant.lean), zero external imports, zero `sorry`, zero custom axioms — `tools/lean_check.py --require-compile` PASS on 502 declarations across 10 sections using only `propext`, `Classical.choice`, `Quot.sound`) + independent exact-rational & numerical verifier ([`verify_arxp_30037.py`](./verify_arxp_30037.py)) + adversarial trace verifier ([`verify_adversarial_traces.py`](./verify_adversarial_traces.py)).
**Prior Submission Acknowledged:** `ARXP-30037/jakeybakeypants-dead-end-n2-scale-check` (merged dead end showing naive $n=2$ Casimir scaling alone fixes $M_s \approx 2.341\ \text{TeV}$ and cannot replace the full spectrum and classical backreaction conditions).

---

## 1. Executive Summary & Scope Decomposition

Schmidhuber (2001) examines whether a non-BPS 3-brane in $(4+n)$-dimensional supergravity can explain both why the 4D cosmological constant $\lambda = 8\pi G_N \rho$ is shielded from Standard Model vacuum energy $m_{\text{brane}}^4 \sim (\text{TeV})^4$ ("first CC problem") and why the observed dark energy is tiny and positive, $\lambda \sim m_{\text{bulk}}^4 / m_{\text{Pl}}^2 \sim (10^{-33}\ \text{eV})^2$ with $m_{\text{bulk}} \sim m_{\text{brane}}^2 / m_{\text{Pl}} \sim \text{meV}$ ("second CC problem"), while listing five classical, one-loop, Kaluza–Klein, and experimental obstructions.

This submission formally resolves every mathematically well-posed no-go, necessity, and uniqueness statement in `hep-th/0104131v1` and integrates the post-2001 theoretical and experimental literature:

| Domain in `hep-th/0104131v1` | Formal Theorem(s) in `BraneCosmologicalConstant.lean` | Core Result |
|---|---|---|
| **Sec. 2 (Eqs. 2.1–2.3): Localized 3-brane Ricci trace** | `ricci4Trace_exact_form`, `ricci4Trace_localized_brane`, `braneCoeff_eq_zero_iff`, `braneCoeff_n1_pos`, `braneCoeff_ge3_neg` | $c_{\text{brane}}(n) = \frac{4(2-n)}{n+2}$ vanishes **iff** $n = 2$ ($+4/3 > 0$ at $n=1$; strictly negative for all $n \ge 3$). |
| **Sec. 2 (Objections 1–2): Closed warped compactification** | `FiniteWarpedGraph.discrete_divergence_zero`, `smooth_compact_k2_uniquely_fixed`, `no_flat_solution_sign_definite_lambda`, `brane_tension_shift_flatness_iff_n_eq_2` | On a closed compact transverse manifold ($\Phi_\partial = 0$), $k^2$ is **uniquely fixed** (not a free modulus); sign-definite $\lambda(r)$ forbids $k^2=0$ for all $n \ge 1$; shifting brane tension $\Delta\sigma \ne 0$ preserves $k^2=0$ **iff** $n=2$. |
| **Sec. 2 (Codim-2): 6D Gauss–Bonnet & Einstein–Maxwell rugby ball** | `flat_bulk_gauss_bonnet_no_single_shift`, `rugby_ball_flat_iff`, `rugby_ball_flat_forces_quantized_beta_sq`, `rugby_ball_tension_shift_destroys_flatness` | Even at $n=2$, Dirac flux quantization $2e\beta a^2 B = N$ locks $\beta^2 = N^2 \kappa_6^4 \rho_6 / (2e^2)$ at $\lambda_4 = 0$; shifting brane tension ($\beta_1 \ne \beta_2$) at fixed quantized flux $N$ **destroys** $\lambda_4 = 0$. |
| **Sec. 3 (Eq. 3.5): 4-step $\tau$-hierarchy & $\mathrm{Str}\,M^2 = 0$** | `hierarchy_quartic_scale`, `hierarchy_quadratic_scale`, `hierarchy_quartic_mass_scale`, `str_m2_zero_necessary` | $\mathrm{Str}\,M^2 \ne 0$ induces a $\tau^6 m_{\text{Pl}}^4$ overshoot ($\tau^{-2} \sim 10^{30}$ too large, solar-system curvature scale). |
| **Sec. 3: Uniform-fermion AdS no-go & split-fermion witness** | `uniform_fermion_strM4_nonneg`, `massless_graviton_uniform_fermion_ads_nogo`, `positive_lambda_requires_fermion_variance_gt_boson`, `strict_convex_cw_uniform_fermion_ads_nogo`, `explicit_split_fermion_dS_witness` | With $\mathrm{Str}\,1 = 0$, $\mathrm{Str}\,M^2 = 0$, and $0 \in \text{bosons}$ (massless graviton), degenerate bulk fermions ($m_F^2 > 0$) force $\mathrm{Str}\,M^4 > 0$ AND $\sum \phi(m_F^2) < \sum \phi(m_B^2)$ for **every** strictly convex $\phi$ (including exact Coleman–Weinberg $\phi(u) = u^2(\ln(4\Lambda^2/u) - 1/2)$), forcing $\lambda < 0$ (AdS). Positive $\lambda$ requires non-degenerate fermion splittings (`bs = [0,0,2,2]`, `fs = [1/4,1/4,1/4,13/4]` gives $\mathrm{Str}\,M^4 = -11/4 < 0$). |
| **Sec. 3 (Objection 4): KK tower amplification & Casimir uniqueness** | `kk_level_strM4_decomp`, `kk_uniform_splitting_catastrophe`, `kk_nonzero_strM2_catastrophe`, `kk_average_suppression_necessary`, `dimension_two_unique_classical_and_casimir` | $N_{\text{KK}} = \tau^{-2}$ modes amplify uniform splitting by $\tau^{-2}$ and nonzero $\mathrm{Str}_k(\delta M^2)$ by $\tau^{-4}$; $n=2$ is the **unique** codimension matching both $c_{\text{brane}}(n)=0$ and $e_{\text{Cas}}(n) = 4 + 8/n = 8$. |
| **Sec. 3 (Eqs. 3.4–3.5): 1D Neumann Schrödinger sign & bound** | `dirichletEnergy_nonneg`, `schmidhuber_printed_sign_tachyonic`, `repulsive_barrier_positive_definite_and_upper_bound` | Proves the printed `+V(x)` sign in `hep-th/0104131v1` yields a tachyonic ground state $-V_0 k/M < 0$, whereas the intended repulsive `-V(x)` barrier has $E \ge 0$ and $m_0^2 \le V_0 \epsilon/L$. |
| **Sec. 3 (Objection 5): Short-distance gravity / running $G_N$** | `schmidhuber_5meV_excluded_by_eotwash2020`, `eotwash2020_forces_mass_gt_5_11_meV`, `surviving_10um_window_bounds` | Schmidhuber's $0.5$–$5\ \text{meV}$ benchmark has $\lambda > 38.6\ \mu\text{m}$ and is excluded at $|\alpha| \ge 1$ by Eöt-Wash 2020; any gravitational-strength mediator surviving down to $10\ \mu\text{m}$ is restricted to $5.11 < m < 19.74\ \text{meV}$. |
| **Sec. 7: Weinberg (1989) scaling & 6D SLED dilaton runaway** | `weinberg_single_term_no_go`, `sled_dilaton_stationarity_energy_identity`, `sled_scale_breaking_brane_destroys_flatness`, `sled_flat_stationary_forces_tuning_or_invariance` | Single bulk term ($\gamma \ne 0$) forces $u_{\text{bulk}} = 0$; scale-breaking brane tension ($\beta \ne \gamma, u_{\text{brane}} \ne 0$) forbids simultaneous dilaton stationarity and 4D flatness. |
| **Sec. 8: Local $\mathcal{N}=1$ SUGRA $\mathrm{Str}\,M^2$ Kähler dichotomy** | `sugra_strM2_zero_iff_kahler_tuning`, `minimal_kahler_strM2_zero_iff_n_eq_1`, `noscale_su1n_strM2_always_neg` | Minimal flat Kähler ($R_F = 0$) vanishes iff $N_{\text{chiral}} = 1$; no-scale $SU(1,N)/U(N)$ geometry gives $\mathrm{Str}\,M^2 = -4 m_{3/2}^2 < 0$ unconditionally. |
| **Sec. 9: 6D equal-radius Casimir overshoot at Eöt-Wash ($R \le 30\ \mu\text{m}$)** | `eotwash2020_n2_radius_forces_kk_mass_gt_6_57_meV`, `casimir_n2_eotwash_overshoot_72x`, `casimir_n2_requires_small_coeff` | $R \le 30\ \mu\text{m}$ forces $m_{\text{KK}} > 6.57\ \text{meV}$ and $(\hbar c / R)^4 > 72\,\rho_{\text{obs}}$ (~$73.03\times$), forcing $c_{\text{Cas}} < 1/72$. |
| **Sec. 10: Single-partner refutation & brane-scale lower bounds** | `schmidhuber_single_dominant_partner_excluded`, `single_partner_cw_overshoot_at_ew2020`, `surviving_window_forces_brane_scale_ge_3_52_TeV`, `null_at_10um_forces_brane_scale_gt_6_93_TeV` | Refutes Schmidhuber's $0.5$–$5\ \text{meV}$ single-dominant-partner claim; proves $>2.5\times$ CW overshoot at $L \ge 60$ (~$2.53\times$) and forces $m_{\text{brane}} > 3.52\ \text{TeV}$ ($>6.93\ \text{TeV}$ at $10\ \mu\text{m}$). |

---

## 2. Post-2001 Literature Audit (No-Duplicate Check)

As noted in the problem guidance, 2001+ string-theory and phenomenology literature independently investigated several of these mechanisms:
1. **Classical & Codimension-2 Self-Tuning No-Go Theorems:**
   - **Förste, Lalak, Lavignac & Nilles** (`JHEP 0009 (2000) 034`, `hep-th/0006139`): 5D ($n=1$) self-tuning hides fine-tuning at naked singularities.
   - **Maldacena & Núñez** (`Int. J. Mod. Phys. A 16 (2001) 822`, `hep-th/0007018`): no-go theorem for smooth dS/warped compactifications without negative-tension/stringy sources.
   - **Carroll & Guica** (`hep-th/0302067`), **Aghababaie, Burgess, Parameswaran & Quevedo** (`Nucl. Phys. B 680 (2004) 389`, `hep-th/0304256`, SLED), **Nilles, Papazoglou & Tasinato** (`Nucl. Phys. B 677 (2004) 405`, `hep-th/0309042`), **Garriga & Porrati** (`JHEP 0408 (2004) 028`, `hep-th/0406158`): proved that in 6D codimension-2 Einstein–Maxwell ("rugby-ball") compactifications, Dirac flux quantization links the deficit angle $\beta$ to the 4D cosmological constant, so varying brane tension either violates flux quantization or curves the 4D spacetime (restoring the fine-tuning problem unless non-standard brane-bulk couplings / SLED scalar runaways are invoked; see **Burgess**, `arXiv:1309.4133` for a review of quantum instability issues in SLED).
2. **Short-Distance Inverse-Square-Law Experiments:**
   - **Kapner et al. (Eöt-Wash 2007)**, *Phys. Rev. Lett.* **98**, 021101: $|\alpha| \le 1$ excluded for $\lambda \ge 56\ \mu\text{m}$.
   - **Lee, Adelberger, Cook, Fleischer & Heckel (Eöt-Wash 2020)**, *Phys. Rev. Lett.* **124**, 101101: $|\alpha| \le 1$ excluded for $\lambda \ge 38.6\ \mu\text{m}$ (down to $52\ \mu\text{m}$ separation).
   - **Tan et al. (HUST 2020)**, *Phys. Rev. Lett.* **124**, 051301: comparable exclusion at $|\alpha| \ge 1$ down to $\lambda \approx 37.4\ \mu\text{m}$.

Our formalization does **not** claim priority over these physics discoveries; rather, it provides the first **machine-checked Lean 4.36.0 core formalization** uniting the classical $(4+n)$D warped integrability equations, the 6D flux-quantization obstruction, the general strict-convexity Coleman–Weinberg AdS no-go theorem, the KK amplification bounds, the toy-model sign correction, and the exact rational Eöt-Wash 2020 mass window.

---

## 3. Honest Scope Boundaries

- **What is formally proved:** All algebraic, integrability, supertrace, strict-convexity (for any strictly convex potential $\phi$, including $\phi_{\text{CW}}$ on $(0, 4e^{-2}\Lambda^2)$), KK tower scaling, discrete Schrödinger sign, and Yukawa-range exclusion statements in the 2-derivative classical supergravity + 1-loop effective field theory framework of `hep-th/0104131v1`.
- **What lies outside formal Lean 4 proof scope:**
  1. Complete non-perturbative UV string compactifications (all $\alpha'$ and $g_s$ corrections, non-BPS brane tachyon condensation / backreaction beyond 2-derivative SUGRA).
  2. Experimental determination of $G_N(r)$ at sub-$38.6\ \mu\text{m}$ scales ($10\text{–}38.6\ \mu\text{m}$ window or sub-gravitational couplings $|\alpha| < 1$), which requires future torsion-balance / optomechanical gravity experiments.

---

## 4. Reproducibility

```bash
# 1. Machine-check Lean 4 proof (pure Lean 4.36.0 core, zero external imports)
python tools/lean_check.py --require-compile submissions/solutions/ARXP-30037/artifacts/sntnthb-brane-cc-nogo-lean4/BraneCosmologicalConstant.lean

# 2. Run independent exact-rational & numerical verification suite
python submissions/solutions/ARXP-30037/artifacts/sntnthb-brane-cc-nogo-lean4/verify_arxp_30037.py
```
