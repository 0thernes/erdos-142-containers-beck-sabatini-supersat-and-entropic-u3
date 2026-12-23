# Statement Fidelity & Anti-Vacuity Audit (`STATEMENT_FIDELITY.md`)

**Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)  
**Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, `autoImplicit = false`, `warningAsError = true`).

This document maps every Palomar `Challenge.lean` specification and core Lean theorem to its literal mathematical statement, audits potential formalization loopholes (division-by-zero junk values, empty-set vacuity, integer truncation, or weakened hypotheses), and documents the 10 paired controls in `FrontierSplit/NonVacuityAndControls.lean`.

## 1. Zero-Loophole Encoding Audit

1. **Zero Division / Zero Float Truncation:** All inequalities (AM–GM, Gibbs/KL, MI, CMI, 3D Loomis–Whitney, Beck biased $(1:q)$ potential criteria, BMS container bounds, Sabatini coset transfer, Varnavides–Ruzsa quadratic supersaturation, asymmetric $U^3$ decoupling, and Knapp paraboloid identities) are formulated in **cleared exact `Nat`/`Int` arithmetic**. Whenever `/` appears in a combinatorial constant (`k * (k - 1) / 2`, `m * (m - 1) / 2`, `(N - 1) / (k - 1)`, `ceilRounds n q`), parity or exact integer division bounds are proved explicitly without rounding distortion.
2. **Pure-Fingerprint Decoding Fidelity:** Both `kwDecode` and `bms3Decode` take **strictly** the fingerprints (`F` or `(F_2, F_3)`) and public hypergraph parameters — NEVER the independent set `I` — eliminating trivial "identity map" container loopholes.
3. **Game Semantics Fidelity:** `MakerWinsBiased` and `BreakerWinsBiased` are defined as dual inductive predicates over `(rem, avail, M)` with a zero-axiom mutual exclusivity proof (`biased_game_exclusive`).
4. **Non-Abelian Progression Fidelity:** `IsProgFree G k A` enforces nontriviality `∀ r, 1 ≤ r → r < k → d^r ≠ 1`, ruling out degenerate progressions of order `< k`, and `nonabelian_eq_vs_prog_left_coset_S3` explicitly separates equation-style (`x y = z^2, x ≠ y`) from geometric-progression-style (`x, x d, x d^2`) 3-APs.
5. **Exact Modular Reductions:** All `Int`/`Nat` congruences modulo `p` or `N` are verified directly against literal `List.range` / `Fin N` summations with zero axiomatic field abstractions.

## 2. Line-by-Line Statement Fidelity Table (15 Palomar Specs)

| # | `Challenge.lean` Spec | `Solution.lean` Proof | Exact Mathematical Statement | Scope Notes / Unformalized Frontier |
|---|---|---|---|---|
| 1 | `KleitmanWinstonGraphContainerAndCounting` | `solve_kleitman_winston_graph_container_and_counting` | KW (1982) graph container encode/decode + `|I| ≤ ∑ 2^{|C(F)|}` | Exact finite graph theorem; asymptotic $r_k(N)$ container counting remains open. |
| 2 | `BaloghMorrisSamotij3UniformScythe` | `solve_balogh_morris_samotij_3uniform_scythe` | BMS (2015) 3-uniform Scythe: `|F_2|(d_2+1)+|C| ≤ n`, `|F_3|Δ_min ≤ n(d_2+Δ_2)`, pure-fingerprint decode | Single-pass 3-uniform Scythe; multi-pass general $r$-uniform iteration not claimed here. |
| 3 | `YangDeferredConstraintCountingAndZ7StrictGain` | `solve_yang_deferred_constraint_container_counting` / `..._and_z7_gain` | Two-stage deferred-constraint bound `≤ ∑ defBound(C(F))` + $\mathbb{Z}/7\mathbb{Z}$ witness (`22 < 43 < 128`) | Exact finite theorem + concrete witness; asymptotic deferred-container exponents remain open. |
| 4 | `BeckBiasedBreakerAndErdosSelfridge` | `solve_beck_biased_breaker_and_erdos_selfridge` | Beck $(1:q)$ uniform Breaker win (`|H| < (q+1)^{k-1}`) & Erdős–Selfridge 1973 (`q=1`) | Exact finite positional-game theorem; sharp at `2^{k-1}` (Control 2B). |
| 5 | `BeckBiasedMakerPairDegreeCriterion` | `solve_beck_biased_maker_pair_degree_criterion` | Beck $(1:q)$ uniform Maker win via pair-degree $\Delta_2$ | Exact finite theorem; matches cleared-integer Beck 1981/1982 criterion. |
| 6 | `KapBiasedThresholdsAllNKAndN5Transition` | `solve_kap_biased_thresholds_all_nk_and_n5_transition` | All-$(n,k)$ biased Breaker/Maker thresholds on $k$-APs + exact $b^*(AP_3(5)) = 2$ | Unconditional all-$(n,k)$ exponents $n^{1/(k-1)}$ vs $n^{2/(k-1)}$; exact asymptotic threshold constant open. |
| 7 | `SabatiniClass2AbelianTransfer` | `solve_sabatini_class2_abelian_transfer` | Class-2 nilpotent order bound $N \le |A|\cdot |D|^r$ + transfer $|A|\cdot |S| \le N R_A$ | Exact finite-group transfer matching Sabatini (`arXiv:2611.14464`); general non-abelian asymptotic boundary open. |
| 8 | `SabatiniHeisenbergAndDihedralAllModuli` | `solve_sabatini_heisenberg_and_dihedral_all_moduli` | $|S| \le p R$ on $\mathrm{Heis}_3(\mathbb{Z}/p\mathbb{Z})$ ($\forall p \ge 2$) and $|S| \le 2 R$ on $D_{2m}$ ($\forall m \ge 1$) | Exact all-moduli instantiations; abelian $r_k(\mathbb{Z}/p\mathbb{Z}^2)$ remains bounded by literature. |
| 9 | `NonAbelianEqVsProgLeftCosetS3` | `solve_nonabelian_eq_vs_prog_left_coset_s3` | $S_3 = D_6$ separation: `eq3AP(gH) = 0`, `|gH| = 3 > 2 = r_3^{eq}(H)`, `prog3AP(gH) = 6` | Exact pure-kernel finite obstruction witness. |
| 10 | `SupersaturationShockwaveAndLinearBound` | `solve_supersaturation_shockwave_and_linear_bound` | Linear threshold-edge bound + exact shockwave $N=3..10$ (`1,2,4,2,1,1,2,1`) | Exact all-$(N,k)$ linear bound + exhaustive $N \le 10$ shockwave. |
| 11 | `VarnavidesAllKQuadraticAndPopularDifference` | `solve_varnavides_all_k_quadratic_and_popular_difference` | All-$k$ Varnavides–Ruzsa quadratic supersaturation + popular common-difference bound | Exact all-$(N,m,k,D)$ inequality; sharp asymptotic popular-difference density remains open. |
| 12 | `Asymmetric4ApU3DecouplingAndOffDiagAvoidance` | `solve_asymmetric_4ap_u3_decoupling_and_offdiag_avoidance` | $T_4^8 \le N^{12} U^3(f_3)^8$ ($\gcd(6,N)=1$) + all-$N \ge 4$ constant-density $\ge 1/196$ cyclic off-diagonal 4-AP avoidance | Exact all-$N$ decoupling + explicit avoidance; optimal cyclic off-diagonal 4-AP density open. |
| 13 | `ExactZeroLogGibbsCMIAndLoomisWhitney3D` | `solve_exact_zero_log_gibbs_cmi_and_loomis_whitney_3d` | Exponentiated Gibbs $\prod q_i^{p_i} \le \prod p_i^{p_i}$ + 3D Loomis–Whitney $|S|^2 \le M_{xy} M_{yz} M_{xz}$ | Exact pure-`Nat` inequalities; zero real analysis or logs required. |
| 14 | `EntropicU3U4PositivityVsLinearSpectralFailure` | `solve_entropic_u3_u4_positivity_vs_linear_spectral_failure` | Universal entropic $U^3$/$U^4$ KL positivity vs $\mathbb{Z}/11\mathbb{Z}$ $T_4(\chi_{11})=-40$, $T_4(s_{Q_{11}})=-39$ | Exact all-$N$ positivity + concrete spectral counterexample; quantitative entropic inverse $U^3$ over $\mathbb{Z}$ open. |
| 15 | `KnappParaboloidExactEnergyAndAP3AllOddPrimes` | `solve_knapp_paraboloid_exact_energy_and_ap3_all_odd_primes` | All-odd-prime $|\Lambda_p|=p^4$, $E_2(\Lambda_p)=p^{11}+p^8-p^7$, $N_4(p)=p^3+p^2-p$, $\#\mathrm{3AP}(\Lambda_p)=p^4(p^3+p^2-p)$ | Exact all-odd-prime formulas matching Hiep Han (`arXiv:2612.35167`); general higher-degree removal thresholds open. |

## 3. Paired Non-Vacuity & Negative Controls (`FrontierSplit/NonVacuityAndControls.lean`)

All 10 controls (2 per pillar) are machine-checked with zero `sorry` and audited in `VerifyAxioms.lean`:
- **Pillar 1:** `control_p1_pos_bms3_nonvacuous_z5_ap3` (satisfies all BMS 3-uniform Scythe hypotheses on 3-APs of `[0,5)`) / `control_p1_neg_indep_and_irref_necessity` (refutes non-independent set & reflexive graph).
- **Pillar 2:** `control_p2_pos_beck_breaker_and_maker_nonvacuous` (non-vacuous Breaker win at `(5,3,2)` & Maker win at `(60,3,1)`) / `control_p2_neg_erdos_selfridge_sharp_at_2_pow_k_minus_1` (proves Erdős–Selfridge sharp at `|H| = 2^{k-1}`).
- **Pillar 3:** `control_p3_pos_heis2_and_s3_transfer_nonvacuous` (non-vacuous $\mathrm{Heis}_3(\mathbb{Z}/2\mathbb{Z})$ class-2 non-abelian + $S_3$ transfer `≤ 4`) / `control_p3_neg_S3_not_class2` (`¬ IsClass2 S_3`).
- **Pillar 4:** `control_p4_pos_u3_decoupling_and_supersat_nonvacuous` (equality witness on $\mathbb{Z}/5\mathbb{Z}$ + linear supersat) / `control_p4_neg_coprimality_needed_z6` (shows $\times 2, \times 3$ collide on $\mathbb{Z}/6\mathbb{Z}$).
- **Pillar 5:** `control_p5_pos_knapp_both_mod4_regimes_and_lw_sharp` (instantiates BOTH `p ≡ 3 mod 4` at `p=3` and `p ≡ 1 mod 4` at `p=5` + 3D Loomis–Whitney equality `8^2 = 4^3`) / `control_p5_neg_knapp_p2_failure_and_gibbs_sum_necessity` (proves $p=2$ breaks $N_4(p)=p^3+p^2-p$ with $8 \neq 10$, and dropping $\sum p = \sum q$ breaks Gibbs).
