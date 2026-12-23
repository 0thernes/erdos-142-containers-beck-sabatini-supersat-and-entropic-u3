# Hypergraph Containers, Biased Maker–Breaker Games, Class-2 Non-Abelian Transfer, Supersaturation Shockwaves, and Entropic $U^3$ / Knapp Paraboloid Identities in Zero-Mathlib Lean 4

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Contact / Web:** `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [GitHub `0thernes`](https://github.com/0thernes)  
**Toolchain:** `leanprover/lean4:v4.36.0` (**zero Mathlib**, `autoImplicit = false`, `warningAsError = true`)  
**Licenses:** Code [`Apache-2.0`](LICENSE) · Monograph & Docs [`CC-BY-4.0`](LICENSE-DOCS)

> **Epistemic Notice:** **Not peer reviewed.** **`0 / 2,000` grand Mega-Atlas open problems are retired** by this repository. Erdős Problem #142 (\$10,000), quasipolynomial $r_4(N)$ over $\mathbb{Z}$, Rudin's Conjecture, optimal asymptotic container/game constants, general non-abelian progression-free phase boundaries, and quantitative entropic inverse $U^3/U^4$ theorems over $\mathbb{Z}$ remain **OPEN WORLDWIDE**. See [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`LIMITATIONS.md`](LIMITATIONS.md).

---

## Executive Summary

This repository delivers a **9,714-line, 294-theorem, zero-Mathlib Lean 4.36.0 formalization** across **five mathematically self-contained pillars**, accompanied by **10 paired positive/negative controls**, **15 Palomar-ready `Challenge`/`Solution` specifications**, an **AST-audited zero-float Python verification oracle (255 exact checks + live Lean kernel tamper test)**, and a **publication-grade AMS-LaTeX monograph** (`dist/Donahue_2026_containers_beck_sabatini_supersat_and_entropic_u3.pdf`).

| Pillar | Lean Module | Lines / Thms | Core Machine-Checked Results |
|---|---|---|---|
| **Core** | [`FrontierSplit/Core.lean`](FrontierSplit/Core.lean) | 748 L · 56 thms | Zero-Mathlib exact `Nat`/`Int` summation, bijection/shift/coprime-dilation invariance, Cauchy–Schwarz, `IsPrime` & Euclid's lemma, `Nodup` counting. |
| **1 — Containers** | [`FrontierSplit/HypergraphContainers.lean`](FrontierSplit/HypergraphContainers.lean) | 1,645 L · 28 thms | Kleitman–Winston (1982) graph containers + pure-fingerprint decoder; Balogh–Morris–Samotij (2015) 3-uniform Scythe (`|F_2|(d_2+1)+|C| ≤ n`, `|F_3|Δ_min ≤ n(d_2+Δ_2)`, pure-fingerprint `bms3Decode`); Yang (`arXiv:2611.39808`) two-stage deferred-constraint counting + pure-kernel $\mathbb{Z}/7\mathbb{Z}$ 3-AP & $C_7$ separation (`22 < 43 < 128`). |
| **2 — Biased Games** | [`FrontierSplit/BiasedMakerBreaker.lean`](FrontierSplit/BiasedMakerBreaker.lean) | 1,395 L · 50 thms | Zero-axiom `(1:q)` exclusivity; cleared-integer Beck Breaker (`|H| < (q+1)^{k-1}`), Erdős–Selfridge (1973), & Beck Maker pair-degree criteria; exact $k$-AP closed forms & uniform $\Delta_2 \le k(k-1)/2$; all-$(n,k)$ biased thresholds ($n^{2/(k-1)}$ vs $n^{1/(k-1)}$) + exact pure-kernel $b^*(AP_3(5)) = 2$ transition. |
| **3 — Non-Abelian** | [`FrontierSplit/SabatiniNonAbelianTransfer.lean`](FrontierSplit/SabatiniNonAbelianTransfer.lean) | 1,234 L · 59 thms | Universal subgroup-coset transfer (`|H|·|A| ≤ N·R_H`); class-2 commutator calculus & Sabatini (`arXiv:2611.14464`) order/transfer bound (`N ≤ |A|·|D|^r`); unconditional all-moduli $\mathrm{Heis}_3(\mathbb{Z}/p\mathbb{Z})$ (`|S| ≤ p R`, $\forall p \ge 2$) & $D_{2m}$ (`|S| ≤ 2 R`, $\forall m \ge 1$) transfers; pure-kernel $S_3$ `eq`-vs-`prog` left-coset separation (`eq3AP(gH) = 0`, `|gH| = 3 > 2 = r_3^{eq}(H)`, `prog3AP(gH) = 6`). |
| **4 — Supersat & Off-Diag** | [`FrontierSplit/SupersaturationAndOffDiag.lean`](FrontierSplit/SupersaturationAndOffDiag.lean) | 1,458 L · 22 thms | Linear threshold-edge supersaturation; pure-kernel non-monotonic 3-AP shockwave $N=3..10$ (`r_3 = 2,3,4,4,4,4,5,5`, `f_3(N, r_3+1) = 1,2,4,2,1,1,2,1`); all-$k$ Varnavides–Ruzsa quadratic supersaturation + popular common-difference bound; asymmetric 4-AP $U^3$ decoupling $T_4^8 \le N^{12} U^3(f_3)^8$ ($\gcd(6,N)=1$); $\mathbb{Z}/5\mathbb{Z}$ off-diagonal overtake (`90 > 81`), all-even-$N$ $1/8$, and all-$N \ge 4$ constant-density $\ge 1/196$ cyclic off-diagonal 4-AP avoidance. |
| **5 — Entropic $U^3$ & Knapp Cap** | [`FrontierSplit/EntropicGowersAndKnappCap.lean`](FrontierSplit/EntropicGowersAndKnappCap.lean) | 2,497 L · 54 thms | Zero-real, zero-log exponentiated AM–GM, Gibbs/KL, MI, CMI, and 3D Loomis–Whitney (`|S|^2 ≤ M_{xy}M_{yz}M_{xz}`); universal entropic $U^3$/$U^4$ KL positivity vs $\mathbb{Z}/11\mathbb{Z}$ linear 4-AP spectral-positivity failure (`T_4(\chi_{11}) = -40`, `T_4(s_{Q_{11}}) = -39`); unconditional all-odd-prime Gauss-sum-free identities for Hiep Han's (`arXiv:2612.35167`) discrete Knapp paraboloid $\Lambda_p \subset \mathbb{F}_p^5$: $|\Lambda_p|=p^4$, $E_2(\Lambda_p)=p^{11}+p^8-p^7$, $N_4(p)=p^3+p^2-p$, $\#\mathrm{3AP}(\Lambda_p)=p^4(p^3+p^2-p)$ (+ direct $p=3,5$ certifications). |
| **Controls & Audit** | [`NonVacuityAndControls.lean`](FrontierSplit/NonVacuityAndControls.lean), [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`VerifyAxioms.lean`](VerifyAxioms.lean) | 737 L · 25 thms | 10 paired positive/negative controls, 15 Palomar specs & discharges (`comparator.json`), and 69 audited `#print axioms` targets. |

---

## Independent Verification & Replication

```bash
lake build FrontierSplit Challenge Solution VerifyAxioms
lake env leanchecker --fresh FrontierSplit
lake env leanchecker --fresh Solution
python3 scripts/check_readme_axioms.py
python3 scripts/verify_frontier_split.py
sha256sum -c CHECKSUMS.sha256
```

See [`REPLICATION.md`](REPLICATION.md) for full clean-machine reproduction and RFC 3161 TSA verification instructions.

---

## Verbatim `#print axioms` Audit (`VerifyAxioms.lean`)

Verified strictly within `[propext, Classical.choice, Quot.sound]` across all **69 audited declarations** (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms; drift-checked in CI by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py) against [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt)):

```text
'FrontierSplit.HypergraphContainers.kw_graph_container_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.HypergraphContainers.subsets_nodup_card_le_pow2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.HypergraphContainers.container_family_counting_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.HypergraphContainers.bms3_hypergraph_container_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.HypergraphContainers.yang_deferred_constraint_container_counting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.HypergraphContainers.yang_deferred_z7_ap3_c7_strict_gain' depends on axioms: [propext]
'FrontierSplit.biased_game_exclusive' depends on axioms: [propext]
'FrontierSplit.beck_biased_breaker_potential_win' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.beck_uniform_biased_breaker_win' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.erdos_selfridge_1973_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.beck_uniform_biased_maker_win' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.kap_pairDeg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.kap_biased_breaker_win_all_nk' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.kap_biased_maker_win_all_nk' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.kap_biased_3ap_exact_transition_n5' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.nonabelian_subgroup_coset_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.class2_commutator_order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.sabatini_class2_abelian_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.heisGroup_isClass2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.heisGroup_nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.sabatini_heisenberg_all_moduli_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.sabatini_dihedral_all_m_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.nonabelian_eq_vs_prog_left_coset_S3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.kap_linear_supersat_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.supersat_edge_shockwave_N3_to_10' depends on axioms: [propext]
'FrontierSplit.varnavides_all_k_quadratic_supersaturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.popular_difference_all_k_lower' depends on axioms: [propext, Quot.sound]
'FrontierSplit.asymmetric_4ap_u3_decoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.offdiag_4ap_overtake_z5' depends on axioms: [propext]
'FrontierSplit.offdiag_4ap_const_eighth_all_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.offdiag_4ap_const_196th_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.nat_am_gm' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.nat_weighted_am_gm' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.exact_gibbs_kl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.exact_mutual_info_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.exact_cmi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.exact_loomis_whitney_3d' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.entropic_u3_4ap_kl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.entropic_u4_5ap_kl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.linear_spectral_positivity_fails_4ap_z11' does not depend on any axioms
'FrontierSplit.knapp_paraboloid_card_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.knapp_paraboloid_energy_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.knapp_paraboloid_ap3_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.knapp_isotropic4_concrete_p3_p5' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.control_p1_pos_bms3_nonvacuous_z5_ap3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.control_p1_neg_indep_and_irref_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.control_p2_pos_beck_breaker_and_maker_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.control_p2_neg_erdos_selfridge_sharp_at_2_pow_k_minus_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.control_p3_pos_heis2_and_s3_transfer_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.control_p3_neg_S3_not_class2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierSplit.control_p4_pos_u3_decoupling_and_supersat_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.control_p4_neg_coprimality_needed_z6' does not depend on any axioms
'FrontierSplit.control_p5_pos_knapp_both_mod4_regimes_and_lw_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierSplit.control_p5_neg_knapp_p2_failure_and_gibbs_sum_necessity' does not depend on any axioms
'Solution.solve_kleitman_winston_graph_container_and_counting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_balogh_morris_samotij_3uniform_scythe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_yang_deferred_constraint_counting_and_z7_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_beck_biased_breaker_and_erdos_selfridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_beck_biased_maker_pair_degree_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_kap_biased_thresholds_all_nk_and_n5_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_sabatini_class2_abelian_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_sabatini_heisenberg_and_dihedral_all_moduli' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_nonabelian_eq_vs_prog_left_coset_s3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_supersaturation_shockwave_and_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_varnavides_all_k_quadratic_and_popular_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_asymmetric_4ap_u3_decoupling_and_offdiag_avoidance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_exact_zero_log_gibbs_cmi_and_loomis_whitney_3d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_entropic_u3_u4_positivity_vs_linear_spectral_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_knapp_paraboloid_exact_energy_and_ap3_all_odd_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
