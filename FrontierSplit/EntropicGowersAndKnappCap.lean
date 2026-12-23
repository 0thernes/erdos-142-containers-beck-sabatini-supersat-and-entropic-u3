/-
  FrontierSplit/EntropicGowersAndKnappCap.lean
  Pillar 5 (B21 Partial + Hiep Han arXiv:2612.35167, Dec 21 2026):
  Part A — Exact Zero-Real / Zero-Log Integer Exponentiated Shannon/KL Information Engine:
    - Pure-Nat Unweighted & Weighted AM-GM (`nat_am_gm`, `nat_weighted_am_gm`),
    - Exact Gibbs / KL Nonnegativity (`exact_gibbs_kl_nonneg`: ∏ q_i^{p_i} ≤ ∏ p_i^{p_i}),
    - Exact Mutual Information (`exact_mutual_info_nonneg`: I(X;Y) ≥ 0),
    - Exact Conditional Mutual Information / Strong Submodularity (`exact_cmi_nonneg`: I(X;Y|Z) ≥ 0),
    - Exact 3D Loomis-Whitney / Shearer Inequality (`exact_loomis_whitney_3d`: |S|^2 ≤ |π_xy||π_yz||π_xz|),
    - Entropic U^3 4-AP & U^4 5-AP Cubic-Fiber KL Positivity (`entropic_u3_4ap_kl_nonneg`,
      `entropic_u4_5ap_kl_nonneg`), contrasted against Linear Spectral-Positivity Failure on Z/11Z
      (`linear_spectral_positivity_fails_4ap_z11`: T4(χ_11) = -40 < 0, T4(s_{Q_11}) = -39 < 0)!
  Part B — Hiep Han (arXiv:2612.35167) Discrete Knapp Paraboloid Λ_p ⊂ F_p^5 (ALL Odd Primes p):
    - Exact Cardinality |Λ_p| = p^4 (`knapp_paraboloid_card_all_primes`),
    - Exact Ramanujan-Flat 4th-Moment Additive Energy E_2(Λ_p) = p^11 + p^8 - p^7
      (`knapp_paraboloid_energy_all_primes`),
    - Exact All-Odd-Prime 3-AP Count #3AP(Λ_p) = p^4 (p^3 + p^2 - p) via elementary
      Gauss-sum-free N_4(p) = p^3 + p^2 - p (`knapp_paraboloid_ap3_all_primes`),
    - Pure-Kernel Concrete Certifications at p = 3 (N_4(3) = 33) and p = 5 (N_4(5) = 145).

  Zero Mathlib, zero floats, zero `sorry`, zero `native_decide`, zero custom axioms.
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/
import FrontierSplit.Core
import FrontierSplit.SupersaturationAndOffDiag

namespace FrontierSplit

/-! ## Section 1: Pure-`Nat` Unweighted & Weighted AM-GM (Zero Floats, Zero Reals, Zero Logs) -/

/-- Monotonicity of `Nat` exponentiation: `a^k ≤ b^k` when `a ≤ b`. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Cancellation of `k`-th power inequality on `Nat`: `a^k ≤ b^k` with `1 ≤ k` implies `a ≤ b`. -/
theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hpow_lt : ∀ m, 1 ≤ m → b ^ m < a ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hlt
        | succ m' =>
          have h1 := ih (by omega)
          have ha_pos : 0 < a := by omega
          rw [Nat.pow_succ b (m' + 1), Nat.pow_succ a (m' + 1)]
          have h2 : b ^ (m' + 1) * b ≤ b ^ (m' + 1) * a := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          have h3 : b ^ (m' + 1) * a < a ^ (m' + 1) * a := Nat.mul_lt_mul_of_pos_right h1 ha_pos
          exact Nat.lt_of_le_of_lt h2 h3
    have := hpow_lt k hk
    omega

/-- Basic product helper: `prodNat l (fun x => c * f x) = c ^ l.length * prodNat l f`. -/
theorem prodNat_mul_const {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    prodNat l (fun x => c * f x) = c ^ l.length * prodNat l f := by
  induction l with
  | nil => simp [prodNat]
  | cons a t ih =>
    simp only [prodNat_cons, List.length_cons, Nat.pow_succ, ih]
    grind

/-- Basic product helper: `prodNat l (fun _ => c) = c ^ l.length`. -/
theorem prodNat_const {α : Type} (l : List α) (c : Nat) :
    prodNat l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [prodNat_cons, List.length_cons, Nat.pow_succ, ih, Nat.mul_comm]

/-- Basic `sumNat` over `List.flatMap`. -/
theorem sumNat_flatMap {α β : Type} (l : List α) (g : α → List β) (w : β → Nat) :
    sumNat (l.flatMap g) w = sumNat l (fun a => sumNat (g a) w) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, sumNat_append, sumNat_cons, ih]

/-- Basic `prodNat` over `List.flatMap`. -/
theorem prodNat_flatMap {α β : Type} (l : List α) (g : α → List β) (w : β → Nat) :
    prodNat (l.flatMap g) w = prodNat l (fun a => prodNat (g a) w) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, prodNat_append, prodNat_cons, ih]

/-- Helper: `List.range (k + 1) = 0 :: (List.range k).map (· + 1)`. -/
theorem range_succ_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (fun i => i + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 2)
        = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (fun i => i + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (fun i => i + 1) ++ [k + 1]) := rfl
      _ = 0 :: ((List.range k ++ [k]).map (fun i => i + 1)) := by rw [List.map_append]; rfl
      _ = 0 :: (List.range (k + 1)).map (fun i => i + 1) := by rw [← List.range_succ]

/-- Helper: `Prop` iff transfers directly to `BEq` equality on `Nat`. -/
theorem beq_eq_beq_of_iff {a b c d : Nat} (h : a = b ↔ c = d) :
    (a == b) = (c == d) := by
  by_cases hab : a = b
  · rw [beq_iff_eq.mpr hab, beq_iff_eq.mpr (h.mp hab)]
  · have hcd : c ≠ d := fun e => hab (h.mpr e)
    rw [beq_false_of_ne hab, beq_false_of_ne hcd]

/-- Exact 1-step mean-centering inequality: if `a ≤ μ ≤ b`, then `a * b ≤ μ * (a + b - μ)`. -/
theorem nat_mean_swap_le {a b μ : Nat} (ha : a ≤ μ) (hb : μ ≤ b) :
    a * b ≤ μ * (a + b - μ) := by
  let u := μ - a
  let v := b - μ
  have h1 : a + u = μ := Nat.add_sub_of_le ha
  have h2 : μ + v = b := Nat.add_sub_of_le hb
  have h3 : a + b - μ = a + v := by omega
  rw [h3]
  have heq : a * b + u * v = μ * (a + v) := by
    have ha_eq : μ = a + u := h1.symm
    have hb_eq : b = a + u + v := by omega
    rw [ha_eq, hb_eq]
    grind
  omega

/-- Every nonempty list `L : List Nat` with `sumNat L id = L.length * μ` contains an element `≤ μ`
    and an element `≥ μ`. -/
theorem exists_le_and_ge_mean (L : List Nat) (μ : Nat) (hne : L ≠ [])
    (hsum : sumNat L id = L.length * μ) :
    (∃ a ∈ L, a ≤ μ) ∧ (∃ b ∈ L, μ ≤ b) := by
  constructor
  · by_cases h : ∃ a ∈ L, a ≤ μ
    · exact h
    · exfalso
      have hall : ∀ x ∈ L, μ + 1 ≤ x := by
        intro x hx
        by_cases hxle : x ≤ μ
        · exfalso; exact h ⟨x, hx, hxle⟩
        · omega
      have hge : L.length * (μ + 1) ≤ sumNat L id := by
        calc L.length * (μ + 1) = sumNat L (fun _ => μ + 1) := (sumNat_const L (μ + 1)).symm
          _ ≤ sumNat L id := sumNat_le_sumNat L _ _ hall
      have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
      have hlt : L.length * μ < L.length * (μ + 1) := by rw [Nat.mul_succ]; omega
      omega
  · by_cases h : ∃ b ∈ L, μ ≤ b
    · exact h
    · exfalso
      have hall : ∀ x ∈ L, x + 1 ≤ μ := by
        intro x hx
        by_cases hxge : μ ≤ x
        · exfalso; exact h ⟨x, hx, hxge⟩
        · omega
      have hle : sumNat L id + L.length ≤ L.length * μ := by
        have h1 := sumNat_le_sumNat L (fun x => x + 1) (fun _ => μ) hall
        rw [sumNat_add, sumNat_const, sumNat_const, Nat.mul_one] at h1
        exact h1
      have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
      omega

/-- Clean self-contained extraction via `L.erase x` preserving all elements `y ≠ x`! -/
theorem list_erase_stats {L : List Nat} {x : Nat} (hx : x ∈ L) :
    (L.erase x).length + 1 = L.length ∧
    x + sumNat (L.erase x) id = sumNat L id ∧
    x * prodNat (L.erase x) id = prodNat L id := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head, sumNat_cons, prodNat_cons]
    · have hxt : x ∈ t := by
        cases List.mem_cons.mp hx with
        | inl h => exact absurd h.symm hax
        | inr h => exact h
      have ⟨hlen, hsum, hprod⟩ := ih hxt
      have hneB : (a == x) = false := beq_false_of_ne hax
      simp only [List.erase_cons, hneB, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, sumNat_cons, prodNat_cons, id]
      refine ⟨by omega, by omega, ?_⟩
      rw [← hprod]; grind

/-- **Exact Pure-`Nat` Mean-Centered Product Bound:**
    If `L : List Nat` has length `m` and exact integer mean `μ` (`sumNat L id = m * μ`),
    then `prodNat L id ≤ μ ^ m`! -/
theorem nat_prod_le_mean_pow_exact :
    ∀ (m : Nat) (L : List Nat) (μ : Nat),
      L.length = m → sumNat L id = m * μ → prodNat L id ≤ μ ^ m := by
  intro m
  induction m with
  | zero =>
    intro L μ hlen _
    have h0 : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst h0; exact Nat.le_refl 1
  | succ m ih =>
    intro L μ hlen hsum
    have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨⟨a, haL, hale⟩, ⟨b, hbL, hble⟩⟩ := exists_le_and_ge_mean L μ hne (by rw [hlen]; exact hsum)
    by_cases haeq : a = μ
    · subst haeq
      have ⟨hlen1, hsum1, hprod1⟩ := list_erase_stats haL
      have hrm : (L.erase a).length = m := by omega
      have hrs : sumNat (L.erase a) id = m * a := by rw [Nat.succ_mul] at hsum; omega
      have hih := ih (L.erase a) a hrm hrs
      rw [← hprod1, Nat.pow_succ, Nat.mul_comm (a ^ m) a]
      exact Nat.mul_le_mul_left a hih
    · have hba : b ≠ a := by omega
      have ⟨hlen1, hsum1, hprod1⟩ := list_erase_stats haL
      have hb1 : b ∈ L.erase a := (List.mem_erase_of_ne hba).mpr hbL
      have ⟨hlen2, hsum2, hprod2⟩ := list_erase_stats hb1
      let rest2 := (L.erase a).erase b
      let c := a + b - μ
      let L' := c :: rest2
      have hL'len : L'.length = m := by dsimp only [L', rest2]; simp; omega
      have hL'sum : sumNat L' id = m * μ := by
        dsimp only [L', rest2, c]
        simp only [sumNat_cons, id]
        rw [Nat.succ_mul] at hsum
        omega
      have hih := ih L' μ hL'len hL'sum
      have hswap := nat_mean_swap_le hale hble
      have hprodL : prodNat L id = (a * b) * prodNat rest2 id := by
        rw [← hprod1, ← hprod2]; grind
      have hprodL' : prodNat L' id = c * prodNat rest2 id := rfl
      rw [hprodL, Nat.pow_succ, Nat.mul_comm (μ ^ m) μ]
      calc (a * b) * prodNat rest2 id
          ≤ (μ * c) * prodNat rest2 id := Nat.mul_le_mul_right _ hswap
        _ = μ * prodNat L' id := by rw [hprodL']; grind
        _ ≤ μ * μ ^ m := Nat.mul_le_mul_left μ hih

/-- **Theorem 5.1a (Pure-`Nat` Unweighted AM-GM — ZERO Floats, ZERO Reals):**
    For EVERY list `L : List Nat` of length `m`,
      `m ^ m * prodNat L id ≤ (sumNat L id) ^ m`! -/
theorem nat_am_gm (L : List Nat) :
    L.length ^ L.length * prodNat L id ≤ (sumNat L id) ^ L.length := by
  let m := L.length
  let S := sumNat L id
  let Lscaled := L.map (fun x => m * x)
  have hlen : Lscaled.length = m := by simp [Lscaled, m]
  have hsum : sumNat Lscaled id = m * S := by
    dsimp only [Lscaled, S]
    rw [sumNat_map]
    dsimp only [id]
    exact sumNat_mul_left m L id
  have hprod : prodNat Lscaled id = m ^ m * prodNat L id := by
    dsimp only [Lscaled, m]
    rw [prodNat_map]
    dsimp only [id]
    exact prodNat_mul_const L L.length id
  have hbound := nat_prod_le_mean_pow_exact m Lscaled S hlen hsum
  rw [hprod] at hbound
  exact hbound

/-- **Theorem 5.1b (Pure-`Nat` Weighted AM-GM — ZERO Floats, ZERO Reals):**
    For EVERY finite list `L`, weights `w : α → Nat`, and values `a : α → Nat`,
    letting `S := sumNat L w`:
      `S ^ S * prodNat L (fun i => a i ^ w i) ≤ (sumNat L (fun i => w i * a i)) ^ S`! -/
theorem nat_weighted_am_gm {α : Type} (L : List α) (w a : α → Nat) :
    let S := sumNat L w
    S ^ S * prodNat L (fun i => a i ^ w i) ≤ (sumNat L (fun i => w i * a i)) ^ S := by
  let expanded : List Nat := L.flatMap (fun i => List.replicate (w i) (a i))
  have hlen : expanded.length = sumNat L w := by
    dsimp only [expanded]
    induction L with
    | nil => rfl
    | cons x t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate, sumNat_cons, ih]
  have hsum : sumNat expanded id = sumNat L (fun i => w i * a i) := by
    dsimp only [expanded]
    rw [sumNat_flatMap]
    apply sumNat_congr; intro x _
    have hrep : ∀ k v, sumNat (List.replicate k v) id = k * v := by
      intro k v
      induction k with
      | zero => simp [sumNat]
      | succ k ihk => simp only [List.replicate_succ, sumNat_cons, id, ihk, Nat.succ_mul]; omega
    exact hrep (w x) (a x)
  have hprod : prodNat expanded id = prodNat L (fun i => a i ^ w i) := by
    dsimp only [expanded]
    rw [prodNat_flatMap]
    apply prodNat_congr; intro x _
    have hrep : ∀ k v, prodNat (List.replicate k v) id = v ^ k := by
      intro k v
      induction k with
      | zero => rfl
      | succ k ihk => simp only [List.replicate_succ, prodNat_cons, id, ihk, Nat.pow_succ, Nat.mul_comm]
    exact hrep (w x) (a x)
  have h := nat_am_gm expanded
  rw [hlen, hsum, hprod] at h
  exact h

/-! ## Section 2: Zero-Log Exponentiated Gibbs / KL, Mutual Information, CMI & 3D Loomis–Whitney -/

/-- **Theorem 5.2 (Exact Zero-Log Gibbs / KL Nonnegativity `D_KL(p ‖ q) ≥ 0`):**
    For EVERY finite list `L` and ANY two integer frequency tables `p, q : α → Nat`
    with `sumNat L p = sumNat L q`:
      `prodNat L (fun i => q i ^ p i) ≤ prodNat L (fun i => p i ^ p i)`!
    (Zero positivity assumptions, zero reals, zero floats, zero logarithms!) -/
theorem exact_gibbs_kl_nonneg {α : Type} (L : List α) (p q : α → Nat)
    (heq : sumNat L p = sumNat L q) :
    prodNat L (fun i => q i ^ p i) ≤ prodNat L (fun i => p i ^ p i) := by
  let Lpos := L.filter (fun i => decide (0 < p i))
  have hS : sumNat Lpos p = sumNat L p := by
    dsimp only [Lpos]
    clear heq
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, sumNat_cons]
      by_cases hp : 0 < p a
      · rw [decide_eq_true hp]; simp only [↓reduceIte, sumNat_cons, ih]
      · have hp0 : p a = 0 := by omega
        rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte, hp0, Nat.zero_add, ih]
  have hPq : prodNat L (fun i => q i ^ p i) = prodNat Lpos (fun i => q i ^ p i) := by
    dsimp only [Lpos]
    clear heq hS
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, prodNat_cons]
      by_cases hp : 0 < p a
      · rw [decide_eq_true hp]; simp only [↓reduceIte, prodNat_cons, ih]
      · have hp0 : p a = 0 := by omega
        rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte, hp0, Nat.pow_zero, Nat.one_mul, ih]
  have hPp : prodNat L (fun i => p i ^ p i) = prodNat Lpos (fun i => p i ^ p i) := by
    dsimp only [Lpos]
    clear heq hS hPq
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, prodNat_cons]
      by_cases hp : 0 < p a
      · rw [decide_eq_true hp]; simp only [↓reduceIte, prodNat_cons, ih]
      · have hp0 : p a = 0 := by omega
        rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte, hp0, Nat.pow_zero, Nat.one_mul, ih]
  have hq_le : sumNat Lpos q ≤ sumNat L q := by
    dsimp only [Lpos]
    clear heq hS hPq hPp
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      simp only [List.filter_cons, sumNat_cons]
      cases decide (0 < p a)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, sumNat_cons]; omega
  rw [hPq, hPp]
  let S := sumNat Lpos p
  by_cases hS0 : S = 0
  · have hnil : Lpos = [] := by
      cases hL : Lpos with
      | nil => rfl
      | cons a _ =>
        have hmem : a ∈ Lpos := by rw [hL]; exact List.mem_cons_self ..
        have hpa : 0 < p a := by simpa [Lpos] using (List.mem_filter.mp hmem).2
        have hge : p a ≤ S := by
          dsimp only [S]; rw [hL, sumNat_cons]; omega
        omega
    rw [hnil]; exact Nat.le_refl 1
  · let P := prodNat Lpos p
    have hPpos : 0 < P := by
      apply prodNat_pos
      intro i hi
      simpa [Lpos] using (List.mem_filter.mp hi).2
    have hdvd_gen : ∀ (M : List α) (i : α), i ∈ M → p i ∣ prodNat M p := by
      intro M
      induction M with
      | nil => intro i hi; cases hi
      | cons a t ih =>
        intro i hi
        simp only [prodNat_cons]
        cases List.mem_cons.mp hi with
        | inl h => subst h; exact Nat.dvd_mul_right _ _
        | inr h => exact Nat.dvd_trans (ih i h) (Nat.dvd_mul_left _ _)
    have hdvd : ∀ i ∈ Lpos, p i ∣ P := fun i hi => hdvd_gen Lpos i hi
    let a : α → Nat := fun i => q i * (P / p i)
    have hamgm := nat_weighted_am_gm Lpos p a
    dsimp only at hamgm
    -- Evaluate `sumNat Lpos (fun i => p i * a i) = P * sumNat Lpos q ≤ P * S`!
    have hsum_wa : sumNat Lpos (fun i => p i * a i) = P * sumNat Lpos q := by
      rw [← sumNat_mul_left]
      apply sumNat_congr
      intro i hi
      dsimp only [a]
      have hmul_div : p i * (P / p i) = P := Nat.mul_div_cancel' (hdvd i hi)
      calc p i * (q i * (P / p i)) = q i * (p i * (P / p i)) := by grind
        _ = q i * P := by rw [hmul_div]
        _ = P * q i := Nat.mul_comm _ _
    have hsum_le : sumNat Lpos (fun i => p i * a i) ≤ P * S := by
      rw [hsum_wa]
      have : sumNat Lpos q ≤ S := by dsimp only [S]; omega
      exact Nat.mul_le_mul_left P this
    have hpow_le : (sumNat Lpos (fun i => p i * a i)) ^ S ≤ (P * S) ^ S :=
      nat_pow_le_pow_left hsum_le S
    have h1 : S ^ S * prodNat Lpos (fun i => a i ^ p i) ≤ (P * S) ^ S :=
      Nat.le_trans hamgm hpow_le
    -- Multiply both sides by `prodNat Lpos (fun i => p i ^ p i)`!
    have hmul_p := Nat.mul_le_mul_right (prodNat Lpos (fun i => p i ^ p i)) h1
    have hprod_collapse : prodNat Lpos (fun i => a i ^ p i) * prodNat Lpos (fun i => p i ^ p i) =
        P ^ S * prodNat Lpos (fun i => q i ^ p i) := by
      rw [← prodNat_mul]
      have hcongr : prodNat Lpos (fun i => a i ^ p i * p i ^ p i) =
          prodNat Lpos (fun i => P ^ p i * q i ^ p i) := by
        apply prodNat_congr
        intro i hi
        dsimp only [a]
        have hmul_div : p i * (P / p i) = P := Nat.mul_div_cancel' (hdvd i hi)
        rw [← Nat.mul_pow, ← Nat.mul_pow]
        congr 1
        calc q i * (P / p i) * p i = q i * (p i * (P / p i)) := by grind
          _ = q i * P := by rw [hmul_div]
          _ = P * q i := Nat.mul_comm _ _
      rw [hcongr, prodNat_mul]
      congr 1
      -- `prodNat Lpos (fun i => P ^ p i) = P ^ (sumNat Lpos p)`
      have hpow_sum : ∀ (M : List α), prodNat M (fun i => P ^ p i) = P ^ sumNat M p := by
        intro M
        induction M with
        | nil => rfl
        | cons x t ihM => simp only [prodNat_cons, sumNat_cons, ihM, Nat.pow_add]
      exact hpow_sum Lpos
    have hLHS : S ^ S * prodNat Lpos (fun i => a i ^ p i) * prodNat Lpos (fun i => p i ^ p i) =
        (S ^ S * P ^ S) * prodNat Lpos (fun i => q i ^ p i) := by
      rw [Nat.mul_assoc, hprod_collapse]; grind
    have hRHS : (P * S) ^ S * prodNat Lpos (fun i => p i ^ p i) =
        (S ^ S * P ^ S) * prodNat Lpos (fun i => p i ^ p i) := by
      rw [Nat.mul_pow, Nat.mul_comm (P ^ S) (S ^ S)]
    rw [hLHS, hRHS] at hmul_p
    have hpos_fac : 0 < S ^ S * P ^ S :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hPpos)
    exact Nat.le_of_mul_le_mul_left hmul_p hpos_fac

/-- Helper: `prodNat L (fun i => c ^ w i) = c ^ sumNat L w`. -/
theorem prodNat_pow_base {α : Type} (L : List α) (c : Nat) (w : α → Nat) :
    prodNat L (fun i => c ^ w i) = c ^ sumNat L w := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [prodNat_cons, sumNat_cons, ih, Nat.pow_add]

/-- **Theorem 5.3 (Exact Zero-Log Mutual Information Nonnegativity `I(X; Y) ≥ 0`):**
    For ANY finite joint frequency table `p : α → β → Nat` on `LX × LY` with marginals
    `pX x = ∑_{y ∈ LY} p x y`, `pY y = ∑_{x ∈ LX} p x y`, and total `T = ∑_{x,y} p x y`:
      `(∏_{x ∈ LX} pX(x)^{pX(x)}) * (∏_{y ∈ LY} pY(y)^{pY(y)}) ≤ T^T * ∏_{x,y} p(x,y)^{p(x,y)}`! -/
theorem exact_mutual_info_nonneg {α β : Type} (LX : List α) (LY : List β) (p : α → β → Nat) :
    let pX : α → Nat := fun x => sumNat LY (fun y => p x y)
    let pY : β → Nat := fun y => sumNat LX (fun x => p x y)
    let T := sumNat LX pX
    prodNat LX (fun x => pX x ^ pX x) * prodNat LY (fun y => pY y ^ pY y) ≤
      T ^ T * prodNat LX (fun x => prodNat LY (fun y => p x y ^ p x y)) := by
  intro pX pY T
  by_cases hT0 : T = 0
  · -- All entries are `0`, so every `0^0 = 1` and `1 * 1 ≤ 1 * 1`!
    have hpX0 : ∀ x ∈ LX, pX x = 0 := (sumNat_eq_zero_iff LX pX).mp hT0
    have hpY0 : ∀ y ∈ LY, pY y = 0 := by
      have hTy : sumNat LY pY = 0 := by
        dsimp only [pY, T, pX] at hT0 ⊢
        rw [sumNat_swap]; exact hT0
      exact (sumNat_eq_zero_iff LY pY).mp hTy
    have h1 : prodNat LX (fun x => pX x ^ pX x) = 1 := by
      rw [prodNat_congr LX _ (fun _ => 1) (fun x hx => by rw [hpX0 x hx]), prodNat_one]
    have h2 : prodNat LY (fun y => pY y ^ pY y) = 1 := by
      rw [prodNat_congr LY _ (fun _ => 1) (fun y hy => by rw [hpY0 y hy]), prodNat_one]
    have h3 : prodNat LX (fun x => prodNat LY (fun y => p x y ^ p x y)) = 1 := by
      rw [prodNat_congr LX _ (fun _ => 1) (fun x hx => by
        have hpx0 : ∀ y ∈ LY, p x y = 0 := (sumNat_eq_zero_iff LY (fun y => p x y)).mp (hpX0 x hx)
        rw [prodNat_congr LY _ (fun _ => 1) (fun y hy => by rw [hpx0 y hy]), prodNat_one]),
        prodNat_one]
    rw [h1, h2, h3, hT0]; exact Nat.le_refl 1
  · let pairs := LX.flatMap (fun x => LY.map (fun y => (x, y)))
    have hsum_pairs : ∀ (w : α × β → Nat),
        sumNat pairs w = sumNat LX (fun x => sumNat LY (fun y => w (x, y))) := by
      intro w; dsimp only [pairs]; rw [sumNat_flatMap]
      exact sumNat_congr LX _ _ (fun x _ => sumNat_map _ _ _)
    have hprod_pairs : ∀ (w : α × β → Nat),
        prodNat pairs w = prodNat LX (fun x => prodNat LY (fun y => w (x, y))) := by
      intro w; dsimp only [pairs]; rw [prodNat_flatMap]
      exact prodNat_congr LX _ _ (fun x _ => prodNat_map _ _ _)
    let p' : α × β → Nat := fun z => T * p z.1 z.2
    let q' : α × β → Nat := fun z => pX z.1 * pY z.2
    have hsum_eq : sumNat pairs p' = sumNat pairs q' := by
      rw [hsum_pairs, hsum_pairs]
      have hL : sumNat LX (fun x => sumNat LY (fun y => T * p x y)) = T * T := by
        calc sumNat LX (fun x => sumNat LY (fun y => T * p x y))
            = sumNat LX (fun x => T * pX x) := sumNat_congr LX _ _ (fun x _ => sumNat_mul_left _ _ _)
          _ = T * T := sumNat_mul_left _ _ _
      have hR : sumNat LX (fun x => sumNat LY (fun y => pX x * pY y)) = T * T := by
        have hTy : sumNat LY pY = T := by dsimp only [pY, T, pX]; exact sumNat_swap _ _ _
        calc sumNat LX (fun x => sumNat LY (fun y => pX x * pY y))
            = sumNat LX (fun x => pX x * sumNat LY pY) := sumNat_congr LX _ _ (fun x _ => sumNat_mul_left _ _ _)
          _ = sumNat LX (fun x => T * pX x) := sumNat_congr LX _ _ (fun x _ => by rw [hTy, Nat.mul_comm])
          _ = T * T := sumNat_mul_left _ _ _
      rw [hL, hR]
    have hgibbs := exact_gibbs_kl_nonneg pairs p' q' hsum_eq
    -- Both sides of `hgibbs` are `T`-th powers!
    have hLHS : prodNat pairs (fun z => q' z ^ p' z) =
        (prodNat LX (fun x => pX x ^ pX x) * prodNat LY (fun y => pY y ^ pY y)) ^ T := by
      rw [hprod_pairs]
      dsimp only [p', q']
      have h1 : prodNat LX (fun x => prodNat LY (fun y => (pX x * pY y) ^ (T * p x y))) =
          (prodNat LX (fun x => prodNat LY (fun y => pX x ^ p x y)) *
           prodNat LX (fun x => prodNat LY (fun y => pY y ^ p x y))) ^ T := by
        rw [Nat.mul_pow, ← prodNat_pow, ← prodNat_pow, ← prodNat_mul]
        apply prodNat_congr; intro x _
        rw [← prodNat_pow, ← prodNat_pow, ← prodNat_mul]
        apply prodNat_congr; intro y _
        rw [Nat.mul_pow, Nat.mul_comm T (p x y), Nat.pow_mul, Nat.pow_mul]
      rw [h1]
      congr 1
      congr 1
      · apply prodNat_congr; intro x _
        exact prodNat_pow_base LY (pX x) (fun y => p x y)
      · rw [prodNat_swap]
        apply prodNat_congr; intro y _
        exact prodNat_pow_base LX (pY y) (fun x => p x y)
    have hRHS : prodNat pairs (fun z => p' z ^ p' z) =
        (T ^ T * prodNat LX (fun x => prodNat LY (fun y => p x y ^ p x y))) ^ T := by
      rw [hprod_pairs]
      dsimp only [p']
      have h1 : prodNat LX (fun x => prodNat LY (fun y => (T * p x y) ^ (T * p x y))) =
          (prodNat LX (fun x => prodNat LY (fun y => T ^ p x y)) *
           prodNat LX (fun x => prodNat LY (fun y => p x y ^ p x y))) ^ T := by
        rw [Nat.mul_pow, ← prodNat_pow, ← prodNat_pow, ← prodNat_mul]
        apply prodNat_congr; intro x _
        rw [← prodNat_pow, ← prodNat_pow, ← prodNat_mul]
        apply prodNat_congr; intro y _
        rw [Nat.mul_pow, Nat.mul_comm T (p x y), Nat.pow_mul, Nat.pow_mul]
      rw [h1]
      congr 1
      congr 1
      have hTx : prodNat LX (fun x => prodNat LY (fun y => T ^ p x y)) = T ^ T := by
        calc prodNat LX (fun x => prodNat LY (fun y => T ^ p x y))
            = prodNat LX (fun x => T ^ pX x) :=
                prodNat_congr LX _ _ (fun x _ => prodNat_pow_base LY T (fun y => p x y))
          _ = T ^ T := prodNat_pow_base LX T pX
      exact hTx
    rw [hLHS, hRHS] at hgibbs
    exact nat_le_of_pow_le_pow (by omega) hgibbs

/-- **Theorem 5.4 (Exact Zero-Log Conditional Mutual Information / Strong Submodularity `I(X; Y | Z) ≥ 0`):**
    For ANY 3-variable frequency table `p : α → β → γ → Nat` on `LX × LY × LZ`:
      `(∏_{x,z} p_{XZ}^{p_{XZ}}) * (∏_{y,z} p_{YZ}^{p_{YZ}}) ≤ (∏_z p_Z^{p_Z}) * (∏_{x,y,z} p^{p})`! -/
theorem exact_cmi_nonneg {α β γ : Type} (LX : List α) (LY : List β) (LZ : List γ)
    (p : α → β → γ → Nat) :
    let pXZ (x : α) (z : γ) := sumNat LY (fun y => p x y z)
    let pYZ (y : β) (z : γ) := sumNat LX (fun x => p x y z)
    let pZ (z : γ) := sumNat LX (fun x => pXZ x z)
    prodNat LZ (fun z => prodNat LX (fun x => pXZ x z ^ pXZ x z)) *
    prodNat LZ (fun z => prodNat LY (fun y => pYZ y z ^ pYZ y z)) ≤
      prodNat LZ (fun z => pZ z ^ pZ z) *
      prodNat LZ (fun z => prodNat LX (fun x => prodNat LY (fun y => p x y z ^ p x y z))) := by
  intro pXZ pYZ pZ
  rw [← prodNat_mul, ← prodNat_mul]
  apply prodNat_le_prodNat
  intro z _
  exact exact_mutual_info_nonneg LX LY (fun x y => p x y z)

/-- Helper: uniform support upper bound from Gibbs: if `p` is supported on `supp ⊆ L` (`|supp| = M`)
    with `sumNat L p = N`, then `N ^ N ≤ M ^ N * ∏_{x ∈ L} p(x)^{p(x)}`! -/
theorem exact_entropy_support_bound {α : Type} {M : Nat} (L : List α) (p : α → Nat)
    (hsupp_len : (L.filter (fun x => decide (0 < p x))).length ≤ M) :
    let N := sumNat L p
    N ^ N ≤ M ^ N * prodNat L (fun x => p x ^ p x) := by
  intro N
  let S := L.filter (fun x => decide (0 < p x))
  have hS_sum : sumNat S p = N := by
    dsimp only [S, N]
    clear hsupp_len
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, sumNat_cons]
      by_cases hp : 0 < p a
      · rw [decide_eq_true hp]; simp only [↓reduceIte, sumNat_cons, ih]
      · have hp0 : p a = 0 := by omega
        rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte, hp0, Nat.zero_add, ih]
  have hS_prod : prodNat L (fun x => p x ^ p x) = prodNat S (fun x => p x ^ p x) := by
    dsimp only [S]
    clear hsupp_len hS_sum
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, prodNat_cons]
      by_cases hp : 0 < p a
      · rw [decide_eq_true hp]; simp only [↓reduceIte, prodNat_cons, ih]
      · have hp0 : p a = 0 := by omega
        rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte, hp0, Nat.pow_zero, Nat.one_mul, ih]
  rw [hS_prod]
  by_cases hN0 : N = 0
  · rw [hN0]; simp only [Nat.pow_zero, Nat.one_mul]
    exact prodNat_pos S _ (fun x _ => by
      cases h : p x with | zero => simp | succ k => exact Nat.pow_pos (by omega))
  · have hSpos : 1 ≤ S.length := by
      cases hSL : S with
      | nil =>
        have : N = 0 := by rw [← hS_sum, hSL]; rfl
        exact absurd this hN0
      | cons _ _ => simp
    -- Apply `exact_gibbs_kl_nonneg` on `S` to `p'(x) = S.length * p x` and `q'(x) = N`!
    have hsum_eq : sumNat S (fun x => S.length * p x) = sumNat S (fun _ => N) := by
      rw [sumNat_mul_left, hS_sum, sumNat_const]
    have hgibbs := exact_gibbs_kl_nonneg S (fun x => S.length * p x) (fun _ => N) hsum_eq
    have hLHS : prodNat S (fun x => N ^ (S.length * p x)) = (N ^ N) ^ S.length := by
      calc prodNat S (fun x => N ^ (S.length * p x))
          = N ^ sumNat S (fun x => S.length * p x) := prodNat_pow_base S N _
        _ = N ^ (S.length * N) := by rw [sumNat_mul_left, hS_sum]
        _ = (N ^ N) ^ S.length := by rw [Nat.mul_comm, Nat.pow_mul]
    have hRHS : prodNat S (fun x => (S.length * p x) ^ (S.length * p x)) =
        (S.length ^ N * prodNat S (fun x => p x ^ p x)) ^ S.length := by
      rw [Nat.mul_pow, ← prodNat_pow]
      have h1 : (S.length ^ N) ^ S.length = prodNat S (fun x => S.length ^ (S.length * p x)) := by
        rw [prodNat_pow_base S S.length _, sumNat_mul_left, hS_sum, Nat.mul_comm, Nat.pow_mul]
      rw [h1, ← prodNat_mul]
      apply prodNat_congr; intro x _
      rw [Nat.mul_pow, Nat.mul_comm S.length (p x), Nat.pow_mul, Nat.pow_mul]
    rw [hLHS, hRHS] at hgibbs
    have hstep := nat_le_of_pow_le_pow hSpos hgibbs
    have hM : S.length ^ N ≤ M ^ N := nat_pow_le_pow_left hsupp_len N
    exact Nat.le_trans hstep (Nat.mul_le_mul_right _ hM)

/-- **Theorem 5.5 (Exact 3D Loomis–Whitney / Shearer Inequality — Derived Purely from Zero-Log Gibbs + CMI!):**
    For EVERY finite 3D indicator `S : α → β → γ → Bool` on `LX × LY × LZ`:
    Let `N = |S|` and let `M_xy, M_yz, M_xz` be the sizes of the three 2D coordinate projections of `S`.
    Then **`N ^ 2 ≤ M_xy * M_yz * M_xz`**! -/
theorem exact_loomis_whitney_3d {α β γ : Type} (LX : List α) (LY : List β) (LZ : List γ)
    (S : α → β → γ → Bool) :
    let p (x : α) (y : β) (z : γ) : Nat := if S x y z then 1 else 0
    let pXY (x : α) (y : β) := sumNat LZ (fun z => p x y z)
    let pYZ (y : β) (z : γ) := sumNat LX (fun x => p x y z)
    let pXZ (x : α) (z : γ) := sumNat LY (fun y => p x y z)
    let N := sumNat LX (fun x => sumNat LY (fun y => pXY x y))
    let Mxy := ((LX.flatMap (fun x => LY.map (fun y => (x, y)))).filter (fun u => decide (0 < pXY u.1 u.2))).length
    let Myz := ((LY.flatMap (fun y => LZ.map (fun z => (y, z)))).filter (fun u => decide (0 < pYZ u.1 u.2))).length
    let Mxz := ((LX.flatMap (fun x => LZ.map (fun z => (x, z)))).filter (fun u => decide (0 < pXZ u.1 u.2))).length
    N ^ 2 ≤ Mxy * Myz * Mxz := by
  intro p pXY pYZ pXZ N Mxy Myz Mxz
  by_cases hN0 : N = 0
  · rw [hN0]; exact Nat.zero_le _
  · let pZ (z : γ) := sumNat LX (fun x => pXZ x z)
    have hp_self : prodNat LZ (fun z => prodNat LX (fun x => prodNat LY (fun y => p x y z ^ p x y z))) = 1 := by
      have h1 : ∀ x y z, p x y z ^ p x y z = 1 := fun x y z => by
        dsimp only [p]; cases S x y z <;> rfl
      rw [prodNat_congr LZ _ (fun _ => 1) (fun z _ => by
        rw [prodNat_congr LX _ (fun _ => 1) (fun x _ => by
          rw [prodNat_congr LY _ (fun _ => 1) (fun y _ => h1 x y z), prodNat_one]), prodNat_one]),
        prodNat_one]
    -- 1. CMI `I(X; Y | Z) ≥ 0`: `(∏ pXZ^{pXZ}) * (∏ pYZ^{pYZ}) ≤ ∏ pZ^{pZ}`!
    have hcmi := exact_cmi_nonneg LX LY LZ p
    dsimp only at hcmi
    rw [hp_self, Nat.mul_one] at hcmi
    -- 2. MI `I((X, Y); Z) ≥ 0`: `(∏ pXY^{pXY}) * (∏ pZ^{pZ}) ≤ N^N`!
    let LXY := LX.flatMap (fun x => LY.map (fun y => (x, y)))
    have hsum_xy : ∀ (w : α × β → Nat),
        sumNat LXY w = sumNat LX (fun x => sumNat LY (fun y => w (x, y))) := by
      intro w; dsimp only [LXY]; rw [sumNat_flatMap]
      exact sumNat_congr LX _ _ (fun x _ => sumNat_map _ _ _)
    have hprod_xy : ∀ (w : α × β → Nat),
        prodNat LXY w = prodNat LX (fun x => prodNat LY (fun y => w (x, y))) := by
      intro w; dsimp only [LXY]; rw [prodNat_flatMap]
      exact prodNat_congr LX _ _ (fun x _ => prodNat_map _ _ _)
    have hmi := exact_mutual_info_nonneg LXY LZ (fun u z => p u.1 u.2 z)
    dsimp only at hmi
    have hmi_T : sumNat LXY (fun u => sumNat LZ (fun z => p u.1 u.2 z)) = N := hsum_xy _
    have hmi_pZ : ∀ z, sumNat LXY (fun u => p u.1 u.2 z) = pZ z := fun z => hsum_xy _
    have hmi_self : prodNat LXY (fun u => prodNat LZ (fun z => p u.1 u.2 z ^ p u.1 u.2 z)) = 1 := by
      rw [hprod_xy]
      rw [prodNat_congr LX _ (fun _ => 1) (fun x _ => by
        rw [prodNat_congr LY _ (fun _ => 1) (fun y _ => by
          rw [prodNat_congr LZ _ (fun _ => 1) (fun z _ => by dsimp only [p]; cases S x y z <;> rfl),
              prodNat_one]), prodNat_one]), prodNat_one]
    rw [hmi_T, hmi_self, Nat.mul_one] at hmi
    have hmi_Zeq : prodNat LZ (fun z => (sumNat LXY (fun u => p u.1 u.2 z)) ^ (sumNat LXY (fun u => p u.1 u.2 z))) =
        prodNat LZ (fun z => pZ z ^ pZ z) :=
      prodNat_congr LZ _ _ (fun z _ => by rw [hmi_pZ z])
    rw [hmi_Zeq] at hmi
    -- 3. Combine CMI and MI, cancelling `∏ pZ^{pZ} > 0`:
    --    `(∏ pXY^{pXY}) * (∏ pXZ^{pXZ}) * (∏ pYZ^{pYZ}) ≤ N^N`!
    let Pxy := prodNat LXY (fun u => pXY u.1 u.2 ^ pXY u.1 u.2)
    let Pxz := prodNat LZ (fun z => prodNat LX (fun x => pXZ x z ^ pXZ x z))
    let Pyz := prodNat LZ (fun z => prodNat LY (fun y => pYZ y z ^ pYZ y z))
    let Pz := prodNat LZ (fun z => pZ z ^ pZ z)
    have hPz_pos : 0 < Pz := prodNat_pos LZ _ (fun z _ => by
      cases h : pZ z with | zero => simp | succ k => exact Nat.pow_pos (by omega))
    have hshearer : Pxy * Pxz * Pyz ≤ N ^ N := by
      have hmul : (Pxy * Pz) * (Pxz * Pyz) ≤ N ^ N * Pz := Nat.mul_le_mul hmi hcmi
      have hrew : (Pxy * Pz) * (Pxz * Pyz) = Pz * (Pxy * Pxz * Pyz) := by grind
      have hrew2 : N ^ N * Pz = Pz * N ^ N := Nat.mul_comm _ _
      rw [hrew, hrew2] at hmul
      exact Nat.le_of_mul_le_mul_left hmul hPz_pos
    -- 4. Support bounds for each of the 3 2D projections via `exact_entropy_support_bound`!
    have hb_xy : N ^ N ≤ Mxy ^ N * Pxy := by
      have h := exact_entropy_support_bound LXY (fun u => pXY u.1 u.2) (Nat.le_refl Mxy)
      dsimp only at h
      rw [hsum_xy] at h
      exact h
    let LYZ := LY.flatMap (fun y => LZ.map (fun z => (y, z)))
    have hsum_yz : ∀ (w : β × γ → Nat),
        sumNat LYZ w = sumNat LY (fun y => sumNat LZ (fun z => w (y, z))) := by
      intro w; dsimp only [LYZ]; rw [sumNat_flatMap]
      exact sumNat_congr LY _ _ (fun y _ => sumNat_map _ _ _)
    have hprod_yz : ∀ (w : β × γ → Nat),
        prodNat LYZ w = prodNat LY (fun y => prodNat LZ (fun z => w (y, z))) := by
      intro w; dsimp only [LYZ]; rw [prodNat_flatMap]
      exact prodNat_congr LY _ _ (fun y _ => prodNat_map _ _ _)
    have hb_yz : N ^ N ≤ Myz ^ N * Pyz := by
      have h := exact_entropy_support_bound LYZ (fun u => pYZ u.1 u.2) (Nat.le_refl Myz)
      dsimp only at h
      have hNyz : sumNat LYZ (fun u => pYZ u.1 u.2) = N := by
        rw [hsum_yz]
        dsimp only [pYZ, N, pXY]
        rw [sumNat_swap LX LY]
        apply sumNat_congr; intro y _
        exact sumNat_swap LZ LX (fun z x => p x y z)
      have hPyz_eq : prodNat LYZ (fun u => pYZ u.1 u.2 ^ pYZ u.1 u.2) = Pyz := by
        rw [hprod_yz]; exact prodNat_swap LY LZ _
      rw [hNyz, hPyz_eq] at h
      exact h
    let LXZ := LX.flatMap (fun x => LZ.map (fun z => (x, z)))
    have hsum_xz : ∀ (w : α × γ → Nat),
        sumNat LXZ w = sumNat LX (fun x => sumNat LZ (fun z => w (x, z))) := by
      intro w; dsimp only [LXZ]; rw [sumNat_flatMap]
      exact sumNat_congr LX _ _ (fun x _ => sumNat_map _ _ _)
    have hprod_xz : ∀ (w : α × γ → Nat),
        prodNat LXZ w = prodNat LX (fun x => prodNat LZ (fun z => w (x, z))) := by
      intro w; dsimp only [LXZ]; rw [prodNat_flatMap]
      exact prodNat_congr LX _ _ (fun x _ => prodNat_map _ _ _)
    have hb_xz : N ^ N ≤ Mxz ^ N * Pxz := by
      have h := exact_entropy_support_bound LXZ (fun u => pXZ u.1 u.2) (Nat.le_refl Mxz)
      dsimp only at h
      have hNxz : sumNat LXZ (fun u => pXZ u.1 u.2) = N := by
        rw [hsum_xz]
        dsimp only [pXZ, N, pXY]
        apply sumNat_congr; intro x _
        exact sumNat_swap LZ LY (fun z y => p x y z)
      have hPxz_eq : prodNat LXZ (fun u => pXZ u.1 u.2 ^ pXZ u.1 u.2) = Pxz := by
        rw [hprod_xz]; exact prodNat_swap LX LZ _
      rw [hNxz, hPxz_eq] at h
      exact h
    -- 5. Multiply the 3 bounds and cancel `N^N > 0`, then take `N`-th root!
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul hb_xy hb_yz) hb_xz
    have hcomb : (N ^ N) * (N ^ N) * (N ^ N) ≤ (Mxy * Myz * Mxz) ^ N * N ^ N := by
      have hL : (Mxy ^ N * Pxy) * (Myz ^ N * Pyz) * (Mxz ^ N * Pxz) =
          (Mxy * Myz * Mxz) ^ N * (Pxy * Pxz * Pyz) := by
        rw [Nat.mul_pow, Nat.mul_pow]; grind
      rw [hL] at h3
      exact Nat.le_trans h3 (Nat.mul_le_mul_left _ hshearer)
    have hcancel : (N ^ 2) ^ N ≤ (Mxy * Myz * Mxz) ^ N := by
      have hL : (N ^ N) * (N ^ N) * (N ^ N) = (N ^ 2) ^ N * N ^ N := by
        rw [← Nat.pow_mul, Nat.mul_comm 2 N, Nat.pow_mul]
        simp [Nat.pow_succ, Nat.pow_zero]
      rw [hL] at hcomb
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))
    exact nat_le_of_pow_le_pow (by omega) hcancel

/-! ## Section 3: Entropic `U^3` 4-AP & `U^4` 5-AP Cubic-Fiber KL Positivity vs Linear Spectral Failure (`B21`) -/

/-- Number of base points `x ∈ Z/NZ` whose 3-cube `{x + ω·h}` lies entirely in `A`. -/
def cube3Fiber (N : Nat) (A : Nat → Bool) (h1 h2 h3 : Nat) : Nat :=
  ((List.range N).filter (fun x =>
    A x && A ((x + h1) % N) && A ((x + h2) % N) && A ((x + h1 + h2) % N) &&
    A ((x + h3) % N) && A ((x + h1 + h3) % N) && A ((x + h2 + h3) % N) &&
    A ((x + h1 + h2 + h3) % N))).length

/-- Number of base points `x ∈ Z/NZ` whose 4-cube `{x + ω·h}` lies entirely in `A`. -/
def cube4Fiber (N : Nat) (A : Nat → Bool) (h1 h2 h3 h4 : Nat) : Nat :=
  ((List.range N).filter (fun x =>
    A x && A ((x + h1) % N) && A ((x + h2) % N) && A ((x + h1 + h2) % N) &&
    A ((x + h3) % N) && A ((x + h1 + h3) % N) && A ((x + h2 + h3) % N) &&
    A ((x + h1 + h2 + h3) % N) &&
    A ((x + h4) % N) && A ((x + h1 + h4) % N) && A ((x + h2 + h4) % N) &&
    A ((x + h1 + h2 + h4) % N) &&
    A ((x + h3 + h4) % N) && A ((x + h1 + h3 + h4) % N) && A ((x + h2 + h3 + h4) % N) &&
    A ((x + h1 + h2 + h3 + h4) % N))).length

/-- **Theorem 5.6a (Entropic `U^3` 4-AP Cubic-Fiber KL Positivity — Universal All-`N`, All-`A`):**
    For EVERY `N ≥ 1` and EVERY subset `A ⊆ Z/NZ`, letting `L3 = (List.range N)^3` (`|L3| = N^3`)
    and `S3 = ∑_{h ∈ L3} cube3Fiber N A h` (the exact unnormalized `U^3` 8th-power count of `1_A`):
      `S3 ^ S3 ≤ (N ^ 3) ^ S3 * ∏_{h ∈ L3} (cube3Fiber N A h)^{cube3Fiber N A h}`!
    (Exponentiated form of `D_KL(p_{cube3} ‖ Unif(Z/NZ)^3) ≥ 0` — ALWAYS nonnegative!) -/
theorem entropic_u3_4ap_kl_nonneg (N : Nat) (A : Nat → Bool) :
    let L3 := (List.range N).flatMap (fun h1 =>
      (List.range N).flatMap (fun h2 => (List.range N).map (fun h3 => (h1, h2, h3))))
    let f : Nat × Nat × Nat → Nat := fun h => cube3Fiber N A h.1 h.2.1 h.2.2
    let S3 := sumNat L3 f
    S3 ^ S3 ≤ (N ^ 3) ^ S3 * prodNat L3 (fun h => f h ^ f h) := by
  intro L3 f S3
  have hlen : L3.length = N ^ 3 := by
    dsimp only [L3]
    have hflat_len : ∀ {α β : Type} (l : List α) (g : α → List β) (k : Nat),
        (∀ x ∈ l, (g x).length = k) → (l.flatMap g).length = l.length * k := by
      intro α β l g k hk
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [hk a (List.mem_cons_self ..), ih (fun x hx => hk x (List.mem_cons_of_mem a hx))]
        omega
    rw [hflat_len (List.range N) _ (N * N) (fun _ _ => by
      rw [hflat_len (List.range N) _ N (fun _ _ => by simp), List.length_range])]
    rw [List.length_range]
    simp [Nat.pow_succ, Nat.pow_zero]; grind
  have hle : (L3.filter (fun h => decide (0 < f h))).length ≤ N ^ 3 := by
    rw [← hlen]; exact List.length_filter_le _ _
  exact exact_entropy_support_bound L3 f hle

/-- **Theorem 5.6b (Entropic `U^4` 5-AP Cubic-Fiber KL Positivity — Universal All-`N`, All-`A`):**
    For EVERY `N ≥ 1` and EVERY subset `A ⊆ Z/NZ`, letting `L4 = (List.range N)^4` (`|L4| = N^4`)
    and `S4 = ∑_{h ∈ L4} cube4Fiber N A h` (the exact unnormalized `U^4` 16th-power count of `1_A`):
      `S4 ^ S4 ≤ (N ^ 4) ^ S4 * ∏_{h ∈ L4} (cube4Fiber N A h)^{cube4Fiber N A h}`! -/
theorem entropic_u4_5ap_kl_nonneg (N : Nat) (A : Nat → Bool) :
    let L4 := (List.range N).flatMap (fun h1 =>
      (List.range N).flatMap (fun h2 =>
        (List.range N).flatMap (fun h3 => (List.range N).map (fun h4 => (h1, h2, h3, h4)))))
    let f : Nat × Nat × Nat × Nat → Nat := fun h => cube4Fiber N A h.1 h.2.1 h.2.2.1 h.2.2.2
    let S4 := sumNat L4 f
    S4 ^ S4 ≤ (N ^ 4) ^ S4 * prodNat L4 (fun h => f h ^ f h) := by
  intro L4 f S4
  have hlen : L4.length = N ^ 4 := by
    dsimp only [L4]
    have hflat_len : ∀ {α β : Type} (l : List α) (g : α → List β) (k : Nat),
        (∀ x ∈ l, (g x).length = k) → (l.flatMap g).length = l.length * k := by
      intro α β l g k hk
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [hk a (List.mem_cons_self ..), ih (fun x hx => hk x (List.mem_cons_of_mem a hx))]
        omega
    rw [hflat_len (List.range N) _ (N * (N * N)) (fun _ _ => by
      rw [hflat_len (List.range N) _ (N * N) (fun _ _ => by
        rw [hflat_len (List.range N) _ N (fun _ _ => by simp), List.length_range]),
        List.length_range])]
    rw [List.length_range]
    simp [Nat.pow_succ, Nat.pow_zero]; grind
  have hle : (L4.filter (fun h => decide (0 < f h))).length ≤ N ^ 4 := by
    rw [← hlen]; exact List.length_filter_le _ _
  exact exact_entropy_support_bound L4 f hle

/-- Legendre character `χ_11` on `Z/11Z` (`0` at `0`, `+1` on `{1,3,4,5,9}`, `-1` on `{2,6,7,8,10}`). -/
def legendre11 (x : Nat) : Int :=
  let r := x % 11
  if r == 0 then 0
  else if r == 1 || r == 3 || r == 4 || r == 5 || r == 9 then 1
  else -1

/-- Signed `±1` quadratic-residue indicator `s_{Q_11}` on `Z/11Z` (`+1` on `{1,3,4,5,9}`, `-1` off it). -/
def signedQR11 (x : Nat) : Int :=
  let r := x % 11
  if r == 1 || r == 3 || r == 4 || r == 5 || r == 9 then 1 else -1

/-- **Theorem 5.6c (Pure-Kernel Linear Spectral-Positivity Failure on `Z/11Z`):**
    In sharp contrast to universal entropic KL positivity (Theorems 5.6a–b), the linear 4-AP
    multilinear form `T4_asym 11 f f f f` goes STRICTLY NEGATIVE even for mean-zero / `±1`
    functions on `Z/11Z`:
      - Mean-zero Legendre character `χ_11`: `sumInt (List.range 11) χ_11 = 0`, `T4(χ_11) = -40 < 0`!
      - Signed `±1` QR indicator `s_{Q_11}`: `T4(s_{Q_11}) = -39 < 0`! -/
theorem linear_spectral_positivity_fails_4ap_z11 :
    sumInt (List.range 11) legendre11 = 0 ∧
    T4_asym 11 legendre11 legendre11 legendre11 legendre11 = -40 ∧
    T4_asym 11 signedQR11 signedQR11 signedQR11 signedQR11 = -39 := by
  decide

/-! ## Section 4: Hiep Han (`arXiv:2612.35167`, Dec 2026) Discrete Knapp Paraboloid `Λ_p ⊂ F_p^5` (ALL Odd Primes `p`) -/

/-- Canonical list of all `p^4` vectors `(x1, x2, x3, x4) ∈ [0, p)^4`. -/
def vec4List (p : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range p).flatMap (fun x1 =>
    (List.range p).flatMap (fun x2 =>
      (List.range p).flatMap (fun x3 =>
        (List.range p).map (fun x4 => (x1, x2, x3, x4)))))

/-- Paraboloid height coordinate `Q4 p x = (x1^2 + x2^2 + x3^2 + x4^2) % p` on `F_p^4`. -/
def Q4 (p : Nat) (x : Nat × Nat × Nat × Nat) : Nat :=
  (x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 + x.2.2.2 * x.2.2.2) % p

/-- **Theorem 5.7 (Exact Cardinality of Discrete Knapp Paraboloid `Λ_p ⊂ F_p^5`, ALL `p`):**
    `|(vec4List p)| = p ^ 4` (so `|Λ_p| = p^4 = n^{4/5}` in ambient space `F_p^5` of size `n = p^5`)! -/
theorem knapp_paraboloid_card_all_primes (p : Nat) : (vec4List p).length = p ^ 4 := by
  unfold vec4List
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (k : Nat),
      (∀ x ∈ l, (g x).length = k) → (l.flatMap g).length = l.length * k := by
    intro α β l g k hk
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [hk a (List.mem_cons_self ..), ih (fun x hx => hk x (List.mem_cons_of_mem a hx))]
      omega
  rw [hflat (List.range p) _ (p * (p * p)) (fun _ _ => by
    rw [hflat (List.range p) _ (p * p) (fun _ _ => by
      rw [hflat (List.range p) _ p (fun _ _ => by simp), List.length_range]),
      List.length_range])]
  rw [List.length_range]
  simp [Nat.pow_succ, Nat.pow_zero]; grind

/-- Helper: flattening `sumNat` over `vec4List p` into 4 nested sums over `List.range p`. -/
theorem sumNat_vec4List (p : Nat) (f : Nat × Nat × Nat × Nat → Nat) :
    sumNat (vec4List p) f =
    sumNat (List.range p) (fun x1 =>
      sumNat (List.range p) (fun x2 =>
        sumNat (List.range p) (fun x3 =>
          sumNat (List.range p) (fun x4 => f (x1, x2, x3, x4))))) := by
  unfold vec4List
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (w : β → Nat),
      sumNat (l.flatMap g) w = sumNat l (fun a => sumNat (g a) w) := by
    intro α β l g w
    induction l with
    | nil => rfl
    | cons a t ih => rw [List.flatMap_cons, sumNat_append, sumNat_cons, ih]
  rw [hflat]
  apply sumNat_congr; intro x1 _
  rw [hflat]
  apply sumNat_congr; intro x2 _
  rw [hflat]
  apply sumNat_congr; intro x3 _
  exact sumNat_map _ _ _

/-- Helper: coprimality `Nat.gcd a p = 1` for every `1 ≤ a < p` when `IsPrime p`. -/
theorem gcd_eq_one_of_prime {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hgd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hga : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
  have hgpos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_left p (by omega)
  have hgle : Nat.gcd a p ≤ a := Nat.le_of_dvd (by omega) hga
  by_cases h1 : Nat.gcd a p = 1
  · exact h1
  · exfalso
    let g := Nat.gcd a p
    have hg2 : 2 ≤ g := by omega
    obtain ⟨q, hq⟩ := hgd
    have hq2 : 2 ≤ q := by
      by_cases hq0 : q = 0
      · rw [hq0, Nat.mul_zero] at hq; have := hp.1; omega
      · by_cases hq1 : q = 1
        · rw [hq1, Nat.mul_one] at hq; omega
        · omega
    by_cases hsq : g * g ≤ p
    · exact hp.2 g hg2 hsq (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
    · have hqsq : q * q ≤ p := by
        have hgt : p < g * g := Nat.lt_of_not_le hsq
        have hqg : q < g := by
          by_cases h : q < g
          · exact h
          · exfalso
            have hle : g ≤ q := by omega
            have hmul : g * g ≤ g * q := Nat.mul_le_mul_left g hle
            rw [← hq] at hmul; omega
        calc q * q ≤ g * q := Nat.mul_le_mul_right q (Nat.le_of_lt hqg)
          _ = p := hq.symm
      exact hp.2 q hq2 hqsq (Nat.mod_eq_zero_of_dvd ⟨g, by rw [Nat.mul_comm]; exact hq⟩)

/-- Helper: `(p : Int) ∣ ((X : Int) - (Y : Int)) ↔ X % p = Y % p` for `0 < p`. -/
theorem nat_mod_eq_iff_int_dvd {p X Y : Nat} (hp : 0 < p) :
    X % p = Y % p ↔ (p : Int) ∣ ((X : Int) - (Y : Int)) := by
  have hx : (X : Int) = (p : Int) * ((X / p : Nat) : Int) + ((X % p : Nat) : Int) := by
    have h := Nat.div_add_mod X p
    have hc : ((p * (X / p) + X % p : Nat) : Int) = (X : Int) := congrArg Nat.cast h
    simp only [Int.natCast_add, Int.natCast_mul] at hc; exact hc.symm
  have hy : (Y : Int) = (p : Int) * ((Y / p : Nat) : Int) + ((Y % p : Nat) : Int) := by
    have h := Nat.div_add_mod Y p
    have hc : ((p * (Y / p) + Y % p : Nat) : Int) = (Y : Int) := congrArg Nat.cast h
    simp only [Int.natCast_add, Int.natCast_mul] at hc; exact hc.symm
  constructor
  · intro h
    refine ⟨((X / p : Nat) : Int) - ((Y / p : Nat) : Int), ?_⟩
    have hm : ((X % p : Nat) : Int) = ((Y % p : Nat) : Int) := congrArg Nat.cast h
    grind
  · intro ⟨q, hq⟩
    have hxm : X % p < p := Nat.mod_lt X hp
    have hym : Y % p < p := Nat.mod_lt Y hp
    let k : Int := q - ((X / p : Nat) : Int) + ((Y / p : Nat) : Int)
    have hk : ((X % p : Nat) : Int) - ((Y % p : Nat) : Int) = (p : Int) * k := by
      dsimp only [k]; grind
    by_cases hk0 : k = 0
    · rw [hk0, Int.mul_zero] at hk; omega
    · by_cases hkpos : 0 < k
      · have hge : (p : Int) ≤ (p : Int) * k := by
          have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        omega
      · have hle : (p : Int) * k ≤ -(p : Int) := by
          have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        omega

/-- Helper: `(p : Int) ∣ (X : Int) ↔ p ∣ X` for `p, X : Nat`. -/
theorem int_dvd_nat_iff (p X : Nat) : (p : Int) ∣ (X : Int) ↔ p ∣ X := by
  constructor
  · intro ⟨q, hq⟩
    by_cases hp0 : p = 0
    · subst hp0; simp at hq; exact ⟨0, by omega⟩
    · have hqnn : 0 ≤ q := by
        by_cases h : 0 ≤ q
        · exact h
        · exfalso
          have hneg : q ≤ -1 := by omega
          have hmul : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
          omega
      refine ⟨q.toNat, ?_⟩
      have hqt : (q.toNat : Int) = q := Int.toNat_of_nonneg hqnn
      have hcast : ((p * q.toNat : Nat) : Int) = (X : Int) := by
        rw [Int.natCast_mul, hqt, ← hq]
      exact Int.ofNat.inj hcast.symm
  · intro ⟨k, hk⟩
    refine ⟨(k : Int), ?_⟩
    have hc : ((p * k : Nat) : Int) = (X : Int) := congrArg Nat.cast hk.symm
    rw [Int.natCast_mul] at hc; exact hc.symm

/-- Helper: `(p : Int) ∣ (((X % p : Nat) : Int) - (X : Int))` for all `X, p : Nat`. -/
theorem int_dvd_mod_sub (X p : Nat) : (p : Int) ∣ (((X % p : Nat) : Int) - (X : Int)) := by
  refine ⟨-((X / p : Nat) : Int), ?_⟩
  have h := Nat.div_add_mod X p
  have hc : ((p * (X / p) + X % p : Nat) : Int) = (X : Int) := congrArg Nat.cast h
  simp only [Int.natCast_add, Int.natCast_mul] at hc
  grind

/-- Helper: if `x, y < p` and `(p : Int) ∣ ((x : Int) - (y : Int))`, then `x = y`. -/
theorem eq_of_lt_of_int_dvd {p x y : Nat} (hp : 0 < p) (hx : x < p) (hy : y < p)
    (hd : (p : Int) ∣ ((x : Int) - (y : Int))) : x = y := by
  have h := (nat_mod_eq_iff_int_dvd hp).mpr hd
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

/-- Helper: `sumNat` over `List.range p` is invariant under negation-shift `t ↦ (a + (p - t)) % p`. -/
theorem sumNat_range_sub_mod {p : Nat} (hp : 0 < p) (a : Nat) (f : Nat → Nat) :
    sumNat (List.range p) (fun t => f ((a + (p - t)) % p)) = sumNat (List.range p) f := by
  have hinv : ∀ t < p, (a + (p - (a + (p - t)) % p)) % p = t := by
    intro t ht
    apply eq_of_lt_of_int_dvd hp (Nat.mod_lt _ hp) ht
    obtain ⟨q1, hq1⟩ := int_dvd_mod_sub (a + (p - t)) p
    obtain ⟨q2, hq2⟩ := int_dvd_mod_sub (a + (p - (a + (p - t)) % p)) p
    have hlt1 : (a + (p - t)) % p < p := Nat.mod_lt _ hp
    have hcast1 : ((a + (p - t) : Nat) : Int) = (a : Int) + (p : Int) - (t : Int) := by omega
    have hcast2 : ((a + (p - (a + (p - t)) % p) : Nat) : Int) =
        (a : Int) + (p : Int) - (((a + (p - t)) % p : Nat) : Int) := by omega
    refine ⟨q2 - q1, ?_⟩
    grind
  apply sumNat_bij_range (fun t => (a + (p - t)) % p)
  · intro t _; exact Nat.mod_lt _ hp
  · intro x hx y hy heq
    have h1 := congrArg (fun z => (a + (p - z)) % p) heq
    rw [hinv x hx, hinv y hy] at h1
    exact h1
  · intro y hy
    exact ⟨(a + (p - y)) % p, Nat.mod_lt _ hp, hinv y hy⟩

/-- Helper: for any `1 ≤ c < p` (with `IsPrime p`) and any `r : Nat`, there is EXACTLY ONE
    `v ∈ List.range p` such that `(c * v + r) % p = 0`! -/
theorem sumNat_linear_zero_mod_prime {p c : Nat} (hp : IsPrime p) (hc1 : 1 ≤ c) (hcp : c < p) (r : Nat) :
    sumNat (List.range p) (fun v => if (c * v + r) % p == 0 then 1 else 0) = 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hcop : Nat.gcd c p = 1 := gcd_eq_one_of_prime hp hc1 hcp
  have h1 : sumNat (List.range p) (fun v => if (c * v + r) % p == 0 then 1 else 0) =
      sumNat (List.range p) (fun v => if ((c * v) % p + r) % p == 0 then 1 else 0) :=
    sumNat_congr _ _ _ (fun v _ => by
      have hm : ((c * v) % p + r) % p = (c * v + r) % p := by
        rw [Nat.add_mod ((c * v) % p), Nat.mod_mod, ← Nat.add_mod]
      rw [hm])
  rw [h1]
  have h2 := sumNat_range_mul_coprime hp0 hcop (fun y => if (y + r) % p == 0 then 1 else 0)
  rw [h2]
  have h3 := sumNat_range_shift hp0 r (fun z => if z == 0 then 1 else 0)
  rw [h3]
  cases p with
  | zero => omega
  | succ k =>
    rw [range_succ_cons, sumNat_cons, sumNat_map]
    have hrest : sumNat (List.range k) (fun i => if i + 1 == 0 then 1 else 0) = 0 := by
      rw [sumNat_congr _ _ (fun _ => 0) (fun i _ => by simp), sumNat_zero]
    rw [hrest]; rfl

/-- Exact additive energy `E_2(Λ_p)` of the discrete Knapp paraboloid `Λ_p ⊂ F_p^5`:
    number of quadruples `(a, b, c, d) ∈ (F_p^4)^4` with `a + b ≡ c + d` and `Q4(a) + Q4(b) ≡ Q4(c) + Q4(d) (mod p)`. -/
def knappEnergy (p : Nat) : Nat :=
  sumNat (vec4List p) (fun a =>
    sumNat (vec4List p) (fun c =>
      sumNat (vec4List p) (fun d =>
        let b : Nat × Nat × Nat × Nat :=
          ((c.1 + d.1 + (p - a.1)) % p,
           (c.2.1 + d.2.1 + (p - a.2.1)) % p,
           (c.2.2.1 + d.2.2.1 + (p - a.2.2.1)) % p,
           (c.2.2.2 + d.2.2.2 + (p - a.2.2.2)) % p)
        if (Q4 p a + Q4 p b) % p == (Q4 p c + Q4 p d) % p then 1 else 0)))

/-- Helper: every odd prime `p ≥ 3` satisfies `p % 2 = 1`. -/
theorem odd_of_prime_ge_3 {p : Nat} (hp : IsPrime p) (hodd : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · exfalso
    have h4 : 2 * 2 ≤ p := by omega
    exact hp.2 2 (by decide) h4 h0
  · omega

/-- Helper: every `1 ≤ a < p` modulo a prime `p` has a modular inverse `a_inv < p` with `(a * a_inv) % p = 1`. -/
theorem exists_mod_inv {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ v < p, (a * v) % p = 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hsum := sumNat_linear_zero_mod_prime hp ha1 hap (p - 1)
  by_cases hex : ∃ v ∈ List.range p, (a * v + (p - 1)) % p == 0
  · obtain ⟨v, hvmem, hveq⟩ := hex
    have hvlt : v < p := List.mem_range.mp hvmem
    have hmod0 : (a * v + (p - 1)) % p = 0 := by simpa using hveq
    have h1 : (a * v) % p = 1 := by
      have hm1 : ((a * v) % p + (p - 1)) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod0
      have hlt : (a * v) % p < p := Nat.mod_lt _ hp0
      by_cases hz : (a * v) % p = 0
      · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hm1; omega
      · have hgt : (a * v) % p + (p - 1) = ((a * v) % p - 1) + p := by omega
        rw [hgt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm1
        omega
    exact ⟨v, hvlt, h1⟩
  · exfalso
    have hzero : sumNat (List.range p) (fun v => if (a * v + (p - 1)) % p == 0 then 1 else 0) = 0 := by
      rw [sumNat_congr _ _ (fun _ => 0) (fun v hv => by
        have hne : ((a * v + (p - 1)) % p == 0) = false := by
          cases hb : ((a * v + (p - 1)) % p == 0)
          · rfl
          · exfalso; exact hex ⟨v, hv, hb⟩
        simp [hne]), sumNat_zero]
    omega

/-- Helper: 2D `sumNat` over `[0, p)^2` equals 1D `sumNat` over `[0, p * p)`. -/
theorem sumNat_range_sq_split (p : Nat) (F : Nat → Nat → Nat) :
    sumNat (List.range (p * p)) (fun k => F (k / p) (k % p)) =
    sumNat (List.range p) (fun a => sumNat (List.range p) (fun b => F a b)) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [sumNat]
  · have hpos : 0 < p := by omega
    have hgen : ∀ m, sumNat (List.range (m * p)) (fun k => F (k / p) (k % p)) =
        sumNat (List.range m) (fun a => sumNat (List.range p) (fun b => F a b)) := by
      intro m
      induction m with
      | zero => simp [sumNat]
      | succ m ih =>
        have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
        rw [hmul, List.range_add, sumNat_append, ih, List.range_succ, sumNat_append,
            sumNat_cons, sumNat_nil, Nat.add_zero]
        congr 1
        rw [sumNat_map]
        apply sumNat_congr
        intro b hb
        have hblt : b < p := List.mem_range.mp hb
        have hdiv : (m * p + b) / p = m := by
          rw [Nat.add_comm, Nat.add_mul_div_right b m hpos, Nat.div_eq_of_lt hblt, Nat.zero_add]
        have hmod : (m * p + b) % p = b := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hblt]
        rw [hdiv, hmod]
    exact hgen p

/-- Helper: 2D bijection invariance of `sumNat` over `[0, p)^2` via explicit inverse `(g1, g2)`. -/
theorem sumNat_bij_pairs {p : Nat} (f1 f2 g1 g2 : Nat → Nat → Nat) (w : Nat → Nat → Nat)
    (hf1 : ∀ a < p, ∀ b < p, f1 a b < p)
    (hf2 : ∀ a < p, ∀ b < p, f2 a b < p)
    (hg1 : ∀ u < p, ∀ v < p, g1 u v < p)
    (hg2 : ∀ u < p, ∀ v < p, g2 u v < p)
    (hleft : ∀ a < p, ∀ b < p, g1 (f1 a b) (f2 a b) = a ∧ g2 (f1 a b) (f2 a b) = b)
    (hright : ∀ u < p, ∀ v < p, f1 (g1 u v) (g2 u v) = u ∧ f2 (g1 u v) (g2 u v) = v) :
    sumNat (List.range p) (fun a => sumNat (List.range p) (fun b => w (f1 a b) (f2 a b))) =
    sumNat (List.range p) (fun u => sumNat (List.range p) (fun v => w u v)) := by
  by_cases hp0 : p = 0
  · subst hp0; rfl
  · have hpos : 0 < p := by omega
    rw [← sumNat_range_sq_split p (fun a b => w (f1 a b) (f2 a b)),
        ← sumNat_range_sq_split p w]
    let Φ : Nat → Nat := fun k => f1 (k / p) (k % p) * p + f2 (k / p) (k % p)
    have hrew : sumNat (List.range (p * p)) (fun k => w (f1 (k / p) (k % p)) (f2 (k / p) (k % p))) =
        sumNat (List.range (p * p)) (fun k => w (Φ k / p) (Φ k % p)) := by
      apply sumNat_congr
      intro k hk
      have hklt : k < p * p := List.mem_range.mp hk
      have ha : k / p < p := Nat.div_lt_of_lt_mul hklt
      have hb : k % p < p := Nat.mod_lt k hpos
      have hf2lt : f2 (k / p) (k % p) < p := hf2 _ ha _ hb
      have hdiv : Φ k / p = f1 (k / p) (k % p) := by
        dsimp only [Φ]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hf2lt, Nat.zero_add]
      have hmod : Φ k % p = f2 (k / p) (k % p) := by
        dsimp only [Φ]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf2lt]
      rw [hdiv, hmod]
    rw [hrew]
    apply sumNat_bij_range Φ (f := fun z => w (z / p) (z % p))
    · intro k hk
      have ha : k / p < p := Nat.div_lt_of_lt_mul hk
      have hb : k % p < p := Nat.mod_lt k hpos
      have h1 := hf1 _ ha _ hb
      have h2 := hf2 _ ha _ hb
      dsimp only [Φ]
      have hle : f1 (k / p) (k % p) + 1 ≤ p := by omega
      have hmul : (f1 (k / p) (k % p) + 1) * p ≤ p * p := Nat.mul_le_mul_right p hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · intro x hx y hy heq
      have hxa : x / p < p := Nat.div_lt_of_lt_mul hx
      have hxb : x % p < p := Nat.mod_lt x hpos
      have hya : y / p < p := Nat.div_lt_of_lt_mul hy
      have hyb : y % p < p := Nat.mod_lt y hpos
      have hfx2 := hf2 _ hxa _ hxb
      have hfy2 := hf2 _ hya _ hyb
      have hdivx : Φ x / p = f1 (x / p) (x % p) := by
        dsimp only [Φ]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hfx2, Nat.zero_add]
      have hmodx : Φ x % p = f2 (x / p) (x % p) := by
        dsimp only [Φ]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfx2]
      have hdivy : Φ y / p = f1 (y / p) (y % p) := by
        dsimp only [Φ]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hfy2, Nat.zero_add]
      have hmody : Φ y % p = f2 (y / p) (y % p) := by
        dsimp only [Φ]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfy2]
      have hf1eq : f1 (x / p) (x % p) = f1 (y / p) (y % p) := by rw [← hdivx, ← hdivy, heq]
      have hf2eq : f2 (x / p) (x % p) = f2 (y / p) (y % p) := by rw [← hmodx, ← hmody, heq]
      have hlx := hleft _ hxa _ hxb
      have hly := hleft _ hya _ hyb
      have hdiv_eq : x / p = y / p := by rw [← hlx.1, hf1eq, hf2eq, hly.1]
      have hmod_eq : x % p = y % p := by rw [← hlx.2, hf1eq, hf2eq, hly.2]
      have hdx := Nat.div_add_mod x p
      have hdy := Nat.div_add_mod y p
      rw [← hdx, ← hdy, hdiv_eq, hmod_eq]
    · intro k hk
      have hu : k / p < p := Nat.div_lt_of_lt_mul hk
      have hv : k % p < p := Nat.mod_lt k hpos
      let a := g1 (k / p) (k % p)
      let b := g2 (k / p) (k % p)
      have ha : a < p := hg1 _ hu _ hv
      have hb : b < p := hg2 _ hu _ hv
      refine ⟨a * p + b, ?_, ?_⟩
      · have hle : a + 1 ≤ p := by omega
        have hmul : (a + 1) * p ≤ p * p := Nat.mul_le_mul_right p hle
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · have hdiv : (a * p + b) / p = a := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, Nat.zero_add]
        have hmod : (a * p + b) % p = b := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
        have hr := hright _ hu _ hv
        dsimp only [Φ]
        rw [hdiv, hmod, hr.1, hr.2]
        have hdk := Nat.div_add_mod k p
        rw [Nat.mul_comm]
        exact hdk

/-- Helper: Pigeonhole principle on `Nodup` lists: if `A` is `Nodup` and `∀ x ∈ A, x ∈ B`, then `A.length ≤ B.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro B _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro B hnd hsub
    have hcons := List.nodup_cons.mp hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have htSub : ∀ x, x ∈ t → x ∈ B.erase a := by
      intro x hxt
      have hxa : x ≠ a := fun h => hcons.1 (h ▸ hxt)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hxt))
    have hih := ih (B.erase a) hcons.2 htSub
    have herase_len : (B.erase a).length + 1 = B.length := by
      clear ih hnd hsub hcons htSub hih
      induction B with
      | nil => cases haB
      | cons b s ihB =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have has : a ∈ s := by
            cases List.mem_cons.mp haB with
            | inl h => exact absurd h.symm hba
            | inr h => exact h
          have hneB : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons, hneB, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have := ihB has; omega
    simp only [List.length_cons]
    omega

/-- Helper: `knappDot4Coord` congruence for a single coordinate in `knappEnergy`. -/
theorem knapp_energy_coord_sq {p ai ui vi : Nat} (hai : ai < p) (hui : ui < p) (hvi : vi < p) :
    let ci := (ai + (p - ui)) % p
    let di := (ai + (p - vi)) % p
    let bi := (ci + di + (p - ai)) % p
    (p : Int) ∣ ((ai : Int) * ai + (bi : Int) * bi - ((ci : Int) * ci + (di : Int) * di) - 2 * (ui : Int) * vi) := by
  intro ci di bi
  have hci : (p : Int) ∣ ((ci : Int) - ((ai : Int) - (ui : Int))) := by
    obtain ⟨q, hq⟩ := int_dvd_mod_sub (ai + (p - ui)) p
    have h3 : ((ai + (p - ui) : Nat) : Int) = (ai : Int) + (p : Int) - (ui : Int) := by omega
    refine ⟨q + 1, ?_⟩
    dsimp only [ci]; grind
  have hdi : (p : Int) ∣ ((di : Int) - ((ai : Int) - (vi : Int))) := by
    obtain ⟨q, hq⟩ := int_dvd_mod_sub (ai + (p - vi)) p
    have h3 : ((ai + (p - vi) : Nat) : Int) = (ai : Int) + (p : Int) - (vi : Int) := by omega
    refine ⟨q + 1, ?_⟩
    dsimp only [di]; grind
  have hbi : (p : Int) ∣ ((bi : Int) - ((ai : Int) - (ui : Int) - (vi : Int))) := by
    obtain ⟨qb, hqb⟩ := int_dvd_mod_sub (ci + di + (p - ai)) p
    obtain ⟨qc, hqc⟩ := hci
    obtain ⟨qd, hqd⟩ := hdi
    have hcast : ((ci + di + (p - ai) : Nat) : Int) = (ci : Int) + (di : Int) + (p : Int) - (ai : Int) := by omega
    refine ⟨qb + qc + qd + 1, ?_⟩
    dsimp only [bi]; grind
  obtain ⟨qc, hqc⟩ := hci
  obtain ⟨qd, hqd⟩ := hdi
  obtain ⟨qb, hqb⟩ := hbi
  refine ⟨qb * (bi + (ai - ui - vi)) - qc * (ci + (ai - ui)) - qd * (di + (ai - vi)), ?_⟩
  grind

/-- Helper: exact count of `(u, v) ∈ (F_p^4)^2` with `u · v ≡ 0 (mod p)`: `S_uv + p^3 = p^7 + p^4`. -/
theorem knapp_dot4_zero_count_all_primes (p : Nat) (hp : IsPrime p) (hodd : 3 ≤ p) :
    sumNat (List.range p) (fun u1 =>
      sumNat (List.range p) (fun u2 =>
        sumNat (List.range p) (fun u3 =>
          sumNat (List.range p) (fun u4 =>
            sumNat (List.range p) (fun v1 =>
              sumNat (List.range p) (fun v2 =>
                sumNat (List.range p) (fun v3 =>
                  sumNat (List.range p) (fun v4 =>
                    if (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % p == 0 then 1 else 0)))))))) + p ^ 3 =
    p ^ 7 + p ^ 4 := by
  let innerDot (u1 u2 u3 u4 : Nat) : Nat :=
    sumNat (List.range p) (fun v1 =>
      sumNat (List.range p) (fun v2 =>
        sumNat (List.range p) (fun v3 =>
          sumNat (List.range p) (fun v4 =>
            if (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % p == 0 then 1 else 0))))
  have hinnerDot : ∀ u1 u2 u3 u4, u1 < p → u2 < p → u3 < p → u4 < p →
      innerDot u1 u2 u3 u4 =
      if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else p ^ 3 := by
    intro u1 u2 u3 u4 hu1 hu2 hu3 hu4
    dsimp only [innerDot]
    by_cases h4 : u4 ≠ 0
    · have hne : (u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0) = false := by
        have : (u4 == 0) = false := beq_false_of_ne h4; simp [this]
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : ∀ v1 v2 v3,
          sumNat (List.range p) (fun v4 =>
            if (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % p == 0 then 1 else 0) = 1 := by
        intro v1 v2 v3
        have hrew : sumNat (List.range p) (fun v4 =>
            if (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % p == 0 then 1 else 0) =
            sumNat (List.range p) (fun v4 =>
              if (u4 * v4 + (u1 * v1 + u2 * v2 + u3 * v3)) % p == 0 then 1 else 0) :=
          sumNat_congr _ _ _ (fun v4 _ => by rw [Nat.add_comm (u1 * v1 + u2 * v2 + u3 * v3)])
        rw [hrew]
        exact sumNat_linear_zero_mod_prime hp (by omega) hu4 _
      rw [sumNat_congr _ _ (fun _ => p * p) (fun v1 _ => by
        rw [sumNat_congr _ _ (fun _ => p) (fun v2 _ => by
          rw [sumNat_congr _ _ (fun _ => 1) (fun v3 _ => hstep v1 v2 v3), sumNat_const, List.length_range, Nat.mul_one]),
          sumNat_const, List.length_range]),
        sumNat_const, List.length_range]
      simp [Nat.pow_succ, Nat.pow_zero]; grind
    · have hu40 : u4 = 0 := by omega
      subst hu40
      by_cases h3 : u3 ≠ 0
      · have hne : (u1 == 0 && u2 == 0 && u3 == 0 && (0 : Nat) == 0) = false := by
          have : (u3 == 0) = false := beq_false_of_ne h3; simp [this]
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ v1 v2,
            sumNat (List.range p) (fun v3 =>
              sumNat (List.range p) (fun v4 =>
                if (u1 * v1 + u2 * v2 + u3 * v3 + 0 * v4) % p == 0 then 1 else 0)) = p := by
          intro v1 v2
          have hrew : sumNat (List.range p) (fun v3 =>
              sumNat (List.range p) (fun v4 =>
                if (u1 * v1 + u2 * v2 + u3 * v3 + 0 * v4) % p == 0 then 1 else 0)) =
              p * sumNat (List.range p) (fun v3 =>
                if (u3 * v3 + (u1 * v1 + u2 * v2)) % p == 0 then 1 else 0) := by
            rw [← sumNat_mul_left]
            apply sumNat_congr; intro v3 _
            rw [sumNat_congr _ _ (fun _ => if (u3 * v3 + (u1 * v1 + u2 * v2)) % p == 0 then 1 else 0)
              (fun v4 _ => by simp only [Nat.zero_mul, Nat.add_zero, Nat.add_comm (u1 * v1 + u2 * v2)]),
              sumNat_const, List.length_range]
          rw [hrew, sumNat_linear_zero_mod_prime hp (by omega) hu3 _, Nat.mul_one]
        rw [sumNat_congr _ _ (fun _ => p * p) (fun v1 _ => by
          rw [sumNat_congr _ _ (fun _ => p) (fun v2 _ => hstep v1 v2), sumNat_const, List.length_range]),
          sumNat_const, List.length_range]
        simp [Nat.pow_succ, Nat.pow_zero]; grind
      · have hu30 : u3 = 0 := by omega
        subst hu30
        by_cases h2 : u2 ≠ 0
        · have hne : (u1 == 0 && u2 == 0 && (0 : Nat) == 0 && (0 : Nat) == 0) = false := by
            have : (u2 == 0) = false := beq_false_of_ne h2; simp [this]
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep : ∀ v1,
              sumNat (List.range p) (fun v2 =>
                sumNat (List.range p) (fun v3 =>
                  sumNat (List.range p) (fun v4 =>
                    if (u1 * v1 + u2 * v2 + 0 * v3 + 0 * v4) % p == 0 then 1 else 0))) = p * p := by
            intro v1
            have hrew : sumNat (List.range p) (fun v2 =>
                sumNat (List.range p) (fun v3 =>
                  sumNat (List.range p) (fun v4 =>
                    if (u1 * v1 + u2 * v2 + 0 * v3 + 0 * v4) % p == 0 then 1 else 0))) =
                (p * p) * sumNat (List.range p) (fun v2 =>
                  if (u2 * v2 + u1 * v1) % p == 0 then 1 else 0) := by
              rw [← sumNat_mul_left]
              apply sumNat_congr; intro v2 _
              rw [sumNat_congr _ _ (fun _ => p * (if (u2 * v2 + u1 * v1) % p == 0 then 1 else 0)) (fun v3 _ => by
                rw [sumNat_congr _ _ (fun _ => if (u2 * v2 + u1 * v1) % p == 0 then 1 else 0)
                  (fun v4 _ => by simp only [Nat.zero_mul, Nat.add_zero, Nat.add_comm (u1 * v1)]),
                  sumNat_const, List.length_range]),
                sumNat_const, List.length_range, Nat.mul_assoc]
            rw [hrew, sumNat_linear_zero_mod_prime hp (by omega) hu2 _, Nat.mul_one]
          rw [sumNat_congr _ _ (fun _ => p * p) (fun v1 _ => hstep v1), sumNat_const, List.length_range]
          simp [Nat.pow_succ, Nat.pow_zero]; grind
        · have hu20 : u2 = 0 := by omega
          subst hu20
          by_cases h1 : u1 ≠ 0
          · have hne : (u1 == 0 && (0 : Nat) == 0 && (0 : Nat) == 0 && (0 : Nat) == 0) = false := by
              have : (u1 == 0) = false := beq_false_of_ne h1; simp [this]
            rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hrew : sumNat (List.range p) (fun v1 =>
                sumNat (List.range p) (fun v2 =>
                  sumNat (List.range p) (fun v3 =>
                    sumNat (List.range p) (fun v4 =>
                      if (u1 * v1 + 0 * v2 + 0 * v3 + 0 * v4) % p == 0 then 1 else 0)))) =
                (p * (p * p)) * sumNat (List.range p) (fun v1 =>
                  if (u1 * v1 + 0) % p == 0 then 1 else 0) := by
              rw [← sumNat_mul_left]
              apply sumNat_congr; intro v1 _
              rw [sumNat_congr _ _ (fun _ => p * (p * (if (u1 * v1 + 0) % p == 0 then 1 else 0))) (fun v2 _ => by
                rw [sumNat_congr _ _ (fun _ => p * (if (u1 * v1 + 0) % p == 0 then 1 else 0)) (fun v3 _ => by
                  rw [sumNat_congr _ _ (fun _ => if (u1 * v1 + 0) % p == 0 then 1 else 0)
                    (fun v4 _ => by simp only [Nat.zero_mul, Nat.add_zero]),
                    sumNat_const, List.length_range]),
                  sumNat_const, List.length_range]),
                sumNat_const, List.length_range, Nat.mul_assoc, Nat.mul_assoc]
            rw [hrew, sumNat_linear_zero_mod_prime hp (by omega) hu1 0, Nat.mul_one]
            simp [Nat.pow_succ, Nat.pow_zero]; grind
          · have hu10 : u1 = 0 := by omega
            subst hu10
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rw [sumNat_congr _ _ (fun _ => p * (p * p)) (fun v1 _ => by
              rw [sumNat_congr _ _ (fun _ => p * p) (fun v2 _ => by
                rw [sumNat_congr _ _ (fun _ => p) (fun v3 _ => by
                  rw [sumNat_congr _ _ (fun _ => 1) (fun v4 _ => by simp), sumNat_const, List.length_range, Nat.mul_one]),
                  sumNat_const, List.length_range]),
                sumNat_const, List.length_range]),
              sumNat_const, List.length_range]
            simp [Nat.pow_succ, Nat.pow_zero]; grind
  have hzero1 : ∀ (c : Nat),
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 =>
              if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then c else 0)))) = c := by
    intro c
    have h1 : ∀ (k : Nat) (g : Nat → Nat),
        sumNat (List.range (k + 1)) (fun x => if x == 0 then g x else 0) = g 0 := by
      intro k g
      rw [range_succ_cons, sumNat_cons, sumNat_map]
      have hrest : sumNat (List.range k) (fun i => if i + 1 == 0 then g (i + 1) else 0) = 0 := by
        rw [sumNat_congr _ _ (fun _ => 0) (fun i _ => by simp), sumNat_zero]
      rw [hrest]; simp
    cases hp_eq : p with
    | zero => omega
    | succ k =>
      have hr4 : ∀ u1 u2 u3,
          sumNat (List.range (k + 1)) (fun u4 => if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then c else 0) =
          if u1 == 0 && u2 == 0 && u3 == 0 then c else 0 := by
        intro u1 u2 u3
        by_cases h : (u1 == 0 && u2 == 0 && u3 == 0) = true
        · simp only [h, Bool.true_and, ↓reduceIte]; exact h1 k (fun _ => c)
        · have hf : (u1 == 0 && u2 == 0 && u3 == 0) = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumNat_zero]
      have hr3 : ∀ u1 u2,
          sumNat (List.range (k + 1)) (fun u3 => if u1 == 0 && u2 == 0 && u3 == 0 then c else 0) =
          if u1 == 0 && u2 == 0 then c else 0 := by
        intro u1 u2
        by_cases h : (u1 == 0 && u2 == 0) = true
        · simp only [h, Bool.true_and, ↓reduceIte]; exact h1 k (fun _ => c)
        · have hf : (u1 == 0 && u2 == 0) = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumNat_zero]
      have hr2 : ∀ u1,
          sumNat (List.range (k + 1)) (fun u2 => if u1 == 0 && u2 == 0 then c else 0) =
          if u1 == 0 then c else 0 := by
        intro u1
        by_cases h : (u1 == 0) = true
        · simp only [h, Bool.true_and, ↓reduceIte]; exact h1 k (fun _ => c)
        · have hf : (u1 == 0) = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumNat_zero]
      rw [sumNat_congr _ _ _ (fun u1 _ =>
        sumNat_congr _ _ _ (fun u2 _ =>
          sumNat_congr _ _ _ (fun u3 _ => hr4 u1 u2 u3)))]
      rw [sumNat_congr _ _ _ (fun u1 _ =>
        sumNat_congr _ _ _ (fun u2 _ => hr3 u1 u2))]
      rw [sumNat_congr _ _ _ (fun u1 _ => hr2 u1)]
      exact h1 k (fun _ => c)
  have hSrew :
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 => innerDot u1 u2 u3 u4)))) =
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 =>
              if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else p ^ 3)))) := by
    apply sumNat_congr; intro u1 hu1
    apply sumNat_congr; intro u2 hu2
    apply sumNat_congr; intro u3 hu3
    apply sumNat_congr; intro u4 hu4
    exact hinnerDot u1 u2 u3 u4 (List.mem_range.mp hu1) (List.mem_range.mp hu2)
      (List.mem_range.mp hu3) (List.mem_range.mp hu4)
  change sumNat (List.range p) (fun u1 =>
      sumNat (List.range p) (fun u2 =>
        sumNat (List.range p) (fun u3 =>
          sumNat (List.range p) (fun u4 => innerDot u1 u2 u3 u4)))) + p ^ 3 = p ^ 7 + p ^ 4
  rw [hSrew]
  have hL :
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 =>
              if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else p ^ 3)))) + p ^ 3 =
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 =>
              p ^ 3 + (if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else 0))))) := by
    have hadd0 :
        sumNat (List.range p) (fun u1 =>
          sumNat (List.range p) (fun u2 =>
            sumNat (List.range p) (fun u3 =>
              sumNat (List.range p) (fun u4 =>
                if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else p ^ 3)))) + p ^ 3 =
        sumNat (List.range p) (fun u1 =>
          sumNat (List.range p) (fun u2 =>
            sumNat (List.range p) (fun u3 =>
              sumNat (List.range p) (fun u4 =>
                if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else p ^ 3)))) +
        sumNat (List.range p) (fun u1 =>
          sumNat (List.range p) (fun u2 =>
            sumNat (List.range p) (fun u3 =>
              sumNat (List.range p) (fun u4 =>
                if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 3 else 0)))) :=
      congrArg (_ + ·) (hzero1 (p ^ 3)).symm
    rw [hadd0]
    rw [← sumNat_add]; apply sumNat_congr; intro u1 _
    rw [← sumNat_add]; apply sumNat_congr; intro u2 _
    rw [← sumNat_add]; apply sumNat_congr; intro u3 _
    rw [← sumNat_add]; apply sumNat_congr; intro u4 _
    cases (u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0) <;> simp [Nat.add_comm]
  rw [hL]
  have hsplit :
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 =>
              p ^ 3 + (if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else 0))))) =
      sumNat (List.range p) (fun _ =>
        sumNat (List.range p) (fun _ =>
          sumNat (List.range p) (fun _ =>
            sumNat (List.range p) (fun _ => p ^ 3)))) +
      sumNat (List.range p) (fun u1 =>
        sumNat (List.range p) (fun u2 =>
          sumNat (List.range p) (fun u3 =>
            sumNat (List.range p) (fun u4 =>
              if u1 == 0 && u2 == 0 && u3 == 0 && u4 == 0 then p ^ 4 else 0)))) := by
    rw [← sumNat_add]; apply sumNat_congr; intro u1 _
    rw [← sumNat_add]; apply sumNat_congr; intro u2 _
    rw [← sumNat_add]; apply sumNat_congr; intro u3 _
    exact sumNat_add _ _ _
  rw [hsplit, hzero1 (p ^ 4)]
  simp only [sumNat_const, List.length_range]
  have hpow7 : p * (p * (p * (p * p ^ 3))) = p ^ 7 := by
    simp [Nat.pow_succ, Nat.pow_zero]; grind
  rw [hpow7]

/-- **Theorem 5.8 (Exact Ramanujan-Flat 4th-Moment Energy of Hiep Han's Discrete Knapp Paraboloid `Λ_p ⊂ F_p^5`, ALL Odd Primes `p`):**
    For EVERY odd prime `p` (`IsPrime p ∧ 3 ≤ p`):
      `knappEnergy p + p ^ 7 = p ^ 11 + p ^ 8`
    (equivalently, `E_2(Λ_p) = p^{11} + p^8 - p^7`, proving the exact Ramanujan-flat 4th-moment
    excess `E_2(Λ_p) - |Λ_p|^4 / n = (p - 1) p^7` matching Hiep Han `arXiv:2612.35167`!). -/
theorem knapp_paraboloid_energy_all_primes (p : Nat) (hp : IsPrime p) (hodd : 3 ≤ p) :
    knappEnergy p + p ^ 7 = p ^ 11 + p ^ 8 := by
  have hp0 : 0 < p := by omega
  have h2notdvd : ¬ (p ∣ 2) := by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hquad_iff : ∀ (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 : Nat),
      a1 < p → a2 < p → a3 < p → a4 < p →
      u1 < p → u2 < p → u3 < p → u4 < p →
      v1 < p → v2 < p → v3 < p → v4 < p →
      let c := ((a1 + (p - u1)) % p, (a2 + (p - u2)) % p, (a3 + (p - u3)) % p, (a4 + (p - u4)) % p)
      let d := ((a1 + (p - v1)) % p, (a2 + (p - v2)) % p, (a3 + (p - v3)) % p, (a4 + (p - v4)) % p)
      let b := ((c.1 + d.1 + (p - a1)) % p, (c.2.1 + d.2.1 + (p - a2)) % p,
                (c.2.2.1 + d.2.2.1 + (p - a3)) % p, (c.2.2.2 + d.2.2.2 + (p - a4)) % p)
      ((Q4 p (a1, a2, a3, a4) + Q4 p b) % p == (Q4 p c + Q4 p d) % p) =
      ((u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % p == 0) := by
    intro a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 ha1 ha2 ha3 ha4 hu1 hu2 hu3 hu4 hv1 hv2 hv3 hv4
    intro c d b
    obtain ⟨k1, hk1⟩ := knapp_energy_coord_sq ha1 hu1 hv1
    obtain ⟨k2, hk2⟩ := knapp_energy_coord_sq ha2 hu2 hv2
    obtain ⟨k3, hk3⟩ := knapp_energy_coord_sq ha3 hu3 hv3
    obtain ⟨k4, hk4⟩ := knapp_energy_coord_sq ha4 hu4 hv4
    let A := a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4
    let B := b.1 * b.1 + b.2.1 * b.2.1 + b.2.2.1 * b.2.2.1 + b.2.2.2 * b.2.2.2
    let C := c.1 * c.1 + c.2.1 * c.2.1 + c.2.2.1 * c.2.2.1 + c.2.2.2 * c.2.2.2
    let D := d.1 * d.1 + d.2.1 * d.2.1 + d.2.2.1 * d.2.2.1 + d.2.2.2 * d.2.2.2
    let dot := u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4
    have hAB : (Q4 p (a1, a2, a3, a4) + Q4 p b) % p = (A + B) % p := by
      dsimp only [Q4, A, B]; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hCD : (Q4 p c + Q4 p d) % p = (C + D) % p := by
      dsimp only [Q4, C, D]; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have htot : ((A + B : Nat) : Int) - ((C + D : Nat) : Int) =
        ((2 * dot : Nat) : Int) + (p : Int) * (k1 + k2 + k3 + k4) := by
      dsimp only [A, B, C, D, dot]
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    have hiff : (A + B) % p = (C + D) % p ↔ dot % p = 0 := by
      rw [nat_mod_eq_iff_int_dvd hp0, htot]
      have hdvd_iff : (p : Int) ∣ (((2 * dot : Nat) : Int) + (p : Int) * (k1 + k2 + k3 + k4)) ↔
          (p : Int) ∣ ((2 * dot : Nat) : Int) := by
        constructor
        · intro ⟨q, hq⟩; exact ⟨q - (k1 + k2 + k3 + k4), by grind⟩
        · intro ⟨q, hq⟩; exact ⟨q + (k1 + k2 + k3 + k4), by grind⟩
      rw [hdvd_iff, int_dvd_nat_iff, prime_dvd_mul_iff hp]
      constructor
      · intro h
        cases h with
        | inl h2 => exact absurd h2 h2notdvd
        | inr hd => exact Nat.mod_eq_zero_of_dvd hd
      · intro h
        exact Or.inr (Nat.dvd_of_mod_eq_zero h)
    rw [hAB, hCD]
    exact beq_eq_beq_of_iff hiff
  let S_uv : Nat :=
    sumNat (List.range p) (fun u1 =>
      sumNat (List.range p) (fun u2 =>
        sumNat (List.range p) (fun u3 =>
          sumNat (List.range p) (fun u4 =>
            sumNat (List.range p) (fun v1 =>
              sumNat (List.range p) (fun v2 =>
                sumNat (List.range p) (fun v3 =>
                  sumNat (List.range p) (fun v4 =>
                    if (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % p == 0 then 1 else 0))))))))
  have hS_uv : S_uv + p ^ 3 = p ^ 7 + p ^ 4 := knapp_dot4_zero_count_all_primes p hp hodd
  have hE : knappEnergy p = p ^ 4 * S_uv := by
    unfold knappEnergy
    have hinner : ∀ a ∈ vec4List p,
        sumNat (vec4List p) (fun c =>
          sumNat (vec4List p) (fun d =>
            let b : Nat × Nat × Nat × Nat :=
              ((c.1 + d.1 + (p - a.1)) % p,
               (c.2.1 + d.2.1 + (p - a.2.1)) % p,
               (c.2.2.1 + d.2.2.1 + (p - a.2.2.1)) % p,
               (c.2.2.2 + d.2.2.2 + (p - a.2.2.2)) % p)
            if (Q4 p a + Q4 p b) % p == (Q4 p c + Q4 p d) % p then 1 else 0)) = S_uv := by
      intro ⟨a1, a2, a3, a4⟩ ha_mem
      have ha_lt : a1 < p ∧ a2 < p ∧ a3 < p ∧ a4 < p := by
        unfold vec4List at ha_mem
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha_mem
        obtain ⟨x1, hx1, x2, hx2, x3, hx3, x4, hx4, heq⟩ := ha_mem
        cases heq; exact ⟨hx1, hx2, hx3, hx4⟩
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ha_lt
      rw [sumNat_vec4List]
      rw [← sumNat_range_sub_mod hp0 a1]
      apply sumNat_congr; intro u1 hu1
      rw [← sumNat_range_sub_mod hp0 a2]
      apply sumNat_congr; intro u2 hu2
      rw [← sumNat_range_sub_mod hp0 a3]
      apply sumNat_congr; intro u3 hu3
      rw [← sumNat_range_sub_mod hp0 a4]
      apply sumNat_congr; intro u4 hu4
      rw [sumNat_vec4List]
      rw [← sumNat_range_sub_mod hp0 a1]
      apply sumNat_congr; intro v1 hv1
      rw [← sumNat_range_sub_mod hp0 a2]
      apply sumNat_congr; intro v2 hv2
      rw [← sumNat_range_sub_mod hp0 a3]
      apply sumNat_congr; intro v3 hv3
      rw [← sumNat_range_sub_mod hp0 a4]
      apply sumNat_congr; intro v4 hv4
      have hq := hquad_iff a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4
        ha1 ha2 ha3 ha4
        (List.mem_range.mp hu1) (List.mem_range.mp hu2) (List.mem_range.mp hu3) (List.mem_range.mp hu4)
        (List.mem_range.mp hv1) (List.mem_range.mp hv2) (List.mem_range.mp hv3) (List.mem_range.mp hv4)
      dsimp only at hq ⊢
      rw [hq]
    rw [sumNat_congr _ _ (fun _ => S_uv) hinner, sumNat_const, knapp_paraboloid_card_all_primes]
  rw [hE]
  have h1 : p ^ 4 * (S_uv + p ^ 3) = p ^ 4 * (p ^ 7 + p ^ 4) := congrArg (p ^ 4 * ·) hS_uv
  rw [Nat.mul_add, Nat.mul_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h1
  exact h1

/-- Exact 3-AP count on the discrete Knapp paraboloid `Λ_p ⊂ F_p^5`:
    number of `(x, d) ∈ (F_p^4)^2` with `Q4(x) + Q4(x + 2d) ≡ 2 Q4(x + d) (mod p)`. -/
def knappAP3Count (p : Nat) : Nat :=
  sumNat (vec4List p) (fun x =>
    sumNat (vec4List p) (fun d =>
      let x1 := ((x.1 + d.1) % p, (x.2.1 + d.2.1) % p, (x.2.2.1 + d.2.2.1) % p, (x.2.2.2 + d.2.2.2) % p)
      let x2 := ((x.1 + 2 * d.1) % p, (x.2.1 + 2 * d.2.1) % p, (x.2.2.1 + 2 * d.2.2.1) % p, (x.2.2.2 + 2 * d.2.2.2) % p)
      if (Q4 p x + Q4 p x2) % p == (2 * Q4 p x1) % p then 1 else 0))

/-- Number of isotropic vectors `d ∈ F_p^4` with `d1^2 + d2^2 + d3^2 + d4^2 ≡ 0 (mod p)`. -/
def isotropic4Count (p : Nat) : Nat :=
  sumNat (vec4List p) (fun d => if Q4 p d == 0 then 1 else 0)

/-- Number of pairs `(a, b) ∈ F_p^2` with `(a^2 + b^2) % p = t`. -/
def sumTwoSqCount (p t : Nat) : Nat :=
  sumNat (List.range p) (fun a =>
    sumNat (List.range p) (fun b => if (a * a + b * b) % p == t then 1 else 0))

/-- Helper: `sumNat (List.range p) (sumTwoSqCount p) = p * p` for `0 < p`. -/
theorem sumTwoSqCount_sum_all {p : Nat} (hp : 0 < p) :
    sumNat (List.range p) (fun t => sumTwoSqCount p t) = p * p := by
  unfold sumTwoSqCount
  rw [sumNat_swap]
  have h1 : ∀ a ∈ List.range p,
      sumNat (List.range p) (fun t => sumNat (List.range p) (fun b => if (a * a + b * b) % p == t then 1 else 0)) = p := by
    intro a _
    rw [sumNat_swap]
    have h2 : ∀ b ∈ List.range p,
        sumNat (List.range p) (fun t => if (a * a + b * b) % p == t then 1 else 0) = 1 := by
      intro b _
      have hlt : (a * a + b * b) % p < p := Nat.mod_lt _ hp
      -- Exactly one `t ∈ List.range p` equals `r := (a*a + b*b) % p`!
      have huniq : ∀ (n r : Nat), r < n →
          sumNat (List.range n) (fun t => if r == t then 1 else 0) = 1 := by
        intro n
        induction n with
        | zero => intro r hr; omega
        | succ n ih =>
          intro r hr
          rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]
          by_cases heq : r = n
          · subst heq
            have h0 : sumNat (List.range r) (fun t => if r == t then 1 else 0) = 0 := by
              rw [sumNat_congr _ _ (fun _ => 0) (fun t ht => by
                have htlt : t < r := List.mem_range.mp ht
                have hne : (r == t) = false := beq_false_of_ne (by omega)
                simp [hne]), sumNat_zero]
            rw [h0]; simp
          · have hlt' : r < n := by omega
            have hne : (r == n) = false := beq_false_of_ne heq
            rw [ih r hlt']; simp [hne]
      exact huniq p ((a * a + b * b) % p) hlt
    rw [sumNat_congr _ _ (fun _ => 1) h2, sumNat_const, List.length_range, Nat.mul_one]
  rw [sumNat_congr _ _ (fun _ => p) h1, sumNat_const, List.length_range]

/-- Helper: decomposing `isotropic4Count p` as `∑_{t < p} c2(t) * c2((p - t) % p)`. -/
theorem isotropic4Count_eq_sum_two_sq {p : Nat} (hp : 0 < p) :
    isotropic4Count p =
    sumNat (List.range p) (fun t => sumTwoSqCount p t * sumTwoSqCount p ((p - t) % p)) := by
  unfold isotropic4Count
  rw [sumNat_vec4List]
  have hind : ∀ (x y : Nat), x < p → y < p →
      (if (x + y) % p == 0 then 1 else 0) =
      sumNat (List.range p) (fun t => (if x == t then 1 else 0) * (if y == (p - t) % p then 1 else 0)) := by
    intro x y hx hy
    have huniq : ∀ (n : Nat) (g : Nat → Nat), x < n →
        sumNat (List.range n) (fun t => (if x == t then 1 else 0) * g t) = g x := by
      intro n g
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro h
        rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]
        by_cases heq : x = n
        · subst heq
          have h0 : sumNat (List.range x) (fun t => (if x == t then 1 else 0) * g t) = 0 := by
            rw [sumNat_congr _ _ (fun _ => 0) (fun t ht => by
              have htlt : t < x := List.mem_range.mp ht
              have hne : (x == t) = false := beq_false_of_ne (by omega)
              simp [hne]), sumNat_zero]
          rw [h0]; simp
        · have hne : (x == n) = false := beq_false_of_ne heq
          rw [ih (by omega)]; simp [hne]
    rw [huniq p (fun t => if y == (p - t) % p then 1 else 0) hx]
    have hiff : (x + y) % p = 0 ↔ y = (p - x) % p := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Nat.mod_eq_of_lt hy]
      · have hpx : (p - x) % p = p - x := Nat.mod_eq_of_lt (by omega)
        rw [hpx]
        constructor
        · intro h
          by_cases hlt : x + y < p
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have hge : x + y = (x + y - p) + p := by omega
            rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
        · intro h; subst h
          have : x + (p - x) = p := by omega
          rw [this, Nat.mod_self]
    rw [beq_eq_beq_of_iff hiff]
  have hstep1 :
      sumNat (List.range p) (fun d1 =>
        sumNat (List.range p) (fun d2 =>
          sumNat (List.range p) (fun d3 =>
            sumNat (List.range p) (fun d4 => if Q4 p (d1, d2, d3, d4) == 0 then 1 else 0)))) =
      sumNat (List.range p) (fun d1 =>
        sumNat (List.range p) (fun d2 =>
          sumNat (List.range p) (fun d3 =>
            sumNat (List.range p) (fun d4 =>
              sumNat (List.range p) (fun t =>
                (if (d1 * d1 + d2 * d2) % p == t then 1 else 0) *
                (if (d3 * d3 + d4 * d4) % p == (p - t) % p then 1 else 0)))))) := by
    apply sumNat_congr; intro d1 _
    apply sumNat_congr; intro d2 _
    apply sumNat_congr; intro d3 _
    apply sumNat_congr; intro d4 _
    have hQ : Q4 p (d1, d2, d3, d4) = ((d1 * d1 + d2 * d2) % p + (d3 * d3 + d4 * d4) % p) % p := by
      dsimp only [Q4]
      have hassoc : d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 = (d1 * d1 + d2 * d2) + (d3 * d3 + d4 * d4) := by omega
      rw [hassoc, Nat.add_mod]
    rw [hQ]
    exact hind ((d1 * d1 + d2 * d2) % p) ((d3 * d3 + d4 * d4) % p) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  rw [hstep1]
  -- Pull `t` to the outside!
  have hpull3 : ∀ d1 d2,
      sumNat (List.range p) (fun d3 =>
        sumNat (List.range p) (fun d4 =>
          sumNat (List.range p) (fun t =>
            (if (d1 * d1 + d2 * d2) % p == t then 1 else 0) *
            (if (d3 * d3 + d4 * d4) % p == (p - t) % p then 1 else 0)))) =
      sumNat (List.range p) (fun t =>
        (if (d1 * d1 + d2 * d2) % p == t then 1 else 0) * sumTwoSqCount p ((p - t) % p)) := by
    intro d1 d2
    rw [sumNat_congr _ _ _ (fun d3 _ => sumNat_swap (List.range p) (List.range p) _)]
    rw [sumNat_swap]
    apply sumNat_congr; intro t _
    unfold sumTwoSqCount
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro d3 _
    rw [← sumNat_mul_left]
  rw [sumNat_congr _ _ _ (fun d1 _ => sumNat_congr _ _ _ (fun d2 _ => hpull3 d1 d2))]
  rw [sumNat_congr _ _ _ (fun d1 _ => sumNat_swap (List.range p) (List.range p) _)]
  rw [sumNat_swap]
  apply sumNat_congr; intro t _
  unfold sumTwoSqCount
  rw [Nat.mul_comm, ← sumNat_mul_left]
  apply sumNat_congr; intro d1 _
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro d2 _
  exact Nat.mul_comm _ _

/-- Pure-`Int` ring identities for Gaussian/splitting bijections (explicit 1-line factoring for instant `< 1 ms` `grind`). -/
private theorem int_root_inv_left1 (P H I A B U V G q1 q2 qg qh : Int)
    (h1 : U - (A + I * B) = P * q1) (h2 : V - (A - I * B) = P * q2)
    (h3 : G - H * (U + V) = P * qg) (h4 : 2 * H - 1 = P * qh) :
    G - A = P * (qg + H * (q1 + q2) + qh * A) := by
  have hU : U = A + I * B + P * q1 := by omega
  have hV : V = A - I * B + P * q2 := by omega
  have hG : G = H * (U + V) + P * qg := by omega
  rw [hG, hU, hV]
  calc H * ((A + I * B + P * q1) + (A - I * B + P * q2)) + P * qg - A
      = (2 * H - 1) * A + P * (qg + H * (q1 + q2)) := by grind only
    _ = (P * qh) * A + P * (qg + H * (q1 + q2)) := by rw [h4]
    _ = P * (qg + H * (q1 + q2) + qh * A) := by grind only

private theorem int_root_inv_left2 (P H I A B U V G q1 q2 qg qh qi : Int)
    (h1 : U - (A + I * B) = P * q1) (h2 : V - (A - I * B) = P * q2)
    (h3 : G - H * (-I) * (U - V) = P * qg) (h4 : 2 * H - 1 = P * qh) (h5 : I * I + 1 = P * qi) :
    G - B = P * (qg - H * I * (q1 - q2) - 2 * H * qi * B + qh * B) := by
  have hU : U = A + I * B + P * q1 := by omega
  have hV : V = A - I * B + P * q2 := by omega
  have hG : G = H * (-I) * (U - V) + P * qg := by omega
  rw [hG, hU, hV]
  calc H * (-I) * ((A + I * B + P * q1) - (A - I * B + P * q2)) + P * qg - B
      = (-2 * H * B) * (I * I + 1) + (2 * H - 1) * B + P * (qg - H * I * (q1 - q2)) := by grind only
    _ = (-2 * H * B) * (P * qi) + (P * qh) * B + P * (qg - H * I * (q1 - q2)) := by rw [h5, h4]
    _ = P * (qg - H * I * (q1 - q2) - 2 * H * qi * B + qh * B) := by grind only

private theorem int_root_inv_right1 (P H I U V A B F q1 q2 qf qh qi : Int)
    (h1 : A - H * (U + V) = P * q1) (h2 : B - H * (-I) * (U - V) = P * q2)
    (h3 : F - (A + I * B) = P * qf) (h4 : 2 * H - 1 = P * qh) (h5 : I * I + 1 = P * qi) :
    F - U = P * (qf + q1 + I * q2 - H * qi * (U - V) + qh * U) := by
  have hA : A = H * (U + V) + P * q1 := by omega
  have hB : B = H * (-I) * (U - V) + P * q2 := by omega
  have hF : F = A + I * B + P * qf := by omega
  rw [hF, hA, hB]
  calc (H * (U + V) + P * q1) + I * (H * (-I) * (U - V) + P * q2) + P * qf - U
      = (-H * (U - V)) * (I * I + 1) + (2 * H - 1) * U + P * (qf + q1 + I * q2) := by grind only
    _ = (-H * (U - V)) * (P * qi) + (P * qh) * U + P * (qf + q1 + I * q2) := by rw [h5, h4]
    _ = P * (qf + q1 + I * q2 - H * qi * (U - V) + qh * U) := by grind only

private theorem int_root_inv_right2 (P H I U V A B F q1 q2 qf qh qi : Int)
    (h1 : A - H * (U + V) = P * q1) (h2 : B - H * (-I) * (U - V) = P * q2)
    (h3 : F - (A - I * B) = P * qf) (h4 : 2 * H - 1 = P * qh) (h5 : I * I + 1 = P * qi) :
    F - V = P * (qf + q1 - I * q2 + H * qi * (U - V) + qh * V) := by
  have hA : A = H * (U + V) + P * q1 := by omega
  have hB : B = H * (-I) * (U - V) + P * q2 := by omega
  have hF : F = A - I * B + P * qf := by omega
  rw [hF, hA, hB]
  calc (H * (U + V) + P * q1) - I * (H * (-I) * (U - V) + P * q2) + P * qf - V
      = (H * (U - V)) * (I * I + 1) + (2 * H - 1) * V + P * (qf + q1 - I * q2) := by grind only
    _ = (H * (U - V)) * (P * qi) + (P * qh) * V + P * (qf + q1 - I * q2) := by rw [h5, h4]
    _ = P * (qf + q1 - I * q2 + H * qi * (U - V) + qh * V) := by grind only

private theorem int_gauss_inv_left1 (P A0 B0 T TI X Y U V G q1 q2 qg qab qti : Int)
    (h1 : U - (A0 * X - B0 * Y) = P * q1) (h2 : V - (B0 * X + A0 * Y) = P * q2)
    (h3 : G - TI * (A0 * U + B0 * V) = P * qg) (h4 : A0 * A0 + B0 * B0 - T = P * qab)
    (h5 : T * TI - 1 = P * qti) :
    G - X = P * (qg + TI * (A0 * q1 + B0 * q2 + qab * X) + qti * X) := by
  have hU : U = A0 * X - B0 * Y + P * q1 := by omega
  have hV : V = B0 * X + A0 * Y + P * q2 := by omega
  have hG : G = TI * (A0 * U + B0 * V) + P * qg := by omega
  rw [hG, hU, hV]
  calc TI * (A0 * (A0 * X - B0 * Y + P * q1) + B0 * (B0 * X + A0 * Y + P * q2)) + P * qg - X
      = (TI * X) * (A0 * A0 + B0 * B0 - T) + (T * TI - 1) * X + P * (qg + TI * (A0 * q1 + B0 * q2)) := by grind only
    _ = (TI * X) * (P * qab) + (P * qti) * X + P * (qg + TI * (A0 * q1 + B0 * q2)) := by rw [h4, h5]
    _ = P * (qg + TI * (A0 * q1 + B0 * q2 + qab * X) + qti * X) := by grind only

private theorem int_gauss_inv_left2 (P A0 B0 T TI X Y U V G q1 q2 qg qab qti : Int)
    (h1 : U - (A0 * X - B0 * Y) = P * q1) (h2 : V - (B0 * X + A0 * Y) = P * q2)
    (h3 : G - TI * (A0 * V - B0 * U) = P * qg) (h4 : A0 * A0 + B0 * B0 - T = P * qab)
    (h5 : T * TI - 1 = P * qti) :
    G - Y = P * (qg + TI * (A0 * q2 - B0 * q1 + qab * Y) + qti * Y) := by
  have hU : U = A0 * X - B0 * Y + P * q1 := by omega
  have hV : V = B0 * X + A0 * Y + P * q2 := by omega
  have hG : G = TI * (A0 * V - B0 * U) + P * qg := by omega
  rw [hG, hU, hV]
  calc TI * (A0 * (B0 * X + A0 * Y + P * q2) - B0 * (A0 * X - B0 * Y + P * q1)) + P * qg - Y
      = (TI * Y) * (A0 * A0 + B0 * B0 - T) + (T * TI - 1) * Y + P * (qg + TI * (A0 * q2 - B0 * q1)) := by grind only
    _ = (TI * Y) * (P * qab) + (P * qti) * Y + P * (qg + TI * (A0 * q2 - B0 * q1)) := by rw [h4, h5]
    _ = P * (qg + TI * (A0 * q2 - B0 * q1 + qab * Y) + qti * Y) := by grind only

private theorem int_gauss_inv_right1 (P A0 B0 T TI U V X Y F q1 q2 qf qab qti : Int)
    (h1 : X - TI * (A0 * U + B0 * V) = P * q1) (h2 : Y - TI * (A0 * V - B0 * U) = P * q2)
    (h3 : F - (A0 * X - B0 * Y) = P * qf) (h4 : A0 * A0 + B0 * B0 - T = P * qab)
    (h5 : T * TI - 1 = P * qti) :
    F - U = P * (qf + A0 * q1 - B0 * q2 + TI * qab * U + qti * U) := by
  have hX : X = TI * (A0 * U + B0 * V) + P * q1 := by omega
  have hY : Y = TI * (A0 * V - B0 * U) + P * q2 := by omega
  have hF : F = A0 * X - B0 * Y + P * qf := by omega
  rw [hF, hX, hY]
  calc A0 * (TI * (A0 * U + B0 * V) + P * q1) - B0 * (TI * (A0 * V - B0 * U) + P * q2) + P * qf - U
      = (TI * U) * (A0 * A0 + B0 * B0 - T) + (T * TI - 1) * U + P * (qf + A0 * q1 - B0 * q2) := by grind only
    _ = (TI * U) * (P * qab) + (P * qti) * U + P * (qf + A0 * q1 - B0 * q2) := by rw [h4, h5]
    _ = P * (qf + A0 * q1 - B0 * q2 + TI * qab * U + qti * U) := by grind only

private theorem int_gauss_inv_right2 (P A0 B0 T TI U V X Y F q1 q2 qf qab qti : Int)
    (h1 : X - TI * (A0 * U + B0 * V) = P * q1) (h2 : Y - TI * (A0 * V - B0 * U) = P * q2)
    (h3 : F - (B0 * X + A0 * Y) = P * qf) (h4 : A0 * A0 + B0 * B0 - T = P * qab)
    (h5 : T * TI - 1 = P * qti) :
    F - V = P * (qf + B0 * q1 + A0 * q2 + TI * qab * V + qti * V) := by
  have hX : X = TI * (A0 * U + B0 * V) + P * q1 := by omega
  have hY : Y = TI * (A0 * V - B0 * U) + P * q2 := by omega
  have hF : F = B0 * X + A0 * Y + P * qf := by omega
  rw [hF, hX, hY]
  calc B0 * (TI * (A0 * U + B0 * V) + P * q1) + A0 * (TI * (A0 * V - B0 * U) + P * q2) + P * qf - V
      = (TI * V) * (A0 * A0 + B0 * B0 - T) + (T * TI - 1) * V + P * (qf + B0 * q1 + A0 * q2) := by grind only
    _ = (TI * V) * (P * qab) + (P * qti) * V + P * (qf + B0 * q1 + A0 * q2) := by rw [h4, h5]
    _ = P * (qf + B0 * q1 + A0 * q2 + TI * qab * V + qti * V) := by grind only

/-- Helper Case 1 for `N_4(p)`: when `∃ ι < p, (ι^2 + 1) % p = 0`, `isotropic4Count p + p = p^3 + p^2`. -/
theorem isotropic4Count_case_root {p ι : Nat} (hp : IsPrime p) (hodd : 3 ≤ p)
    (hιlt : ι < p) (hιsq : (ι * ι + 1) % p = 0) :
    isotropic4Count p + p = p ^ 3 + p ^ 2 := by
  have hp0 : 0 < p := by omega
  have hodd1 : p % 2 = 1 := odd_of_prime_ge_3 hp hodd
  have hιpos : 1 ≤ ι := by
    by_cases h0 : ι = 0
    · subst h0; simp [Nat.mod_eq_of_lt (by omega : 1 < p)] at hιsq
    · omega
  let h : Nat := (p + 1) / 2
  have h2h : 2 * h = p + 1 := by omega
  have hι_int : (p : Int) ∣ ((ι : Int) * ι + 1) := by
    have hdvd := Nat.dvd_of_mod_eq_zero hιsq
    have := (int_dvd_nat_iff p (ι * ι + 1)).mpr hdvd
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have h2h_int : (p : Int) ∣ (2 * (h : Int) - 1) := ⟨1, by omega⟩
  let f1 (a b : Nat) := (a + ι * b) % p
  let f2 (a b : Nat) := (a + (p - ι) * b) % p
  let g1 (u v : Nat) := (h * (u + v)) % p
  let g2 (u v : Nat) := (h * (p - ι) * (u + (p - v))) % p
  have hf1_int : ∀ a b, (p : Int) ∣ ((f1 a b : Int) - ((a : Int) + (ι : Int) * b)) := by
    intro a b; obtain ⟨q, hq⟩ := int_dvd_mod_sub (a + ι * b) p
    refine ⟨q, ?_⟩; dsimp only [f1]; simp only [Int.natCast_add, Int.natCast_mul] at hq; grind
  have hf2_int : ∀ a b, (p : Int) ∣ ((f2 a b : Int) - ((a : Int) - (ι : Int) * b)) := by
    intro a b; obtain ⟨q, hq⟩ := int_dvd_mod_sub (a + (p - ι) * b) p
    have hsub : ((p - ι : Nat) : Int) = (p : Int) - (ι : Int) := by omega
    simp only [Int.natCast_add, Int.natCast_mul, hsub] at hq
    refine ⟨q + (b : Int), ?_⟩; dsimp only [f2]; grind
  have hg1_int : ∀ u v, (p : Int) ∣ ((g1 u v : Int) - (h : Int) * ((u : Int) + (v : Int))) := by
    intro u v; obtain ⟨q, hq⟩ := int_dvd_mod_sub (h * (u + v)) p
    simp only [Int.natCast_add, Int.natCast_mul] at hq
    refine ⟨q, ?_⟩; dsimp only [g1]; grind
  have hg2_int : ∀ u v, v < p → (p : Int) ∣ ((g2 u v : Int) - (h : Int) * (-(ι : Int)) * ((u : Int) - (v : Int))) := by
    intro u v hv; obtain ⟨q, hq⟩ := int_dvd_mod_sub (h * (p - ι) * (u + (p - v))) p
    have hsub1 : ((p - ι : Nat) : Int) = (p : Int) - (ι : Int) := by omega
    have hsub2 : ((p - v : Nat) : Int) = (p : Int) - (v : Int) := by omega
    simp only [Int.natCast_add, Int.natCast_mul, hsub1, hsub2] at hq
    refine ⟨q + (h : Int) * ((u : Int) + (p : Int) - (v : Int)) - (h : Int) * (ι : Int), ?_⟩
    dsimp only [g2]; grind
  have hc2_eq_uv : ∀ t < p,
      sumTwoSqCount p t =
      sumNat (List.range p) (fun u =>
        sumNat (List.range p) (fun v => if (u * v) % p == t then 1 else 0)) := by
    intro t _
    unfold sumTwoSqCount
    have hprod_eq : ∀ a < p, ∀ b < p, (f1 a b * f2 a b) % p = (a * a + b * b) % p := by
      intro a _ b _
      rw [nat_mod_eq_iff_int_dvd hp0]
      obtain ⟨q1, hq1⟩ := hf1_int a b
      obtain ⟨q2, hq2⟩ := hf2_int a b
      obtain ⟨qi, hqi⟩ := hι_int
      simp only [Int.natCast_add, Int.natCast_mul]
      refine ⟨q1 * (f2 a b : Int) + q2 * ((a : Int) + (ι : Int) * b) - qi * (b : Int) * (b : Int), ?_⟩
      grind
    have hrew : sumNat (List.range p) (fun a =>
          sumNat (List.range p) (fun b => if (a * a + b * b) % p == t then 1 else 0)) =
        sumNat (List.range p) (fun a =>
          sumNat (List.range p) (fun b => if (f1 a b * f2 a b) % p == t then 1 else 0)) := by
      apply sumNat_congr; intro a ha
      apply sumNat_congr; intro b hb
      rw [hprod_eq a (List.mem_range.mp ha) b (List.mem_range.mp hb)]
    rw [hrew]
    apply sumNat_bij_pairs f1 f2 g1 g2 (fun u v => if (u * v) % p == t then 1 else 0)
    · intro a _ b _; exact Nat.mod_lt _ hp0
    · intro a _ b _; exact Nat.mod_lt _ hp0
    · intro u _ v _; exact Nat.mod_lt _ hp0
    · intro u _ v _; exact Nat.mod_lt _ hp0
    · intro a ha b hb
      obtain ⟨q1, hq1⟩ := hf1_int a b; obtain ⟨q2, hq2⟩ := hf2_int a b
      obtain ⟨qh, hqh⟩ := h2h_int; obtain ⟨qi, hqi⟩ := hι_int
      constructor
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) ha
        obtain ⟨qg, hqg⟩ := hg1_int (f1 a b) (f2 a b)
        exact ⟨qg + (h : Int) * (q1 + q2) + qh * (a : Int),
          int_root_inv_left1 (p : Int) (h : Int) (ι : Int) (a : Int) (b : Int) (f1 a b : Int) (f2 a b : Int)
            (g1 (f1 a b) (f2 a b) : Int) q1 q2 qg qh hq1 hq2 hqg hqh⟩
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hb
        obtain ⟨qg, hqg⟩ := hg2_int (f1 a b) (f2 a b) (Nat.mod_lt _ hp0)
        exact ⟨qg - (h : Int) * (ι : Int) * (q1 - q2) - 2 * (h : Int) * qi * (b : Int) + qh * (b : Int),
          int_root_inv_left2 (p : Int) (h : Int) (ι : Int) (a : Int) (b : Int) (f1 a b : Int) (f2 a b : Int)
            (g2 (f1 a b) (f2 a b) : Int) q1 q2 qg qh qi hq1 hq2 hqg hqh hqi⟩
    · intro u hu v hv
      obtain ⟨q1, hq1⟩ := hg1_int u v; obtain ⟨q2, hq2⟩ := hg2_int u v hv
      obtain ⟨qh, hqh⟩ := h2h_int; obtain ⟨qi, hqi⟩ := hι_int
      constructor
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hu
        obtain ⟨qf, hqf⟩ := hf1_int (g1 u v) (g2 u v)
        exact ⟨qf + q1 + (ι : Int) * q2 - (h : Int) * qi * ((u : Int) - (v : Int)) + qh * (u : Int),
          int_root_inv_right1 (p : Int) (h : Int) (ι : Int) (u : Int) (v : Int) (g1 u v : Int) (g2 u v : Int)
            (f1 (g1 u v) (g2 u v) : Int) q1 q2 qf qh qi hq1 hq2 hqf hqh hqi⟩
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hv
        obtain ⟨qf, hqf⟩ := hf2_int (g1 u v) (g2 u v)
        exact ⟨qf + q1 - (ι : Int) * q2 + (h : Int) * qi * ((u : Int) - (v : Int)) + qh * (v : Int),
          int_root_inv_right2 (p : Int) (h : Int) (ι : Int) (u : Int) (v : Int) (g1 u v : Int) (g2 u v : Int)
            (f2 (g1 u v) (g2 u v) : Int) q1 q2 qf qh qi hq1 hq2 hqf hqh hqi⟩
  have hc0 : sumTwoSqCount p 0 = 2 * p - 1 := by
    rw [hc2_eq_uv 0 hp0]
    cases hp_eq : p with
    | zero => omega
    | succ k =>
      rw [range_succ_cons, sumNat_cons, sumNat_map]
      have h0_row : sumNat (0 :: (List.range k).map (fun i => i + 1)) (fun v => if (0 * v) % (k + 1) == 0 then 1 else 0) = k + 1 := by
        rw [← range_succ_cons, sumNat_congr _ _ (fun _ => 1) (fun v _ => by simp), sumNat_const, List.length_range, Nat.mul_one]
      have hnz_row : ∀ i ∈ List.range k,
          sumNat (0 :: (List.range k).map (fun j => j + 1)) (fun v => if ((i + 1) * v) % (k + 1) == 0 then 1 else 0) = 1 := by
        intro i hi
        have hilt : i < k := List.mem_range.mp hi
        rw [← range_succ_cons]
        have hlin := sumNat_linear_zero_mod_prime (by rw [← hp_eq]; exact hp) (by omega : 1 ≤ i + 1) (by omega : i + 1 < k + 1) 0
        simpa using hlin
      rw [h0_row, sumNat_congr _ _ (fun _ => 1) hnz_row, sumNat_const, List.length_range, Nat.mul_one]
      omega
  have hct : ∀ t, 1 ≤ t → t < p → sumTwoSqCount p t = p - 1 := by
    intro t ht1 htlt
    rw [hc2_eq_uv t htlt]
    cases hp_eq : p with
    | zero => omega
    | succ k =>
      rw [range_succ_cons, sumNat_cons, sumNat_map]
      have h0_row : sumNat (0 :: (List.range k).map (fun j => j + 1)) (fun v => if (0 * v) % (k + 1) == t then 1 else 0) = 0 := by
        rw [← range_succ_cons, sumNat_congr _ _ (fun _ => 0) (fun v _ => by
          have hne : (0 == t) = false := beq_false_of_ne (by omega)
          simp [hne]), sumNat_zero]
      have hnz_row : ∀ i ∈ List.range k,
          sumNat (0 :: (List.range k).map (fun j => j + 1)) (fun v => if ((i + 1) * v) % (k + 1) == t then 1 else 0) = 1 := by
        intro i hi
        have hilt : i < k := List.mem_range.mp hi
        rw [← range_succ_cons]
        have hrew : sumNat (List.range (k + 1)) (fun v => if ((i + 1) * v) % (k + 1) == t then 1 else 0) =
            sumNat (List.range (k + 1)) (fun v => if ((i + 1) * v + (k + 1 - t)) % (k + 1) == 0 then 1 else 0) := by
          apply sumNat_congr; intro v _
          have hiff : ((i + 1) * v) % (k + 1) = t ↔ ((i + 1) * v + (k + 1 - t)) % (k + 1) = 0 := by
            have hm : ((i + 1) * v + (k + 1 - t)) % (k + 1) = (((i + 1) * v) % (k + 1) + (k + 1 - t)) % (k + 1) := by
              rw [Nat.add_mod (((i + 1) * v) % (k + 1)), Nat.mod_mod, ← Nat.add_mod]
            rw [hm]
            have hrlt : ((i + 1) * v) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
            constructor
            · intro heq; rw [heq]; have : t + (k + 1 - t) = k + 1 := by omega
              rw [this, Nat.mod_self]
            · intro h0
              by_cases hlt : ((i + 1) * v) % (k + 1) + (k + 1 - t) < k + 1
              · rw [Nat.mod_eq_of_lt hlt] at h0; omega
              · have hge : ((i + 1) * v) % (k + 1) + (k + 1 - t) = (((i + 1) * v) % (k + 1) + (k + 1 - t) - (k + 1)) + (k + 1) := by omega
                rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
          rw [beq_eq_beq_of_iff hiff]
        rw [hrew]
        exact sumNat_linear_zero_mod_prime (by rw [← hp_eq]; exact hp) (by omega) (by omega) (k + 1 - t)
      rw [h0_row, Nat.zero_add, sumNat_congr _ _ (fun _ => 1) hnz_row, sumNat_const, List.length_range, Nat.mul_one]
      omega
  rw [isotropic4Count_eq_sum_two_sq hp0]
  cases hp_eq : p with
  | zero => omega
  | succ k =>
    rw [range_succ_cons, sumNat_cons, sumNat_map]
    have h00 : (k + 1 - 0) % (k + 1) = 0 := by simp
    rw [h00, ← hp_eq, hc0]
    have hrest : sumNat (List.range k) (fun i =>
        sumTwoSqCount p (i + 1) * sumTwoSqCount p ((p - (i + 1)) % p)) = k * (k * k) := by
      rw [sumNat_congr _ _ (fun _ => k * k) (fun i hi => by
        have hilt : i < k := List.mem_range.mp hi
        have hpt : (p - (i + 1)) % p = p - (i + 1) := Nat.mod_eq_of_lt (by omega)
        rw [hpt, hct (i + 1) (by omega) (by omega), hct (p - (i + 1)) (by omega) (by omega)]
        have : p - 1 = k := by omega
        rw [this]),
        sumNat_const, List.length_range]
    rw [hrest]
    have h2p : 2 * p - 1 = 2 * k + 1 := by omega
    rw [h2p, hp_eq]
    simp [Nat.pow_succ, Nat.pow_zero]; grind

/-- Helper Case 2 for `N_4(p)`: when `¬ ∃ ι < p, (ι^2 + 1) % p = 0`, `isotropic4Count p + p = p^3 + p^2`. -/
theorem isotropic4Count_case_noroot {p : Nat} (hp : IsPrime p) (hodd : 3 ≤ p)
    (hnoroot : ¬ ∃ ι < p, (ι * ι + 1) % p = 0) :
    isotropic4Count p + p = p ^ 3 + p ^ 2 := by
  have hp0 : 0 < p := by omega
  have hodd1 : p % 2 = 1 := odd_of_prime_ge_3 hp hodd
  have hc0 : sumTwoSqCount p 0 = 1 := by
    unfold sumTwoSqCount
    have honly : ∀ a < p, ∀ b < p, ((a * a + b * b) % p == 0) = (a == 0 && b == 0) := by
      intro a ha b hb
      by_cases hab0 : a = 0 ∧ b = 0
      · rw [hab0.1, hab0.2]; simp
      · have hne : (a == 0 && b == 0) = false := by
          by_cases ha0 : a = 0
          · have hb0 : b ≠ 0 := fun h => hab0 ⟨ha0, h⟩
            simp [ha0, beq_false_of_ne hb0]
          · simp [beq_false_of_ne ha0]
        rw [hne]
        have hmod_ne : (a * a + b * b) % p ≠ 0 := by
          intro h0
          by_cases hb0 : b = 0
          · subst hb0
            simp only [Nat.mul_zero, Nat.add_zero] at h0
            have ha_dvd : p ∣ a := by
              cases (prime_dvd_mul_iff hp).mp (Nat.dvd_of_mod_eq_zero h0) with
              | inl h => exact h | inr h => exact h
            have ha0 : a = 0 := by
              by_cases h : a = 0
              · exact h
              · have := Nat.le_of_dvd (by omega) ha_dvd; omega
            exact hab0 ⟨ha0, rfl⟩
          · obtain ⟨bi, hbilt, hbi⟩ := exists_mod_inv hp (by omega : 1 ≤ b) hb
            let ι := (a * bi) % p
            have hιlt : ι < p := Nat.mod_lt _ hp0
            have hιsq : (ι * ι + 1) % p = 0 := by
              have hdvd_b2 : (p : Int) ∣ (((b * b) * (ι * ι + 1) : Nat) : Int) := by
                have hbi_int : (p : Int) ∣ ((b : Int) * bi - 1) := by
                  have h := (nat_mod_eq_iff_int_dvd hp0).mp (hbi.trans (Nat.mod_eq_of_lt (by omega : 1 < p)).symm)
                  simpa [Int.natCast_mul] using h
                obtain ⟨qι, hqι⟩ := int_dvd_mod_sub (a * bi) p
                have hab_int : (p : Int) ∣ ((a : Int) * a + (b : Int) * b) := by
                  have := (int_dvd_nat_iff p (a * a + b * b)).mpr (Nat.dvd_of_mod_eq_zero h0)
                  simpa [Int.natCast_add, Int.natCast_mul] using this
                obtain ⟨qb, hqb⟩ := hbi_int; obtain ⟨qab, hqab⟩ := hab_int
                simp only [Int.natCast_mul] at hqι
                simp only [Int.natCast_add, Int.natCast_mul]
                refine ⟨(b : Int) * b * qι * ((ι : Int) + (a : Int) * bi) + (a : Int) * a * qb * ((b : Int) * bi + 1) + qab, ?_⟩
                dsimp only [ι]; grind
              have hdvd_nat := (int_dvd_nat_iff p _).mp hdvd_b2
              have hnb : ¬ (p ∣ b) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
              cases (prime_dvd_mul_iff hp).mp hdvd_nat with
              | inl hb2 =>
                cases (prime_dvd_mul_iff hp).mp hb2 with
                | inl h => exact absurd h hnb | inr h => exact absurd h hnb
              | inr hres => exact Nat.mod_eq_zero_of_dvd hres
            exact hnoroot ⟨ι, hιlt, hιsq⟩
        exact beq_false_of_ne hmod_ne
    rw [sumNat_congr _ _ _ (fun a ha => sumNat_congr _ _ _ (fun b hb => by
      rw [honly a (List.mem_range.mp ha) b (List.mem_range.mp hb)]))]
    cases hp_eq : p with
    | zero => omega
    | succ k =>
      rw [range_succ_cons, sumNat_cons, sumNat_map]
      have h0r : sumNat (0 :: (List.range k).map (fun j => j + 1)) (fun b => if (0 == 0 && b == 0) then 1 else 0) = 1 := by
        rw [sumNat_cons, sumNat_map]
        have hrest : sumNat (List.range k) (fun j => if ((0 : Nat) == 0 && j + 1 == 0) then 1 else 0) = 0 := by
          rw [sumNat_congr _ _ (fun _ => 0) (fun j _ => by simp), sumNat_zero]
        rw [hrest]; simp
      have hnr : sumNat (List.range k) (fun i =>
          sumNat (0 :: (List.range k).map (fun j => j + 1)) (fun b => if (i + 1 == 0 && b == 0) then 1 else 0)) = 0 := by
        rw [sumNat_congr _ _ (fun _ => 0) (fun i _ => by
          rw [sumNat_congr _ _ (fun _ => 0) (fun b _ => by simp), sumNat_zero]), sumNat_zero]
      rw [h0r, hnr]
  have hex_rep : ∀ t, 1 ≤ t → t < p → ∃ a0 < p, ∃ b0 < p, (a0 * a0 + b0 * b0) % p = t := by
    intro t ht1 htlt
    let m := (p + 1) / 2
    have h2m : 2 * m = p + 1 := by omega
    have hmp : m < p := by omega
    let L1 := (List.range m).map (fun a => (a * a) % p)
    let L2 := (List.range m).map (fun b => (t + (p - (b * b) % p)) % p)
    have hsq_inj : ∀ x < m, ∀ y < m, (x * x) % p = (y * y) % p → x = y := by
      intro x hx y hy heq
      have hdvd := (nat_mod_eq_iff_int_dvd hp0).mp heq
      have hfac : ((x * x : Nat) : Int) - ((y * y : Nat) : Int) =
          ((x + y : Nat) : Int) * ((x : Int) - (y : Int)) := by
        simp only [Int.natCast_add, Int.natCast_mul]; grind
      rw [hfac] at hdvd
      by_cases hxy : y ≤ x
      · have hdnat : p ∣ (x + y) * (x - y) := by
          apply (int_dvd_nat_iff p _).mp
          have hsub : ((x - y : Nat) : Int) = (x : Int) - (y : Int) := by omega
          have : (((x + y) * (x - y) : Nat) : Int) = ((x + y : Nat) : Int) * ((x : Int) - (y : Int)) := by
            rw [Int.natCast_mul, hsub]
          rw [this]; exact hdvd
        cases (prime_dvd_mul_iff hp).mp hdnat with
        | inl hsum =>
          by_cases hs0 : x + y = 0
          · omega
          · have := Nat.le_of_dvd (by omega) hsum; omega
        | inr hdif =>
          by_cases hd0 : x - y = 0
          · omega
          · have := Nat.le_of_dvd (by omega) hdif; omega
      · have hdnat : p ∣ (x + y) * (y - x) := by
          apply (int_dvd_nat_iff p _).mp
          obtain ⟨q, hq⟩ := hdvd
          have hsub : ((y - x : Nat) : Int) = (y : Int) - (x : Int) := by omega
          have hcast : (((x + y) * (y - x) : Nat) : Int) = -(((x + y : Nat) : Int) * ((x : Int) - (y : Int))) := by
            rw [Int.natCast_mul, hsub]; grind
          refine ⟨-q, ?_⟩; rw [hcast]; grind
        cases (prime_dvd_mul_iff hp).mp hdnat with
        | inl hsum =>
          by_cases hs0 : x + y = 0
          · omega
          · have := Nat.le_of_dvd (by omega) hsum; omega
        | inr hdif =>
          by_cases hd0 : y - x = 0
          · omega
          · have := Nat.le_of_dvd (by omega) hdif; omega
    have hnd1 : L1.Nodup := nodup_map_of_inj_on (List.range m) (fun a => (a * a) % p) List.nodup_range (fun x hx y hy heq =>
      hsq_inj x (List.mem_range.mp hx) y (List.mem_range.mp hy) heq)
    have hnd2 : L2.Nodup := nodup_map_of_inj_on (List.range m) (fun b => (t + (p - (b * b) % p)) % p) List.nodup_range (fun x hx y hy heq => by
      have hdvd := (nat_mod_eq_iff_int_dvd hp0).mp heq
      have hsq : (x * x) % p = (y * y) % p := by
        have hlt1 : (x * x) % p < p := Nat.mod_lt _ hp0
        have hlt2 : (y * y) % p < p := Nat.mod_lt _ hp0
        apply eq_of_lt_of_int_dvd hp0 hlt1 hlt2
        obtain ⟨q, hq⟩ := hdvd
        have hsub : ((t + (p - x * x % p) : Nat) : Int) - ((t + (p - y * y % p) : Nat) : Int) =
            ((y * y % p : Nat) : Int) - ((x * x % p : Nat) : Int) := by omega
        rw [hsub] at hq
        refine ⟨-q, ?_⟩
        rw [Int.mul_neg]; omega
      exact hsq_inj x (List.mem_range.mp hx) y (List.mem_range.mp hy) hsq)
    by_cases hhit : ∃ r, r ∈ L1 ∧ r ∈ L2
    · obtain ⟨r, hr1, hr2⟩ := hhit
      obtain ⟨a0, ha0m, ha0r⟩ := List.mem_map.mp hr1
      obtain ⟨b0, hb0m, hb0r⟩ := List.mem_map.mp hr2
      have ha0 : a0 < p := by have := List.mem_range.mp ha0m; omega
      have hb0 : b0 < p := by have := List.mem_range.mp hb0m; omega
      refine ⟨a0, ha0, b0, hb0, ?_⟩
      have heq : (a0 * a0) % p = (t + (p - (b0 * b0) % p)) % p := ha0r.trans hb0r.symm
      obtain ⟨q, hq⟩ := (nat_mod_eq_iff_int_dvd hp0).mp heq
      obtain ⟨qb, hqb⟩ := int_dvd_mod_sub (b0 * b0) p
      rw [← Nat.mod_eq_of_lt htlt, nat_mod_eq_iff_int_dvd hp0]
      have h2 : (b0 * b0) % p < p := Nat.mod_lt _ hp0
      have hcast : ((t + (p - (b0 * b0) % p) : Nat) : Int) = (t : Int) + (p : Int) - (((b0 * b0) % p : Nat) : Int) := by omega
      refine ⟨q + 1 - qb, ?_⟩
      have hmul : (p : Int) * (q + 1 - qb) = (p : Int) * q + (p : Int) - (p : Int) * qb := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      rw [Int.natCast_add, hmul]; omega
    · exfalso
      have hnd12 : (L1 ++ L2).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd1, hnd2, fun x hx1 y hy2 heq => hhit ⟨x, hx1, heq ▸ hy2⟩⟩
      have hsub12 : ∀ r, r ∈ L1 ++ L2 → r ∈ List.range p := by
        intro r hr
        rw [List.mem_range]
        cases List.mem_append.mp hr with
        | inl h1 => obtain ⟨a, _, ha⟩ := List.mem_map.mp h1; rw [← ha]; exact Nat.mod_lt _ hp0
        | inr h2 => obtain ⟨b, _, hb⟩ := List.mem_map.mp h2; rw [← hb]; exact Nat.mod_lt _ hp0
      have hlen := nodup_length_le_of_subset (L1 ++ L2) (List.range p) hnd12 hsub12
      simp only [List.length_append, List.length_map, List.length_range, L1, L2] at hlen
      omega
  have hc_const : ∀ t, 1 ≤ t → t < p → sumTwoSqCount p t = sumTwoSqCount p 1 := by
    intro t ht1 htlt
    obtain ⟨a0, ha0, b0, hb0, hab0⟩ := hex_rep t ht1 htlt
    obtain ⟨ti, htilt, hti⟩ := exists_mod_inv hp ht1 htlt
    have hab_int : (p : Int) ∣ ((a0 : Int) * a0 + (b0 : Int) * b0 - (t : Int)) := by
      have h := (nat_mod_eq_iff_int_dvd hp0).mp (hab0.trans (Nat.mod_eq_of_lt htlt).symm)
      simpa [Int.natCast_add, Int.natCast_mul] using h
    have hti_int : (p : Int) ∣ ((t : Int) * ti - 1) := by
      have h := (nat_mod_eq_iff_int_dvd hp0).mp (hti.trans (Nat.mod_eq_of_lt (by omega : 1 < p)).symm)
      simpa [Int.natCast_mul] using h
    let f1 (x y : Nat) := (a0 * x + (p - (b0 * y) % p)) % p
    let f2 (x y : Nat) := (b0 * x + a0 * y) % p
    let g1 (u v : Nat) := (ti * (a0 * u + b0 * v)) % p
    let g2 (u v : Nat) := (ti * (a0 * v + (p - (b0 * u) % p))) % p
    have hf1_int : ∀ x y, (p : Int) ∣ ((f1 x y : Int) - ((a0 : Int) * x - (b0 : Int) * y)) := by
      intro x y
      obtain ⟨q, hq⟩ := int_dvd_mod_sub (a0 * x + (p - (b0 * y) % p)) p
      obtain ⟨qby, hqby⟩ := int_dvd_mod_sub (b0 * y) p
      have hby : (b0 * y) % p < p := Nat.mod_lt _ hp0
      have hsub : ((p - (b0 * y) % p : Nat) : Int) = (p : Int) - (((b0 * y) % p : Nat) : Int) := by omega
      simp only [Int.natCast_add, Int.natCast_mul, hsub] at hq
      simp only [Int.natCast_mul] at hqby
      refine ⟨q + 1 - qby, ?_⟩; dsimp only [f1]; grind
    have hf2_int : ∀ x y, (p : Int) ∣ ((f2 x y : Int) - ((b0 : Int) * x + (a0 : Int) * y)) := by
      intro x y; obtain ⟨q, hq⟩ := int_dvd_mod_sub (b0 * x + a0 * y) p
      simp only [Int.natCast_add, Int.natCast_mul] at hq
      refine ⟨q, ?_⟩; dsimp only [f2]; grind
    have hg1_int : ∀ u v, (p : Int) ∣ ((g1 u v : Int) - (ti : Int) * ((a0 : Int) * u + (b0 : Int) * v)) := by
      intro u v; obtain ⟨q, hq⟩ := int_dvd_mod_sub (ti * (a0 * u + b0 * v)) p
      simp only [Int.natCast_add, Int.natCast_mul] at hq
      refine ⟨q, ?_⟩; dsimp only [g1]; grind
    have hg2_int : ∀ u v, (p : Int) ∣ ((g2 u v : Int) - (ti : Int) * ((a0 : Int) * v - (b0 : Int) * u)) := by
      intro u v
      obtain ⟨q, hq⟩ := int_dvd_mod_sub (ti * (a0 * v + (p - (b0 * u) % p))) p
      obtain ⟨qbu, hqbu⟩ := int_dvd_mod_sub (b0 * u) p
      have hbu : (b0 * u) % p < p := Nat.mod_lt _ hp0
      have hsub : ((p - (b0 * u) % p : Nat) : Int) = (p : Int) - (((b0 * u) % p : Nat) : Int) := by omega
      simp only [Int.natCast_add, Int.natCast_mul, hsub] at hq
      simp only [Int.natCast_mul] at hqbu
      refine ⟨q + (ti : Int) * (1 - qbu), ?_⟩; dsimp only [g2]; grind
    have hnorm : ∀ x < p, ∀ y < p,
        ((f1 x y * f1 x y + f2 x y * f2 x y) % p == t) = ((x * x + y * y) % p == 1) := by
      intro x _ y _
      obtain ⟨q1, hq1⟩ := hf1_int x y; obtain ⟨q2, hq2⟩ := hf2_int x y
      obtain ⟨qab, hqab⟩ := hab_int; obtain ⟨qti, hqti⟩ := hti_int
      have hiff : (f1 x y * f1 x y + f2 x y * f2 x y) % p = t ↔ (x * x + y * y) % p = 1 := by
        rw [← Nat.mod_eq_of_lt htlt, nat_mod_eq_iff_int_dvd hp0,
            ← Nat.mod_eq_of_lt (by omega : 1 < p), nat_mod_eq_iff_int_dvd hp0]
        let K : Int := q1 * ((f1 x y : Int) + (a0 : Int) * x - (b0 : Int) * y) +
                       q2 * ((f2 x y : Int) + (b0 : Int) * x + (a0 : Int) * y) +
                       qab * ((x : Int) * x + (y : Int) * y)
        have hbf : ((f1 x y * f1 x y + f2 x y * f2 x y : Nat) : Int) - (t : Int) =
            (t : Int) * (((x * x + y * y : Nat) : Int) - 1) + (p : Int) * K := by
          dsimp only [K]; simp only [Int.natCast_add, Int.natCast_mul]; grind
        rw [hbf]
        constructor
        · intro ⟨q, hq⟩
          refine ⟨(ti : Int) * (q - K) - qti * (((x * x + y * y : Nat) : Int) - 1), ?_⟩; grind
        · intro ⟨q, hq⟩
          refine ⟨(t : Int) * q + K, ?_⟩; grind
      exact beq_eq_beq_of_iff hiff
    unfold sumTwoSqCount
    rw [← sumNat_bij_pairs f1 f2 g1 g2 (fun u v => if (u * u + v * v) % p == t then 1 else 0)]
    · apply sumNat_congr; intro x hx
      apply sumNat_congr; intro y hy
      rw [hnorm x (List.mem_range.mp hx) y (List.mem_range.mp hy)]
    · intro x _ y _; exact Nat.mod_lt _ hp0
    · intro x _ y _; exact Nat.mod_lt _ hp0
    · intro u _ v _; exact Nat.mod_lt _ hp0
    · intro u _ v _; exact Nat.mod_lt _ hp0
    · intro x hx y hy
      obtain ⟨q1, hq1⟩ := hf1_int x y; obtain ⟨q2, hq2⟩ := hf2_int x y
      obtain ⟨qab, hqab⟩ := hab_int; obtain ⟨qti, hqti⟩ := hti_int
      constructor
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hx
        obtain ⟨qg, hqg⟩ := hg1_int (f1 x y) (f2 x y)
        exact ⟨qg + (ti : Int) * ((a0 : Int) * q1 + (b0 : Int) * q2 + qab * (x : Int)) + qti * (x : Int),
          int_gauss_inv_left1 (p : Int) (a0 : Int) (b0 : Int) (t : Int) (ti : Int) (x : Int) (y : Int)
            (f1 x y : Int) (f2 x y : Int) (g1 (f1 x y) (f2 x y) : Int) q1 q2 qg qab qti hq1 hq2 hqg hqab hqti⟩
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hy
        obtain ⟨qg, hqg⟩ := hg2_int (f1 x y) (f2 x y)
        exact ⟨qg + (ti : Int) * ((a0 : Int) * q2 - (b0 : Int) * q1 + qab * (y : Int)) + qti * (y : Int),
          int_gauss_inv_left2 (p : Int) (a0 : Int) (b0 : Int) (t : Int) (ti : Int) (x : Int) (y : Int)
            (f1 x y : Int) (f2 x y : Int) (g2 (f1 x y) (f2 x y) : Int) q1 q2 qg qab qti hq1 hq2 hqg hqab hqti⟩
    · intro u hu v hv
      obtain ⟨q1, hq1⟩ := hg1_int u v; obtain ⟨q2, hq2⟩ := hg2_int u v
      obtain ⟨qab, hqab⟩ := hab_int; obtain ⟨qti, hqti⟩ := hti_int
      constructor
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hu
        obtain ⟨qf, hqf⟩ := hf1_int (g1 u v) (g2 u v)
        exact ⟨qf + (a0 : Int) * q1 - (b0 : Int) * q2 + (ti : Int) * qab * (u : Int) + qti * (u : Int),
          int_gauss_inv_right1 (p : Int) (a0 : Int) (b0 : Int) (t : Int) (ti : Int) (u : Int) (v : Int)
            (g1 u v : Int) (g2 u v : Int) (f1 (g1 u v) (g2 u v) : Int) q1 q2 qf qab qti hq1 hq2 hqf hqab hqti⟩
      · apply eq_of_lt_of_int_dvd hp0 (Nat.mod_lt _ hp0) hv
        obtain ⟨qf, hqf⟩ := hf2_int (g1 u v) (g2 u v)
        exact ⟨qf + (b0 : Int) * q1 + (a0 : Int) * q2 + (ti : Int) * qab * (v : Int) + qti * (v : Int),
          int_gauss_inv_right2 (p : Int) (a0 : Int) (b0 : Int) (t : Int) (ti : Int) (u : Int) (v : Int)
            (g1 u v : Int) (g2 u v : Int) (f2 (g1 u v) (g2 u v) : Int) q1 q2 qf qab qti hq1 hq2 hqf hqab hqti⟩
  have hc1 : sumTwoSqCount p 1 = p + 1 := by
    have htot := sumTwoSqCount_sum_all hp0
    cases hp_eq : p with
    | zero => omega
    | succ k =>
      have htot' : sumNat (List.range (k + 1)) (fun t => sumTwoSqCount p t) = p * p := by
        rw [← hp_eq]; exact htot
      rw [range_succ_cons, sumNat_cons, sumNat_map, hc0] at htot'
      have hrest : sumNat (List.range k) (fun i => sumTwoSqCount p (i + 1)) = k * sumTwoSqCount p 1 := by
        rw [sumNat_congr _ _ (fun _ => sumTwoSqCount p 1) (fun i hi =>
          hc_const (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)),
          sumNat_const, List.length_range]
      rw [hrest] at htot'
      have hfac : k * sumTwoSqCount p 1 = k * (p + 1) := by rw [hp_eq] at htot' ⊢; grind
      have hkpos : 0 < k := by omega
      rw [← hp_eq]
      exact Nat.eq_of_mul_eq_mul_left hkpos hfac
  rw [isotropic4Count_eq_sum_two_sq hp0]
  cases hp_eq : p with
  | zero => omega
  | succ k =>
    rw [range_succ_cons, sumNat_cons, sumNat_map]
    have h00 : (k + 1 - 0) % (k + 1) = 0 := by simp
    rw [h00, ← hp_eq, hc0]
    have hrest : sumNat (List.range k) (fun i =>
        sumTwoSqCount p (i + 1) * sumTwoSqCount p ((p - (i + 1)) % p)) = k * ((p + 1) * (p + 1)) := by
      rw [sumNat_congr _ _ (fun _ => (p + 1) * (p + 1)) (fun i hi => by
        have hilt : i < k := List.mem_range.mp hi
        have hpt : (p - (i + 1)) % p = p - (i + 1) := Nat.mod_eq_of_lt (by omega)
        rw [hpt, hc_const (i + 1) (by omega) (by omega), hc_const (p - (i + 1)) (by omega) (by omega), hc1]),
        sumNat_const, List.length_range]
    rw [hrest, hp_eq]
    simp [Nat.pow_succ, Nat.pow_zero]; grind

/-- **Theorem 5.9 (Exact All-Odd-Prime 3-AP Count on Hiep Han's Discrete Knapp Paraboloid `Λ_p ⊂ F_p^5`):**
    For EVERY odd prime `p` (`IsPrime p ∧ 3 ≤ p`):
    1. `isotropic4Count p + p = p ^ 3 + p ^ 2` (exact `N_4(p) = p^3 + p^2 - p`, independent of `p mod 4`!), AND
    2. `knappAP3Count p + p ^ 5 = p ^ 7 + p ^ 6` (exact `#3AP(Λ_p) = p^4 (p^3 + p^2 - p)`!). -/
theorem knapp_paraboloid_ap3_all_primes (p : Nat) (hp : IsPrime p) (hodd : 3 ≤ p) :
    isotropic4Count p + p = p ^ 3 + p ^ 2 ∧
    knappAP3Count p + p ^ 5 = p ^ 7 + p ^ 6 := by
  have hp0 : 0 < p := by omega
  have h2notdvd : ¬ (p ∣ 2) := by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hiso : isotropic4Count p + p = p ^ 3 + p ^ 2 := by
    cases Classical.em (∃ ι < p, (ι * ι + 1) % p = 0) with
    | inl hroot =>
      obtain ⟨ι, hιlt, hιsq⟩ := hroot
      exact isotropic4Count_case_root hp hodd hιlt hιsq
    | inr hnoroot =>
      exact isotropic4Count_case_noroot hp hodd hnoroot
  have hap3 : knappAP3Count p = p ^ 4 * isotropic4Count p := by
    unfold knappAP3Count isotropic4Count
    have hinner : ∀ x ∈ vec4List p,
        sumNat (vec4List p) (fun d =>
          let x1 := ((x.1 + d.1) % p, (x.2.1 + d.2.1) % p, (x.2.2.1 + d.2.2.1) % p, (x.2.2.2 + d.2.2.2) % p)
          let x2 := ((x.1 + 2 * d.1) % p, (x.2.1 + 2 * d.2.1) % p, (x.2.2.1 + 2 * d.2.2.1) % p, (x.2.2.2 + 2 * d.2.2.2) % p)
          if (Q4 p x + Q4 p x2) % p == (2 * Q4 p x1) % p then 1 else 0) =
        sumNat (vec4List p) (fun d => if Q4 p d == 0 then 1 else 0) := by
      intro x _
      apply sumNat_congr
      intro d _
      let x1 := ((x.1 + d.1) % p, (x.2.1 + d.2.1) % p, (x.2.2.1 + d.2.2.1) % p, (x.2.2.2 + d.2.2.2) % p)
      let x2 := ((x.1 + 2 * d.1) % p, (x.2.1 + 2 * d.2.1) % p, (x.2.2.1 + 2 * d.2.2.1) % p, (x.2.2.2 + 2 * d.2.2.2) % p)
      have hcoord : ∀ (xi di : Nat),
          let y1 := (xi + di) % p
          let y2 := (xi + 2 * di) % p
          (p : Int) ∣ ((xi : Int) * xi + (y2 : Int) * y2 - 2 * ((y1 : Int) * y1) - 2 * ((di : Int) * di)) := by
        intro xi di y1 y2
        obtain ⟨q1, hq1⟩ := int_dvd_mod_sub (xi + di) p
        obtain ⟨q2, hq2⟩ := int_dvd_mod_sub (xi + 2 * di) p
        simp only [Int.natCast_add, Int.natCast_mul] at hq1 hq2
        refine ⟨q2 * ((y2 : Int) + (xi : Int) + 2 * (di : Int)) - 2 * q1 * ((y1 : Int) + (xi : Int) + (di : Int)), ?_⟩
        dsimp only [y1, y2]; grind
      obtain ⟨k1, hk1⟩ := hcoord x.1 d.1
      obtain ⟨k2, hk2⟩ := hcoord x.2.1 d.2.1
      obtain ⟨k3, hk3⟩ := hcoord x.2.2.1 d.2.2.1
      obtain ⟨k4, hk4⟩ := hcoord x.2.2.2 d.2.2.2
      let A := x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 + x.2.2.2 * x.2.2.2
      let B := x2.1 * x2.1 + x2.2.1 * x2.2.1 + x2.2.2.1 * x2.2.2.1 + x2.2.2.2 * x2.2.2.2
      let C := x1.1 * x1.1 + x1.2.1 * x1.2.1 + x1.2.2.1 * x1.2.2.1 + x1.2.2.2 * x1.2.2.2
      let D := d.1 * d.1 + d.2.1 * d.2.1 + d.2.2.1 * d.2.2.1 + d.2.2.2 * d.2.2.2
      have hLHS : (Q4 p x + Q4 p x2) % p = (A + B) % p := by
        dsimp only [Q4, A, B]; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hRHS : (2 * Q4 p x1) % p = (2 * C) % p := by
        dsimp only [Q4, C]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hQ4d : Q4 p d = D % p := rfl
      have hiff : (A + B) % p = (2 * C) % p ↔ D % p = 0 := by
        rw [nat_mod_eq_iff_int_dvd hp0]
        have htot : ((A + B : Nat) : Int) - ((2 * C : Nat) : Int) =
            ((2 * D : Nat) : Int) + (p : Int) * (k1 + k2 + k3 + k4) := by
          dsimp only [A, B, C, D]; simp only [Int.natCast_add, Int.natCast_mul]; grind
        rw [htot]
        have hdvd_iff : (p : Int) ∣ (((2 * D : Nat) : Int) + (p : Int) * (k1 + k2 + k3 + k4)) ↔
            (p : Int) ∣ ((2 * D : Nat) : Int) := by
          constructor
          · intro ⟨q, hq⟩; exact ⟨q - (k1 + k2 + k3 + k4), by grind⟩
          · intro ⟨q, hq⟩; exact ⟨q + (k1 + k2 + k3 + k4), by grind⟩
        rw [hdvd_iff, int_dvd_nat_iff, prime_dvd_mul_iff hp]
        constructor
        · intro h
          cases h with
          | inl h2 => exact absurd h2 h2notdvd
          | inr hd => exact Nat.mod_eq_zero_of_dvd hd
        · intro h; exact Or.inr (Nat.dvd_of_mod_eq_zero h)
      dsimp only [x1, x2] at hLHS hRHS ⊢
      rw [hLHS, hRHS, hQ4d, beq_eq_beq_of_iff hiff]
    rw [sumNat_congr _ _ _ hinner, sumNat_const, knapp_paraboloid_card_all_primes]
  refine ⟨hiso, ?_⟩
  rw [hap3]
  have h1 : p ^ 4 * (isotropic4Count p + p) = p ^ 4 * (p ^ 3 + p ^ 2) := congrArg (p ^ 4 * ·) hiso
  rw [Nat.mul_add, Nat.mul_add, ← Nat.pow_add, ← Nat.pow_add] at h1
  have h5 : p ^ 4 * p = p ^ 5 := by simp [Nat.pow_succ]
  rw [h5] at h1
  exact h1

/-- **Theorem 5.10 (Pure-Kernel Concrete Certifications of `N_4(p)` at `p = 3` (`33`) and `p = 5` (`145`)):**
    Certifies via pure kernel reduction (`decide`, ZERO `native_decide`) via `isotropic4Count_eq_sum_two_sq`
    that `isotropic4Count 3 = 33 = 3^3 + 3^2 - 3` and `isotropic4Count 5 = 145 = 5^3 + 5^2 - 5`! -/
theorem knapp_isotropic4_concrete_p3_p5 :
    isotropic4Count 3 = 33 ∧ isotropic4Count 5 = 145 := by
  rw [isotropic4Count_eq_sum_two_sq (by decide : 0 < 3),
      isotropic4Count_eq_sum_two_sq (by decide : 0 < 5)]
  decide

end FrontierSplit
