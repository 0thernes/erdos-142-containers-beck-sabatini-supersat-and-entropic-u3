/-
  FrontierSplit/SupersaturationAndOffDiag.lean
  Pillar 4 (B16 + B04 Partials):
  - Exact Threshold-Edge Linear k-AP Supersaturation (all N, all k ≥ 3),
  - Pure-Kernel Non-Monotonic 3-AP Supersaturation Shockwave f_3(N, r_3(N) + 1) = 1,2,4,2,1,1,2,1 (N = 3..10),
  - Unconditional All-k Varnavides-Ruzsa Quadratic Supersaturation + Popular-Difference Lower Bound,
  - Exact Asymmetric 4-AP U^3 Decoupling over Z/NZ (gcd(6, N) = 1),
  - First-Prime Strict Off-Diagonal 4-AP Overtake on Z/5Z (90 > 81 = 3^4),
  - Universal All-Even-N Constant-Density 1/8 & Universal All-N ≥ 4 Constant-Density ≥ 1/196
    Cyclic Off-Diagonal 4-AP Avoidance Families Escaping Szemeredi o(1) Decay!

  Zero Mathlib, zero floats, zero `sorry`, zero `native_decide`, zero custom axioms.
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/
import FrontierSplit.Core
import FrontierSplit.BiasedMakerBreaker

namespace FrontierSplit

/-! ## Section 1: Exact Threshold-Edge Linear `k`-AP Supersaturation (All `N`, All `k`) -/

/-- Cardinality of a subset `A : Nat → Bool` inside `{0, 1, ..., N - 1}`. -/
def cardRange (N : Nat) (A : Nat → Bool) : Nat :=
  ((List.range N).filter A).length

theorem cardRange_eq_sumNat (N : Nat) (A : Nat → Bool) :
    cardRange N A = sumNat (List.range N) (fun x => if A x then 1 else 0) := by
  unfold cardRange
  generalize List.range N = L
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, sumNat_cons]
    cases A a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    · simp only [eq_self, ↓reduceIte, List.length_cons]; omega

/-- Predicate: every element of list `e` lies in `A`. -/
def allInSet (A : Nat → Bool) (e : List Nat) : Bool :=
  e.all A

/-- Number of nontrivial `k`-APs inside `{0, 1, ..., N - 1}` contained in `A`. -/
def kapCount (N k : Nat) (A : Nat → Bool) : Nat :=
  ((kapHypergraph N k).filter (allInSet A)).length

theorem kapCount_erase_lt {N k : Nat} {A : Nat → Bool} {e : List Nat}
    (he : e ∈ kapHypergraph N k) (heA : allInSet A e = true) {x : Nat} (hx : x ∈ e) :
    kapCount N k (fun u => if u == x then false else A u) < kapCount N k A := by
  unfold kapCount
  let A' : Nat → Bool := fun u => if u == x then false else A u
  have hsub : ∀ f, allInSet A' f = true → allInSet A f = true := by
    intro f hf
    simp only [allInSet, List.all_eq_true] at hf ⊢
    intro u hu
    have hfu := hf u hu
    dsimp only [A'] at hfu
    by_cases hux : u = x
    · simp [hux] at hfu
    · simpa [hux] using hfu
  have hfalse : allInSet A' e = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [allInSet, List.all_eq_true] at h
    have hx' := h x hx
    simp [A'] at hx'
  have hgen : ∀ (H : List (List Nat)), e ∈ H →
      (H.filter (allInSet A')).length < (H.filter (allInSet A)).length := by
    intro H
    induction H with
    | nil => intro h; cases h
    | cons f t ih =>
      intro hmem
      simp only [List.filter_cons]
      cases List.mem_cons.mp hmem with
      | inl hfe =>
        subst hfe
        have hle : (t.filter (allInSet A')).length ≤ (t.filter (allInSet A)).length := by
          clear ih he hmem
          induction t with
          | nil => exact Nat.le_refl 0
          | cons g r ihg =>
            simp only [List.filter_cons]
            by_cases hg : allInSet A' g = true
            · have hgA := hsub g hg
              simp only [hg, hgA, ↓reduceIte, List.length_cons]; omega
            · have hgf : allInSet A' g = false := Bool.eq_false_iff.mpr hg
              simp only [hgf, Bool.false_eq_true, ↓reduceIte]
              cases allInSet A g <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        simp only [hfalse, heA, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | inr ht =>
        have hlt := ih ht
        by_cases hf : allInSet A' f = true
        · have hfA := hsub f hf
          simp only [hf, hfA, ↓reduceIte, List.length_cons]; omega
        · have hff : allInSet A' f = false := Bool.eq_false_iff.mpr hf
          simp only [hff, Bool.false_eq_true, ↓reduceIte]
          cases allInSet A f <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  exact hgen (kapHypergraph N k) he

theorem cardRange_erase_eq {N : Nat} {A : Nat → Bool} {x : Nat} (hxN : x < N) (hxA : A x = true) :
    cardRange N (fun u => if u == x then false else A u) + 1 = cardRange N A := by
  rw [cardRange_eq_sumNat, cardRange_eq_sumNat]
  have hxmem : x ∈ List.range N := List.mem_range.mpr hxN
  have hnd : (List.range N).Nodup := List.nodup_range
  generalize List.range N = L at hxmem hnd
  induction L with
  | nil => cases hxmem
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [sumNat_cons]
    cases List.mem_cons.mp hxmem with
    | inl hax =>
      subst hax
      have hcongr : sumNat t (fun u => if (if u == x then false else A u) = true then 1 else 0) =
          sumNat t (fun u => if A u = true then 1 else 0) := by
        apply sumNat_congr
        intro u hu
        have hne : u ≠ x := fun h => hnd'.1 (h ▸ hu)
        simp [hne]
      rw [hcongr]
      simp [hxA]; omega
    | inr hxt =>
      have hne : a ≠ x := fun h => hnd'.1 (h ▸ hxt)
      have hih := ih hxt hnd'.2
      have hba : (a == x) = false := beq_false_of_ne hne
      simp only [hba, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Theorem 4.1 (Exact Threshold-Edge Linear `k`-AP Supersaturation — ALL `N`, ALL `k ≥ 2`):**
    If every `k`-AP-free subset of `[0, N)` has size `≤ R`, then EVERY subset `A ⊆ [0, N)` obeys
      `cardRange N A ≤ R + kapCount N k A`
    (equivalently, `|A| = R + t ⟹ kapCount N k A ≥ t` nontrivial `k`-APs)! -/
theorem kap_linear_supersat_exact (N k R : Nat) (hk : 2 ≤ k)
    (hR : ∀ B : Nat → Bool, kapCount N k B = 0 → cardRange N B ≤ R) :
    ∀ (t : Nat) (A : Nat → Bool), kapCount N k A ≤ t → cardRange N A ≤ R + kapCount N k A := by
  intro t
  induction t with
  | zero =>
    intro A h0
    have hz : kapCount N k A = 0 := by omega
    rw [hz, Nat.add_zero]
    exact hR A hz
  | succ t ih =>
    intro A hle
    by_cases hz : kapCount N k A = 0
    · rw [hz, Nat.add_zero]; exact hR A hz
    · -- Since `kapCount N k A > 0`, pick a nontrivial `k`-AP `e` in `A` and delete its head vertex `x`!
      have hex : ∃ e ∈ kapHypergraph N k, allInSet A e = true := by
        unfold kapCount at hz
        cases hf : (kapHypergraph N k).filter (allInSet A) with
        | nil => rw [hf] at hz; simp at hz
        | cons e _ =>
          have hm : e ∈ (kapHypergraph N k).filter (allInSet A) := by rw [hf]; exact List.mem_cons_self ..
          exact ⟨e, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩
      obtain ⟨e, heH, heA⟩ := hex
      have hspec := kapHypergraph_spec N k hk e heH
      have hne : e ≠ [] := by intro h; rw [h] at hspec; simp at hspec; omega
      cases heq : e with
      | nil => exact absurd heq hne
      | cons x rest =>
        have hxe : x ∈ e := by rw [heq]; exact List.mem_cons_self ..
        have hxN : x < N := List.mem_range.mp (hspec.2.2 x hxe)
        have hxA : A x = true := by
          simp only [allInSet, List.all_eq_true] at heA
          exact heA x hxe
        let A' : Nat → Bool := fun u => if u == x then false else A u
        have hdrop_cnt : kapCount N k A' < kapCount N k A := kapCount_erase_lt heH heA hxe
        have hdrop_card : cardRange N A' + 1 = cardRange N A := cardRange_erase_eq hxN hxA
        have hih := ih A' (by omega)
        omega

/-! ## Section 2: Pure-Kernel Non-Monotonic 3-AP Threshold-Edge Supersaturation Shockwave (`N = 3..10`) -/

/-- Fast bitmask cardinality of `mask < 2^N` on `{0, ..., N - 1}`. -/
def maskPop (N mask : Nat) : Nat :=
  (List.range N).foldl (fun acc i => if (mask >>> i) &&& 1 == 1 then acc + 1 else acc) 0

/-- Fast bitmask nontrivial 3-AP count on `{0, ..., N - 1}` (`a + 2*d < N, d ≥ 1`). -/
def maskAP3Count (N mask : Nat) : Nat :=
  (List.range N).foldl (fun acc a =>
    acc + (List.range ((N - 1 - a) / 2)).foldl (fun acc2 idx =>
      let d := idx + 1
      if ((mask >>> a) &&& 1 == 1) &&
         ((mask >>> (a + d)) &&& 1 == 1) &&
         ((mask >>> (a + 2 * d)) &&& 1 == 1)
      then acc2 + 1 else acc2) 0) 0

/-- Binary-tree quantifier over all `m < 2^N` (recursion depth `N`, zero `maxRecDepth` blowup!). -/
def allBelowPow2Aux (p : Nat → Bool) : Nat → Nat → Bool
  | 0, acc => p acc
  | n + 1, acc => allBelowPow2Aux p n (acc * 2) && allBelowPow2Aux p n (acc * 2 + 1)

theorem allBelowPow2Aux_iff (p : Nat → Bool) :
    ∀ (n acc : Nat), allBelowPow2Aux p n acc = true ↔
      ∀ m, acc * 2 ^ n ≤ m → m < (acc + 1) * 2 ^ n → p m = true := by
  intro n
  induction n with
  | zero =>
    intro acc
    simp only [allBelowPow2Aux, Nat.pow_zero, Nat.mul_one]
    constructor
    · intro h m hlo hhi
      have hm : m = acc := by omega
      subst hm; exact h
    · intro h; exact h acc (Nat.le_refl _) (by omega)
  | succ n ih =>
    intro acc
    simp only [allBelowPow2Aux, Bool.and_eq_true, ih, Nat.pow_succ]
    constructor
    · intro ⟨h0, h1⟩ m hlo hhi
      have hmid : (acc * 2 + 1) * 2 ^ n = acc * (2 ^ n * 2) + 2 ^ n := by grind
      have hlo0 : acc * 2 * 2 ^ n = acc * (2 ^ n * 2) := by grind
      have hhi1 : (acc * 2 + 1 + 1) * 2 ^ n = (acc + 1) * (2 ^ n * 2) := by grind
      by_cases hlt : m < (acc * 2 + 1) * 2 ^ n
      · exact h0 m (by omega) hlt
      · exact h1 m (by omega) (by omega)
    · intro h
      have hlo0 : acc * 2 * 2 ^ n = acc * (2 ^ n * 2) := by grind
      have hhi1 : (acc * 2 + 1 + 1) * 2 ^ n = (acc + 1) * (2 ^ n * 2) := by grind
      have hlo_mid : acc * (2 ^ n * 2) ≤ (acc * 2 + 1) * 2 ^ n := by grind
      have hmid : (acc * 2 + 1) * 2 ^ n ≤ (acc + 1) * (2 ^ n * 2) := by grind
      refine ⟨fun m hlo hhi => h m (by omega) (by omega),
              fun m hlo hhi => h m (by omega) (by omega)⟩

theorem allBelowPow2_spec (p : Nat → Bool) (N : Nat)
    (h : allBelowPow2Aux p N 0 = true) : ∀ m < 2 ^ N, p m = true := by
  intro m hm
  exact (allBelowPow2Aux_iff p N 0).mp h m (by simp) (by simpa using hm)

/-- Exact `r_3(N)` check: every mask `< 2^N` with `maskPop > r` has `maskAP3Count > 0`,
    and `witnessR` has `maskPop = r` and `maskAP3Count = 0`. -/
def checkR3Exact (N r witnessR : Nat) : Bool :=
  (witnessR < 2 ^ N) &&
  (maskPop N witnessR == r) &&
  (maskAP3Count N witnessR == 0) &&
  allBelowPow2Aux (fun m => decide (maskPop N m ≤ r) || decide (0 < maskAP3Count N m)) N 0

/-- Exact threshold-edge supersaturation check `f_3(N, r + 1) = fval`:
    every mask `< 2^N` with `maskPop = r + 1` has `maskAP3Count ≥ fval`,
    and `witnessF` achieves `maskPop = r + 1` and `maskAP3Count = fval`! -/
def checkEdgeSupersat3 (N r fval witnessF : Nat) : Bool :=
  (witnessF < 2 ^ N) &&
  (maskPop N witnessF == r + 1) &&
  (maskAP3Count N witnessF == fval) &&
  allBelowPow2Aux (fun m => decide (maskPop N m != r + 1) || decide (fval ≤ maskAP3Count N m)) N 0

/-- **Theorem 4.2 (Pure-Kernel Non-Monotonic Threshold-Edge 3-AP Supersaturation Shockwave, `N = 3..10`):**
    Certifies via pure kernel reduction (`decide`, ZERO `native_decide`) BOTH the exact Behrend–Roth
    extremals `r_3(3..10) = 2, 3, 4, 4, 4, 4, 5, 5` AND the non-monotonic threshold-edge
    supersaturation shockwave `f_3(N, r_3(N) + 1)` for `N = 3..10`:
      **`1, 2, 4, 2, 1, 1, 2, 1`**!
    In particular:
    - Linear supersaturation `f_3(N, r_3(N) + 1) ≥ 1` is SHARP at `N = 3, 7, 8, 10`;
    - Strictly jumps to `4` at `N = 5` and jumps UP again to `2` at `N = 9` (witness `{0,1,2,3,7,8}`),
      before dropping back down to `1` at `N = 10` (witness `{0,1,2,6,7,9}`)! -/
theorem supersat_edge_shockwave_N3_to_10 :
    checkR3Exact 3 2 0b011 = true ∧ checkEdgeSupersat3 3 2 1 0b111 = true ∧
    checkR3Exact 4 3 0b1011 = true ∧ checkEdgeSupersat3 4 3 2 0b1111 = true ∧
    checkR3Exact 5 4 0b11011 = true ∧ checkEdgeSupersat3 5 4 4 0b11111 = true ∧
    checkR3Exact 6 4 0b011011 = true ∧ checkEdgeSupersat3 6 4 2 0b110111 = true ∧
    checkR3Exact 7 4 0b0011011 = true ∧ checkEdgeSupersat3 7 4 1 0b1100111 = true ∧
    checkR3Exact 8 4 0b00011011 = true ∧ checkEdgeSupersat3 8 4 1 0b01100111 = true ∧
    checkR3Exact 9 5 0b110001011 = true ∧ checkEdgeSupersat3 9 5 2 0b110001111 = true ∧
    checkR3Exact 10 5 0b0110001011 = true ∧ checkEdgeSupersat3 10 5 1 0b1011000111 = true := by
  decide

/-! ## Section 3: Universal All-`k` Varnavides–Ruzsa Quadratic Supersaturation & Popular Differences -/

/-- Exact count of elements of `A` inside a length-`m` progression `mkAP m a d`. -/
def progHitCount (A : Nat → Bool) (m a d : Nat) : Nat :=
  ((mkAP m a d).filter A).length

/-- Family of all length-`m` progressions `mkAP m a d` in `[0, N)` with step `1 ≤ d ≤ D`. -/
def varnavidesFamily (N m D : Nat) : List (Nat × Nat) :=
  ((List.range D).map (fun idx => idx + 1)).flatMap (fun d =>
    (List.range (N - (m - 1) * d)).map (fun a => (a, d)))

/-- Total length of `varnavidesFamily N m D` is at most `D * N`. -/
theorem varnavidesFamily_length_le (N m D : Nat) :
    (varnavidesFamily N m D).length ≤ D * N := by
  unfold varnavidesFamily
  have hgen : ∀ (ds : List Nat),
      (ds.flatMap (fun d => (List.range (N - (m - 1) * d)).map (fun a => (a, d)))).length ≤
      ds.length * N := by
    intro ds
    induction ds with
    | nil => simp
    | cons d t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, Nat.succ_mul]
      omega
  have h := hgen ((List.range D).map (fun idx => idx + 1))
  simpa [List.length_map, List.length_range] using h

/-- Affine-pullback isomorphism: if `mkAP m a d ⊆ [0, N)` contains NO nontrivial `k`-AP of `A`,
    then the pulled-back set `B(j) := A (a + j * d)` on `[0, m)` is `k`-AP-free! -/
theorem pullback_kap_free {N m k a d : Nat} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hfit : a + (m - 1) * d < N) {A : Nat → Bool}
    (hno : ∀ e ∈ kapHypergraph N k, (∀ x ∈ e, x ∈ mkAP m a d) → allInSet A e = false) :
    kapCount m k (fun j => A (a + j * d)) = 0 := by
  unfold kapCount
  have hnil : (kapHypergraph m k).filter (allInSet (fun j => A (a + j * d))) = [] := by
    by_cases hemp : (kapHypergraph m k).filter (allInSet (fun j => A (a + j * d))) = []
    · exact hemp
    · exfalso
      cases hf : (kapHypergraph m k).filter (allInSet (fun j => A (a + j * d))) with
      | nil => exact hemp hf
      | cons e0 _ =>
        have hmem : e0 ∈ (kapHypergraph m k).filter (allInSet (fun j => A (a + j * d))) := by
          rw [hf]; exact List.mem_cons_self ..
        have ⟨he0H, he0A⟩ := List.mem_filter.mp hmem
        obtain ⟨s, b, hs, hltm, rfl⟩ := (kapHypergraph_mem_iff hk e0).mp he0H
        -- Image of `mkAP k b s` under `j ↦ a + j * d` is `mkAP k (a + b * d) (s * d)`!
        let eImg := mkAP k (a + b * d) (s * d)
        have hImg_mem : eImg ∈ kapHypergraph N k := by
          apply (kapHypergraph_mem_iff hk eImg).mpr
          refine ⟨s * d, a + b * d, Nat.mul_pos hs hd, ?_, rfl⟩
          have h1 : (a + b * d) + (k - 1) * (s * d) = a + (b + (k - 1) * s) * d := by grind
          have h2 : (b + (k - 1) * s) * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        have hImg_sub : ∀ x ∈ eImg, x ∈ mkAP m a d := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := (mkAP_mem_iff k (a + b * d) (s * d) x).mp hx
          apply (mkAP_mem_iff m a d _).mpr
          refine ⟨b + i * s, ?_, by grind⟩
          have : i * s ≤ (k - 1) * s := Nat.mul_le_mul_right s (by omega)
          omega
        have hImg_inA : allInSet A eImg = true := by
          simp only [allInSet, List.all_eq_true] at he0A ⊢
          intro x hx
          obtain ⟨i, hi, rfl⟩ := (mkAP_mem_iff k (a + b * d) (s * d) x).mp hx
          have hm0 : b + i * s ∈ mkAP k b s := (mkAP_mem_iff k b s _).mpr ⟨i, hi, rfl⟩
          have hval := he0A (b + i * s) hm0
          have heq : a + b * d + i * (s * d) = a + (b + i * s) * d := by grind
          rw [heq]
          exact hval
        have hfalse := hno eImg hImg_mem hImg_sub
        rw [hImg_inA] at hfalse
        cases hfalse
  rw [hnil]; rfl

theorem progHitCount_eq_cardRange_pullback (A : Nat → Bool) (m a d : Nat) :
    progHitCount A m a d = cardRange m (fun j => A (a + j * d)) := by
  unfold progHitCount cardRange mkAP
  generalize List.range m = L
  induction L with
  | nil => rfl
  | cons j t ih =>
    simp only [List.map_cons, List.filter_cons]
    cases A (a + j * d)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [eq_self, ↓reduceIte, List.length_cons, ih]

/-- For any single step `d ≥ 1` with `(m - 1) * d < N`, every element `x ∈ A` with
    `(m - 1) * d ≤ x ∧ x + (m - 1) * d < N` lies in EXACTLY `m` length-`m` progressions of step `d`,
    giving the exact boundary-corrected incidence inequality:
      `m * cardRange N A ≤ ∑_{a < N - (m - 1) * d} progHitCount A m a d + 2 * m * (m - 1) * d`! -/
theorem step_incidence_lower (N m d : Nat) (hm : 1 ≤ m) (_hd : 1 ≤ d)
    (hfit : (m - 1) * d < N) (A : Nat → Bool) :
    m * cardRange N A ≤
      sumNat (List.range (N - (m - 1) * d)) (fun a => progHitCount A m a d) +
      2 * m * (m - 1) * d := by
  -- Expand `∑_{a < L} progHitCount A m a d = ∑_{j < m} ∑_{a < L} 1_A(a + j * d)`!
  let L := N - (m - 1) * d
  have hexpand : sumNat (List.range L) (fun a => progHitCount A m a d) =
      sumNat (List.range m) (fun j =>
        sumNat (List.range L) (fun a => if A (a + j * d) then 1 else 0)) := by
    rw [sumNat_swap]
    apply sumNat_congr
    intro a _
    rw [progHitCount_eq_cardRange_pullback, cardRange_eq_sumNat]
  rw [hexpand]
  -- For EACH `j < m`, the shifted window `[j * d, j * d + L)` misses at most `(m - 1) * d` elements of `[0, N)`!
  have hshift : ∀ j ∈ List.range m,
      cardRange N A ≤ sumNat (List.range L) (fun a => if A (a + j * d) then 1 else 0) + (m - 1) * d := by
    intro j hj
    have hjm : j < m := List.mem_range.mp hj
    have hjd_le : j * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hlen_split : j * d + L + ((m - 1) * d - j * d) = N := by omega
    rw [cardRange_eq_sumNat]
    -- Split `List.range N` at `j * d` and `j * d + L`!
    have hrange_split : ∀ (p q : Nat), List.range (p + q) = List.range p ++ (List.range q).map (fun t => p + t) := by
      intro p q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]
        simp
    have hsum_map : ∀ (K : List Nat) (off : Nat) (f : Nat → Nat),
        sumNat (K.map (fun t => off + t)) f = sumNat K (fun t => f (off + t)) := by
      intro K off f
      induction K with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, sumNat_cons, ih]
    have hsum_le_len : ∀ (K : List Nat), sumNat K (fun x => if A x then 1 else 0) ≤ K.length := by
      intro K
      induction K with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        simp only [sumNat_cons, List.length_cons]
        cases A a <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hN1 : List.range N = List.range (j * d) ++
        (List.range L).map (fun t => j * d + t) ++
        (List.range ((m - 1) * d - j * d)).map (fun t => (j * d + L) + t) := by
      have h1 := hrange_split (j * d + L) ((m - 1) * d - j * d)
      have h2 := hrange_split (j * d) L
      rw [hlen_split] at h1
      rw [h1, h2]
    rw [hN1, sumNat_append, sumNat_append, hsum_map, hsum_map]
    have h1 := hsum_le_len (List.range (j * d))
    have h3 := hsum_le_len (List.range ((m - 1) * d - j * d))
    have hmid : sumNat (List.range L) (fun t => if A (j * d + t) then 1 else 0) =
        sumNat (List.range L) (fun a => if A (a + j * d) then 1 else 0) :=
      sumNat_congr _ _ _ (fun t _ => by rw [Nat.add_comm])
    rw [List.length_range] at h1 h3
    rw [hmid]
    have h3' : sumNat (List.range ((m - 1) * d - j * d)) (fun t => if A (j * d + L + t) then 1 else 0) ≤
        (m - 1) * d - j * d := by
      calc sumNat (List.range ((m - 1) * d - j * d)) (fun t => if A (j * d + L + t) then 1 else 0)
          ≤ sumNat (List.range ((m - 1) * d - j * d)) (fun _ => 1) :=
              sumNat_le_sumNat _ _ _ (fun t _ => by cases A (j * d + L + t) <;> simp)
        _ = (List.range ((m - 1) * d - j * d)).length * 1 := sumNat_const _ _
        _ = (m - 1) * d - j * d := by simp
    omega
  -- Sum over `j ∈ List.range m`!
  have hsum_j : sumNat (List.range m) (fun _ => cardRange N A) ≤
      sumNat (List.range m) (fun j =>
        sumNat (List.range L) (fun a => if A (a + j * d) then 1 else 0) + (m - 1) * d) :=
    sumNat_le_sumNat _ _ _ hshift
  rw [sumNat_const, List.length_range, sumNat_add, sumNat_const, List.length_range] at hsum_j
  have h2m : m * ((m - 1) * d) ≤ 2 * m * (m - 1) * d := by grind
  omega

/-- Every fixed nontrivial `k`-AP `e ∈ kapHypergraph N k` lies in AT MOST `m * (m - 1) / 2`
    length-`m` progressions `(a, d) ∈ varnavidesFamily N m D`! -/
theorem kap_contained_in_at_most_binom_progs {N m k D : Nat} (hk : 2 ≤ k) (hm : 2 ≤ m)
    {e : List Nat} (he : e ∈ kapHypergraph N k) :
    ((varnavidesFamily N m D).filter (fun p => e.all (fun x => decide (x ∈ mkAP m p.1 p.2)))).length ≤
    m * (m - 1) / 2 := by
  obtain ⟨s, b, hs, _, rfl⟩ := (kapHypergraph_mem_iff hk e).mp he
  -- Extract the first two distinct elements `u = b`, `v = b + s` (`u < v`) of `mkAP k b s`!
  have hu : b ∈ mkAP k b s := (mkAP_mem_iff k b s b).mpr ⟨0, by omega, by simp⟩
  have hv : b + s ∈ mkAP k b s := (mkAP_mem_iff k b s (b + s)).mpr ⟨1, by omega, by simp⟩
  -- Every `(a, d) ∈ varnavidesFamily N m D` has `mkAP m a d ∈ kapHypergraph N m`!
  let F := (varnavidesFamily N m D).filter (fun p => (mkAP k b s).all (fun x => decide (x ∈ mkAP m p.1 p.2)))
  have hFnd : F.Nodup := by
    have hVnd : (varnavidesFamily N m D).Nodup := by
      unfold varnavidesFamily
      have hDnd : ((List.range D).map (fun idx => idx + 1)).Nodup :=
        nodup_map_of_inj_on _ _ List.nodup_range (fun i _ j _ h => by omega)
      have hflat : ∀ (ds : List Nat), ds.Nodup →
          (ds.flatMap (fun d => (List.range (N - (m - 1) * d)).map (fun a => (a, d)))).Nodup := by
        intro ds hds
        induction ds with
        | nil => exact List.nodup_nil
        | cons d t ih =>
          have hnd := List.nodup_cons.mp hds
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_of_inj_on _ _ List.nodup_range (fun a1 _ a2 _ h => (Prod.mk.inj h).1),
            ih hnd.2, ?_⟩
          intro p1 h1 p2 h2 heq
          subst heq
          obtain ⟨a1, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨d2, hd2, hm2⟩ := List.mem_flatMap.mp h2
          obtain ⟨a2, _, hpeq⟩ := List.mem_map.mp hm2
          exact hnd.1 ((Prod.mk.inj hpeq).2 ▸ hd2)
      exact hflat _ hDnd
    exact hVnd.filter _
  -- Map `(a, d) ∈ F ↦ mkAP m a d ∈ (kapHypergraph N m).filter (u ∈ · ∧ v ∈ ·)` injectively!
  let phi : Nat × Nat → List Nat := fun p => mkAP m p.1 p.2
  have hphi_inj : ∀ p1 ∈ F, ∀ p2 ∈ F, phi p1 = phi p2 → p1 = p2 := by
    intro ⟨a1, d1⟩ _ ⟨a2, d2⟩ _ heq
    have ⟨ha, hd⟩ := mkAP_inj hm heq
    exact Prod.ext ha hd
  have hphi_sub : ∀ p ∈ F, phi p ∈ (kapHypergraph N m).filter (fun f => decide (b ∈ f) && decide (b + s ∈ f)) := by
    intro ⟨a, d⟩ hp
    have ⟨hpV, hfilt⟩ := List.mem_filter.mp hp
    simp only [varnavidesFamily, List.mem_flatMap, List.mem_map, List.mem_range] at hpV
    obtain ⟨d', ⟨idx, _, rfl⟩, a', ha', hpeq⟩ := hpV
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
    simp only [List.all_eq_true, decide_eq_true_eq] at hfilt
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply (kapHypergraph_mem_iff hm _).mpr
      refine ⟨idx + 1, a', by omega, ?_, rfl⟩
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hfilt b hu, hfilt (b + s) hv⟩
  have hmap_nd : (F.map phi).Nodup := nodup_map_of_inj_on F phi hFnd hphi_inj
  have hle1 : F.length ≤ pairDeg (kapHypergraph N m) b (b + s) := by
    have h := length_nodup_le_of_subset (F.map phi) _ hmap_nd
      (fun f hf => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact hphi_sub p hp)
    simpa [List.length_map, pairDeg] using h
  have hle2 := kap_pairDeg_le N m hm b (b + s) (by omega)
  exact Nat.le_trans hle1 hle2

/-- **Theorem 4.3a (Universal All-`k` Varnavides–Ruzsa Quadratic Supersaturation):**
    For EVERY `k ≥ 2`, EVERY block length `m ≥ k`, EVERY `N ≥ 1`, EVERY step cap `D ≥ 1` with
    `(m - 1) * D < N`, and EVERY subset `A ⊆ [0, N)`:
    If every `k`-AP-free subset of `[0, m)` has size `≤ R_m`, then
      `D * m * |A| ≤ D * N * R_m + m * (m * (m - 1) / 2) * kapCount N k A + m * (m - 1) * D * (D + 1)`!
    (Choosing `D = Θ(ε N / m)` immediately yields `kapCount N k A ≥ Ω_{m,k}(ε^2 N^2)`!) -/
theorem varnavides_all_k_quadratic_supersaturation (N m k D R_m : Nat)
    (hk : 2 ≤ k) (hm : k ≤ m) (hDfit : (m - 1) * D < N)
    (hRm : ∀ B : Nat → Bool, kapCount m k B = 0 → cardRange m B ≤ R_m)
    (A : Nat → Bool) :
    D * m * cardRange N A ≤
      D * N * R_m + m * (m * (m - 1) / 2) * kapCount N k A + m * (m - 1) * D * (D + 1) := by
  let Q := varnavidesFamily N m D
  let hasAP (p : Nat × Nat) : Bool :=
    (kapHypergraph N k).any (fun e => allInSet A e && e.all (fun x => decide (x ∈ mkAP m p.1 p.2)))
  let bad := (Q.filter hasAP).length
  -- Step 1: Lower bound total incidences `∑_{p ∈ Q} progHitCount A m p.1 p.2` by summing `step_incidence_lower`!
  have hinc_lower : D * m * cardRange N A ≤
      sumNat Q (fun p => progHitCount A m p.1 p.2) + m * (m - 1) * D * (D + 1) := by
    have hsum_d : ∀ (r : Nat), r ≤ D →
        r * m * cardRange N A ≤
        sumNat (((List.range r).map (fun idx => idx + 1)).flatMap (fun d =>
          (List.range (N - (m - 1) * d)).map (fun a => (a, d))))
          (fun p => progHitCount A m p.1 p.2) +
        m * (m - 1) * r * (r + 1) := by
      intro r
      induction r with
      | zero => intro _; simp [sumNat]
      | succ r ih =>
        intro hrD
        have hih := ih (by omega)
        have hd_fit : (m - 1) * (r + 1) < N := by
          have : (m - 1) * (r + 1) ≤ (m - 1) * D := Nat.mul_le_mul_left (m - 1) hrD
          omega
        have hstep := step_incidence_lower N m (r + 1) (by omega) (by omega) hd_fit A
        rw [List.range_succ, List.map_append, List.flatMap_append, sumNat_append]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hmap : sumNat ((List.range (N - (m - 1) * (r + 1))).map (fun a => (a, r + 1)))
            (fun p => progHitCount A m p.1 p.2) =
            sumNat (List.range (N - (m - 1) * (r + 1))) (fun a => progHitCount A m a (r + 1)) := by
          generalize List.range (N - (m - 1) * (r + 1)) = L
          induction L with
          | nil => rfl
          | cons a t iht => simp only [List.map_cons, sumNat_cons, iht]
        rw [hmap]
        have halg1 : (r + 1) * m * cardRange N A = r * m * cardRange N A + m * cardRange N A := by grind
        have halg2 : m * (m - 1) * (r + 1) * (r + 1 + 1) =
            m * (m - 1) * r * (r + 1) + 2 * m * (m - 1) * (r + 1) := by grind
        omega
    exact hsum_d D (Nat.le_refl D)
  -- Step 2: Upper bound total incidences via `R_m` on clean progressions and `m` on `bad` progressions!
  have hinc_upper : sumNat Q (fun p => progHitCount A m p.1 p.2) ≤ D * N * R_m + m * bad := by
    have hpoint : ∀ p ∈ Q, progHitCount A m p.1 p.2 ≤ R_m + if hasAP p then m else 0 := by
      intro ⟨a, d⟩ hp
      by_cases hbad : hasAP (a, d) = true
      · simp only [hbad, ↓reduceIte]
        have hle : progHitCount A m a d ≤ m := by
          unfold progHitCount
          have h := List.length_filter_le A (mkAP m a d)
          rw [mkAP_length] at h
          exact h
        omega
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        simp only [Q, varnavidesFamily, List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨d', ⟨idx, _, rfl⟩, a', ha', hpeq⟩ := hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
        have hd1 : 1 ≤ idx + 1 := by omega
        have hfit : a' + (m - 1) * (idx + 1) < N := by omega
        have hno : ∀ e ∈ kapHypergraph N k, (∀ x ∈ e, x ∈ mkAP m a' (idx + 1)) → allInSet A e = false := by
          intro e heH hsub
          by_cases heA : allInSet A e = true
          · exfalso
            apply hbad
            simp only [hasAP, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨e, heH, heA, hsub⟩
          · exact Bool.eq_false_iff.mpr heA
        have hfree := pullback_kap_free hk hd1 hfit hno
        rw [progHitCount_eq_cardRange_pullback]
        exact hRm _ hfree
    have hsum1 := sumNat_le_sumNat Q _ _ hpoint
    rw [sumNat_add, sumNat_const] at hsum1
    have hsum_bad : sumNat Q (fun p => if hasAP p then m else 0) = m * bad := by
      unfold bad
      clear hsum1 hpoint hinc_lower
      generalize Q = L
      induction L with
      | nil => simp [sumNat]
      | cons p t ih =>
        simp only [sumNat_cons, List.filter_cons]
        cases hasAP p
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
        · simp only [eq_self, ↓reduceIte, List.length_cons, Nat.mul_succ, ih]; omega
    have hQle := varnavidesFamily_length_le N m D
    have hmul : Q.length * R_m ≤ D * N * R_m := Nat.mul_le_mul_right R_m hQle
    rw [hsum_bad] at hsum1
    omega
  -- Step 3: Double-count `(p, e)` with `p ∈ Q`, `e ∈ kapHypergraph N k` in `A`, `e ⊆ mkAP m p.1 p.2`:
  -- `bad ≤ (m * (m - 1) / 2) * kapCount N k A`!
  have hbad_le : bad ≤ (m * (m - 1) / 2) * kapCount N k A := by
    let activeAPs := (kapHypergraph N k).filter (allInSet A)
    have h1 : bad ≤ sumNat Q (fun p =>
        sumNat activeAPs (fun e => if e.all (fun x => decide (x ∈ mkAP m p.1 p.2)) then 1 else 0)) := by
      unfold bad
      have hcard_eq : (Q.filter hasAP).length = sumNat Q (fun p => if hasAP p then 1 else 0) := by
        clear hinc_lower hinc_upper
        generalize Q = L
        induction L with
        | nil => rfl
        | cons p t ih =>
          simp only [List.filter_cons, sumNat_cons]
          cases hasAP p
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · simp only [eq_self, ↓reduceIte, List.length_cons]; omega
      rw [hcard_eq]
      apply sumNat_le_sumNat
      intro p _
      by_cases hb : hasAP p = true
      · simp only [hb, ↓reduceIte]
        simp only [hasAP, List.any_eq_true, Bool.and_eq_true] at hb
        obtain ⟨e, heH, heA, hsub⟩ := hb
        have heAct : e ∈ activeAPs := List.mem_filter.mpr ⟨heH, heA⟩
        have hgen : ∀ (L : List (List Nat)), e ∈ L →
            1 ≤ sumNat L (fun e' => if e'.all (fun x => decide (x ∈ mkAP m p.1 p.2)) then 1 else 0) := by
          intro L
          induction L with
          | nil => intro h; cases h
          | cons a t ih =>
            intro h
            simp only [sumNat_cons]
            cases List.mem_cons.mp h with
            | inl heq => subst heq; simp [hsub]
            | inr ht => have := ih ht; omega
        exact hgen activeAPs heAct
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
    rw [sumNat_swap] at h1
    have h2 : sumNat activeAPs (fun e =>
        sumNat Q (fun p => if e.all (fun x => decide (x ∈ mkAP m p.1 p.2)) then 1 else 0)) ≤
        activeAPs.length * (m * (m - 1) / 2) := by
      calc sumNat activeAPs (fun e =>
              sumNat Q (fun p => if e.all (fun x => decide (x ∈ mkAP m p.1 p.2)) then 1 else 0))
          ≤ sumNat activeAPs (fun _ => m * (m - 1) / 2) := by
            apply sumNat_le_sumNat
            intro e he
            have heH := (List.mem_filter.mp he).1
            have heq : sumNat Q (fun p => if e.all (fun x => decide (x ∈ mkAP m p.1 p.2)) then 1 else 0) =
                (Q.filter (fun p => e.all (fun x => decide (x ∈ mkAP m p.1 p.2)))).length := by
              clear h1 hinc_lower hinc_upper
              generalize Q = L
              induction L with
              | nil => rfl
              | cons p t ih =>
                simp only [sumNat_cons, List.filter_cons]
                cases e.all (fun x => decide (x ∈ mkAP m p.1 p.2))
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
                · simp only [eq_self, ↓reduceIte, List.length_cons]; omega
            rw [heq]
            exact kap_contained_in_at_most_binom_progs hk (by omega) heH
        _ = activeAPs.length * (m * (m - 1) / 2) := sumNat_const _ _
    have hact_len : activeAPs.length = kapCount N k A := rfl
    rw [hact_len, Nat.mul_comm] at h2
    exact Nat.le_trans h1 h2
  have hmbad : m * bad ≤ m * (m * (m - 1) / 2) * kapCount N k A := by
    have h := Nat.mul_le_mul_left m hbad_le
    rw [← Nat.mul_assoc] at h
    exact h
  omega

/-- Number of `k`-APs in `A ⊆ [0, N)` with a fixed common difference `d ≥ 1`. -/
def kapCountAtStep (N k d : Nat) (A : Nat → Bool) : Nat :=
  ((List.range (N - (k - 1) * d)).filter (fun a => allInSet A (mkAP k a d))).length

/-- **Theorem 4.3b (All-`k` Popular Common-Difference Supersaturation):**
    For EVERY `N ≥ k ≥ 2` and EVERY subset `A ⊆ [0, N)`:
    There exists a **popular common difference** `1 ≤ d ≤ (N - 1) / (k - 1)` such that
      `kapCount N k A ≤ ((N - 1) / (k - 1)) * kapCountAtStep N k d A`!
    Combined with Theorem 4.3a, this yields a single common difference `d` carrying `Ω_{m,k}(ε^2 N)`
    `k`-term arithmetic progressions inside `A`! -/
theorem popular_difference_all_k_lower (N k : Nat) (hk : 2 ≤ k) (hN : k ≤ N) (A : Nat → Bool) :
    ∃ d, 1 ≤ d ∧ d ≤ (N - 1) / (k - 1) ∧
      kapCount N k A ≤ ((N - 1) / (k - 1)) * kapCountAtStep N k d A := by
  let D := (N - 1) / (k - 1)
  have hDpos : 1 ≤ D := (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr (by rw [Nat.one_mul]; omega)
  let ds := (List.range D).map (fun idx => idx + 1)
  have hsum_eq : kapCount N k A = sumNat ds (fun d => kapCountAtStep N k d A) := by
    unfold kapCount kapHypergraph kapCountAtStep
    dsimp only [ds, D]
    generalize ((List.range ((N - 1) / (k - 1))).map (fun idx => idx + 1)) = L
    induction L with
    | nil => rfl
    | cons d t ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, sumNat_cons, ih]
      congr 1
      generalize List.range (N - (k - 1) * d) = R
      induction R with
      | nil => rfl
      | cons a s ihs =>
        simp only [List.map_cons, List.filter_cons]
        cases allInSet A (mkAP k a d)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihs
        · simp only [eq_self, ↓reduceIte, List.length_cons, ihs]
  have hne : ds ≠ [] := by
    intro h
    have hlen : ds.length = D := by simp [ds]
    rw [h] at hlen; simp at hlen; omega
  obtain ⟨d, hpd⟩ := pickMaxScore_some_of_ne_nil (fun d => kapCountAtStep N k d A) hne
  obtain ⟨hdmem, hdmax⟩ := pickMaxScore_spec (fun d => kapCountAtStep N k d A) hpd
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hdmem
  have hidx_lt : idx < D := List.mem_range.mp hidx
  refine ⟨idx + 1, by omega, by omega, ?_⟩
  rw [hsum_eq]
  calc sumNat ds (fun d' => kapCountAtStep N k d' A)
      ≤ sumNat ds (fun _ => kapCountAtStep N k (idx + 1) A) := sumNat_le_sumNat ds _ _ hdmax
    _ = ds.length * kapCountAtStep N k (idx + 1) A := sumNat_const _ _
    _ = D * kapCountAtStep N k (idx + 1) A := by simp [ds]

/-! ## Section 4: Asymmetric 4-AP `U^3` Decoupling & Off-Diagonal 4-AP Avoidance Crowns (`B04`) -/

/-- Exact integer asymmetric 4-AP multilinear count over `Z/NZ`:
    `T4_asym N f0 f1 f2 f3 = ∑_{x, d < N} f0(x) * f1((x+d)%N) * f2((x+2d)%N) * f3((x+3d)%N)`. -/
def T4_asym (N : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  sumInt (List.range N) (fun x =>
    sumInt (List.range N) (fun d =>
      f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)))

/-- Exact integer Gowers `U^3` 8th-power norm over `Z/NZ`:
    `U3_pow8 N f = ∑_{x, h1, h2, h3 < N} ∏_{ω ∈ {0,1}^3} f((x + ω·h) % N)`. -/
def U3_pow8 (N : Nat) (f : Nat → Int) : Int :=
  sumInt (List.range N) (fun x =>
    sumInt (List.range N) (fun h1 =>
      sumInt (List.range N) (fun h2 =>
        sumInt (List.range N) (fun h3 =>
          f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N) *
          f ((x + h3) % N) * f ((x + h1 + h3) % N) * f ((x + h2 + h3) % N) *
          f ((x + h1 + h2 + h3) % N)))))

theorem sumInt_const_eq {α : Type} (L : List α) (c : Int) :
    sumInt L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumInt]
  | cons _ t ih =>
    simp only [sumInt_cons, List.length_cons, ih]
    have : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [this]; grind

theorem sumInt_nonneg_of {α : Type} (L : List α) (f : α → Int) (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumInt L f := by
  rw [← sumInt_zero L]
  exact sumInt_le_sumInt L _ _ h

theorem sumInt_mul_sumInt_eq {α β : Type} (L1 : List α) (L2 : List β) (f : α → Int) (g : β → Int) :
    sumInt L1 f * sumInt L2 g = sumInt L1 (fun x => sumInt L2 (fun y => f x * g y)) := by
  induction L1 with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt_cons, Int.add_mul, ih]
    rw [← sumInt_mul_left]

/-- Cauchy–Schwarz on `sumInt`: `(∑ a_i b_i)^2 ≤ (∑ a_i^2) * (∑ b_i^2)`. -/
theorem sumInt_cauchy_schwarz {α : Type} (L : List α) (a b : α → Int) :
    (sumInt L (fun i => a i * b i)) ^ 2 ≤
      sumInt L (fun i => a i * a i) * sumInt L (fun i => b i * b i) := by
  have h := cauchy_schwarz_int L a b
  have h1 : sumInt L (fun x => a x ^ 2) = sumInt L (fun x => a x * a x) :=
    sumInt_congr L _ _ (fun x _ => by simp [Int.pow_succ, Int.pow_zero])
  have h2 : sumInt L (fun x => b x ^ 2) = sumInt L (fun x => b x * b x) :=
    sumInt_congr L _ _ (fun x _ => by simp [Int.pow_succ, Int.pow_zero])
  rw [h1, h2] at h
  exact h

/-- **Theorem 4.4 (Exact Asymmetric 4-AP `U^3` Decoupling over `Z/NZ`, `gcd(2, N) = gcd(3, N) = 1`):**
    For EVERY modulus `N ≥ 1` coprime to `2` and `3`, and ANY 1-bounded functions
    `f0, f1, f2, f3 : Nat → Int` (`f_j(x)^2 ≤ 1` for `j = 0, 1, 2`):
      `(T4_asym N f0 f1 f2 f3)^8 ≤ (N : Int)^12 * U3_pow8 N f3`!
    (Zero floats, exact sharp constant `1`, proved in 3 clean Cauchy–Schwarz + shift-invariance steps!) -/
theorem asymmetric_4ap_u3_decoupling (N : Nat) (hN : 0 < N)
    (hcop2 : Nat.gcd 2 N = 1) (hcop3 : Nat.gcd 3 N = 1)
    (f0 f1 f2 f3 : Nat → Int)
    (hb0 : ∀ x, f0 x * f0 x ≤ 1)
    (hb1 : ∀ x, f1 x * f1 x ≤ 1)
    (hb2 : ∀ x, f2 x * f2 x ≤ 1) :
    (T4_asym N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * U3_pow8 N f3 := by
  have hsq_nn : ∀ x : Int, 0 ≤ x * x := fun x => by
    have h := int_sq_nonneg x
    have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
    omega
  -- Helper: `(∑_{d < N} g(d))^2 = ∑_{d, h < N} g(d) * g((d + h) % N)`!
  have hsq_shift : ∀ (g : Nat → Int),
      (sumInt (List.range N) (fun d => g (d % N))) ^ 2 =
      sumInt (List.range N) (fun d => sumInt (List.range N) (fun h => g (d % N) * g ((d + h) % N))) := by
    intro g
    have hmul : sumInt (List.range N) (fun d => g (d % N)) * sumInt (List.range N) (fun d' => g (d' % N)) =
        sumInt (List.range N) (fun d => sumInt (List.range N) (fun h => g (d % N) * g ((d + h) % N))) := by
      rw [sumInt_mul_sumInt_eq]
      apply sumInt_congr
      intro d _
      rw [sumInt_mul_left, sumInt_mul_left]
      congr 1
      have hsh := sumInt_range_shift hN d (fun x => g (x % N))
      have hcongr : sumInt (List.range N) (fun h => g ((h + d) % N % N)) =
          sumInt (List.range N) (fun h => g ((d + h) % N)) :=
        sumInt_congr _ _ _ (fun h _ => by rw [Nat.mod_mod, Nat.add_comm])
      rw [hcongr] at hsh
      exact hsh.symm
    have hpow : (sumInt (List.range N) (fun d => g (d % N))) ^ 2 =
        sumInt (List.range N) (fun d => g (d % N)) * sumInt (List.range N) (fun d => g (d % N)) := by
      simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, hmul]
  have hmod_add : ∀ a b, ((a % N) + b) % N = (a + b) % N := fun a b => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmod_mul_add : ∀ c a b, (a + c * (b % N)) % N = (a + c * b) % N := fun c a b => by
    rw [Nat.add_mod, Nat.mul_mod c (b % N), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  -- Step 1: CS over `x` eliminates `f0`!
  let G1 (x : Nat) : Int :=
    sumInt (List.range N) (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N))
  have hT_eq : T4_asym N f0 f1 f2 f3 = sumInt (List.range N) (fun x => f0 x * G1 x) := by
    unfold T4_asym
    apply sumInt_congr
    intro x _
    dsimp only [G1]
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro d _
    grind
  have hcs1 : (T4_asym N f0 f1 f2 f3) ^ 2 ≤
      (N : Int) * sumInt (List.range N) (fun x => G1 x * G1 x) := by
    rw [hT_eq]
    have h1 := sumInt_cauchy_schwarz (List.range N) f0 G1
    have hf0_le : sumInt (List.range N) (fun x => f0 x * f0 x) ≤ (N : Int) := by
      calc sumInt (List.range N) (fun x => f0 x * f0 x)
          ≤ sumInt (List.range N) (fun _ => (1 : Int)) := sumInt_le_sumInt _ _ _ (fun x _ => hb0 x)
        _ = ((List.range N).length : Int) * 1 := sumInt_const_eq _ _
        _ = (N : Int) := by simp
    have hG_nn : 0 ≤ sumInt (List.range N) (fun x => G1 x * G1 x) :=
      sumInt_nonneg_of _ _ (fun x _ => hsq_nn (G1 x))
    exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_right hf0_le hG_nn)
  -- Rewrite `S1 := ∑_x G1(x)^2` by shifting `d' = d + h1` and `y = x + d`!
  let Δ1_f1 (y h1 : Nat) : Int := f1 (y % N) * f1 ((y + h1) % N)
  let Δ1_f2 (y h1 : Nat) : Int := f2 (y % N) * f2 ((y + 2 * h1) % N)
  let Δ1_f3 (y h1 : Nat) : Int := f3 (y % N) * f3 ((y + 3 * h1) % N)
  let G2 (y h1 : Nat) : Int :=
    sumInt (List.range N) (fun d => Δ1_f2 (y + d) h1 * Δ1_f3 (y + 2 * d) h1)
  have hS1_eq : sumInt (List.range N) (fun x => G1 x * G1 x) =
      sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun y => Δ1_f1 y h1 * G2 y h1)) := by
    have hstep1 : sumInt (List.range N) (fun x => G1 x * G1 x) =
        sumInt (List.range N) (fun x =>
          sumInt (List.range N) (fun d =>
            sumInt (List.range N) (fun h1 =>
              Δ1_f1 (x + d) h1 * Δ1_f2 (x + 2 * d) h1 * Δ1_f3 (x + 3 * d) h1))) := by
      apply sumInt_congr
      intro x _
      have hG1_mod : G1 x = sumInt (List.range N) (fun d =>
          (fun t => f1 ((x + t) % N) * f2 ((x + 2 * t) % N) * f3 ((x + 3 * t) % N)) (d % N)) := by
        apply sumInt_congr
        intro d hd
        rw [Nat.mod_eq_of_lt (List.mem_range.mp hd)]
      have hsq := hsq_shift (fun t => f1 ((x + t) % N) * f2 ((x + 2 * t) % N) * f3 ((x + 3 * t) % N))
      have hG1sq : G1 x * G1 x = (G1 x) ^ 2 := by simp [Int.pow_succ, Int.pow_zero]
      rw [hG1sq, hG1_mod, hsq]
      apply sumInt_congr; intro d hd
      apply sumInt_congr; intro h1 _
      have hdlt : d % N = d := Nat.mod_eq_of_lt (List.mem_range.mp hd)
      dsimp only [Δ1_f1, Δ1_f2, Δ1_f3]
      rw [hdlt, hmod_mul_add 2, hmod_mul_add 3]
      have h1a : (x + (d + h1) % N) % N = (x + d + h1) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have ha2 : (x + 2 * (d + h1)) % N = (x + 2 * d + 2 * h1) % N := congrArg (· % N) (by omega)
      have ha3 : (x + 3 * (d + h1)) % N = (x + 3 * d + 3 * h1) % N := congrArg (· % N) (by omega)
      rw [h1a, ha2, ha3]
      grind
    rw [hstep1]
    have hsw1 : sumInt (List.range N) (fun x =>
        sumInt (List.range N) (fun d =>
          sumInt (List.range N) (fun h1 =>
            Δ1_f1 (x + d) h1 * Δ1_f2 (x + 2 * d) h1 * Δ1_f3 (x + 3 * d) h1))) =
        sumInt (List.range N) (fun d =>
          sumInt (List.range N) (fun h1 =>
            sumInt (List.range N) (fun x =>
              Δ1_f1 (x + d) h1 * Δ1_f2 (x + 2 * d) h1 * Δ1_f3 (x + 3 * d) h1))) := by
      rw [sumInt_swap]
      apply sumInt_congr; intro d _
      rw [sumInt_swap]
    rw [hsw1]
    have hsh : sumInt (List.range N) (fun d =>
        sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun x =>
            Δ1_f1 (x + d) h1 * Δ1_f2 (x + 2 * d) h1 * Δ1_f3 (x + 3 * d) h1))) =
        sumInt (List.range N) (fun d =>
          sumInt (List.range N) (fun h1 =>
            sumInt (List.range N) (fun y =>
              Δ1_f1 y h1 * Δ1_f2 (y + d) h1 * Δ1_f3 (y + 2 * d) h1))) := by
      apply sumInt_congr; intro d _
      apply sumInt_congr; intro h1 _
      have hrew := sumInt_range_shift hN d (fun y => Δ1_f1 y h1 * Δ1_f2 (y + d) h1 * Δ1_f3 (y + 2 * d) h1)
      have hL : sumInt (List.range N) (fun x =>
          Δ1_f1 (x + d) h1 * Δ1_f2 (x + 2 * d) h1 * Δ1_f3 (x + 3 * d) h1) =
          sumInt (List.range N) (fun x =>
          Δ1_f1 ((x + d) % N) h1 * Δ1_f2 ((x + d) % N + d) h1 * Δ1_f3 ((x + d) % N + 2 * d) h1) := by
        apply sumInt_congr; intro x _
        dsimp only [Δ1_f1, Δ1_f2, Δ1_f3]
        have r1 : ((x + d) % N) % N = (x + d) % N := Nat.mod_mod _ _
        have r2 : ((x + d) % N + h1) % N = (x + d + h1) % N := hmod_add _ _
        have r3 : ((x + d) % N + d) % N = (x + 2 * d) % N := by
          rw [hmod_add]; exact congrArg (· % N) (by omega)
        have r4 : ((x + d) % N + d + 2 * h1) % N = (x + 2 * d + 2 * h1) % N := by
          rw [Nat.add_mod ((x + d) % N + d), r3, ← Nat.add_mod]
        have r5 : ((x + d) % N + 2 * d) % N = (x + 3 * d) % N := by
          rw [hmod_add]; exact congrArg (· % N) (by omega)
        have r6 : ((x + d) % N + 2 * d + 3 * h1) % N = (x + 3 * d + 3 * h1) % N := by
          rw [Nat.add_mod ((x + d) % N + 2 * d), r5, ← Nat.add_mod]
        rw [r1, r2, r3, r4, r5, r6]
      rw [hL, hrew]
    rw [hsh, sumInt_swap]
    apply sumInt_congr; intro h1 _
    rw [sumInt_swap]
    apply sumInt_congr; intro y _
    dsimp only [G2]
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro d _
    grind
  -- Step 2: CS over `(h1, y)` eliminates `Δ1_f1`!
  let S1 := sumInt (List.range N) (fun h1 => sumInt (List.range N) (fun y => Δ1_f1 y h1 * G2 y h1))
  let S2 := sumInt (List.range N) (fun h1 => sumInt (List.range N) (fun y => G2 y h1 * G2 y h1))
  have hS1_nn : 0 ≤ S1 := by
    change 0 ≤ sumInt (List.range N) (fun h1 => sumInt (List.range N) (fun y => Δ1_f1 y h1 * G2 y h1))
    rw [← hS1_eq]
    exact sumInt_nonneg_of _ _ (fun x _ => hsq_nn (G1 x))
  have hcs2 : S1 ^ 2 ≤ (N : Int) ^ 2 * S2 := by
    let pairs := (List.range N).flatMap (fun h1 => (List.range N).map (fun y => (h1, y)))
    have hflat_sum : ∀ (w : Nat × Nat → Int),
        sumInt pairs w = sumInt (List.range N) (fun h1 => sumInt (List.range N) (fun y => w (h1, y))) := by
      intro w
      dsimp only [pairs]
      have hgen : ∀ (L1 L2 : List Nat),
          sumInt (L1.flatMap (fun h1 => L2.map (fun y => (h1, y)))) w =
          sumInt L1 (fun h1 => sumInt L2 (fun y => w (h1, y))) := by
        intro L1 L2
        induction L1 with
        | nil => rfl
        | cons a t ih =>
          rw [List.flatMap_cons, sumInt_append, sumInt_cons, ih, sumInt_map]
      exact hgen (List.range N) (List.range N)
    have h1 := sumInt_cauchy_schwarz pairs (fun p => Δ1_f1 p.2 p.1) (fun p => G2 p.2 p.1)
    rw [hflat_sum, hflat_sum, hflat_sum] at h1
    have hbd1 : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun y => Δ1_f1 y h1 * Δ1_f1 y h1)) ≤ (N : Int) ^ 2 := by
      have hle : sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun y => Δ1_f1 y h1 * Δ1_f1 y h1)) ≤
          sumInt (List.range N) (fun _ => sumInt (List.range N) (fun _ => (1 : Int))) := by
        apply sumInt_le_sumInt; intro h1 _
        apply sumInt_le_sumInt; intro y _
        dsimp only [Δ1_f1]
        have ha := hb1 (y % N)
        have hb := hb1 ((y + h1) % N)
        have hnn : 0 ≤ f1 (y % N) * f1 (y % N) := hsq_nn _
        have hprod : (f1 (y % N) * f1 (y % N)) * (f1 ((y + h1) % N) * f1 ((y + h1) % N)) ≤ 1 * 1 :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left hb hnn) (by omega)
        have heq : f1 (y % N) * f1 ((y + h1) % N) * (f1 (y % N) * f1 ((y + h1) % N)) =
            (f1 (y % N) * f1 (y % N)) * (f1 ((y + h1) % N) * f1 ((y + h1) % N)) := by grind
        omega
      simp only [sumInt_const_eq, List.length_range, Int.mul_one] at hle
      have hpow : ((N : Int) * (N : Int)) = (N : Int) ^ 2 := by simp [Int.pow_succ, Int.pow_zero]
      omega
    have hS2_nn : 0 ≤ S2 :=
      sumInt_nonneg_of _ _ (fun h1 _ => sumInt_nonneg_of _ _ (fun y _ => hsq_nn (G2 y h1)))
    exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_right hbd1 hS2_nn)
  -- Rewrite `S2` by expanding `G2(y, h1)^2`, shifting `d' = d + h2`, and setting `z = y + d`!
  let Δ2_f2 (z h1 h2 : Nat) : Int := Δ1_f2 z h1 * Δ1_f2 (z + h2) h1
  let Δ2_f3 (z h1 h2 : Nat) : Int := Δ1_f3 z h1 * Δ1_f3 (z + 2 * h2) h1
  let G3 (z h1 h2 : Nat) : Int := sumInt (List.range N) (fun d => Δ2_f3 (z + d) h1 h2)
  have hS2_eq : S2 =
      sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 =>
          sumInt (List.range N) (fun z => Δ2_f2 z h1 h2 * G3 z h1 h2))) := by
    dsimp only [S2]
    apply sumInt_congr; intro h1 _
    have hinner1 : sumInt (List.range N) (fun y => G2 y h1 * G2 y h1) =
        sumInt (List.range N) (fun y =>
          sumInt (List.range N) (fun d =>
            sumInt (List.range N) (fun h2 =>
              Δ2_f2 (y + d) h1 h2 * Δ2_f3 (y + 2 * d) h1 h2))) := by
      apply sumInt_congr; intro y _
      have hG2_mod : G2 y h1 = sumInt (List.range N) (fun d =>
          (fun t => Δ1_f2 (y + t) h1 * Δ1_f3 (y + 2 * t) h1) (d % N)) := by
        apply sumInt_congr; intro d hd; rw [Nat.mod_eq_of_lt (List.mem_range.mp hd)]
      have hsq := hsq_shift (fun t => Δ1_f2 (y + t) h1 * Δ1_f3 (y + 2 * t) h1)
      have hG2sq : G2 y h1 * G2 y h1 = (G2 y h1) ^ 2 := by simp [Int.pow_succ, Int.pow_zero]
      rw [hG2sq, hG2_mod, hsq]
      apply sumInt_congr; intro d hd
      apply sumInt_congr; intro h2 _
      have hdlt : d % N = d := Nat.mod_eq_of_lt (List.mem_range.mp hd)
      rw [hdlt]
      dsimp only [Δ2_f2, Δ2_f3, Δ1_f2, Δ1_f3]
      have e1 : (y + (d + h2) % N) % N = (y + d + h2) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have e2 : (y + (d + h2) % N + 2 * h1) % N = (y + d + h2 + 2 * h1) % N := by
        rw [Nat.add_mod (y + (d + h2) % N), e1, ← Nat.add_mod]
      have e3 : (y + 2 * ((d + h2) % N)) % N = (y + 2 * d + 2 * h2) % N := by
        rw [hmod_mul_add 2]; exact congrArg (· % N) (by omega)
      have e4 : (y + 2 * ((d + h2) % N) + 3 * h1) % N = (y + 2 * d + 2 * h2 + 3 * h1) % N := by
        rw [Nat.add_mod (y + 2 * ((d + h2) % N)), e3, ← Nat.add_mod]
      rw [e1, e2, e3, e4]; grind
    rw [hinner1]
    have hsw : sumInt (List.range N) (fun y =>
        sumInt (List.range N) (fun d =>
          sumInt (List.range N) (fun h2 => Δ2_f2 (y + d) h1 h2 * Δ2_f3 (y + 2 * d) h1 h2))) =
        sumInt (List.range N) (fun d =>
          sumInt (List.range N) (fun h2 =>
            sumInt (List.range N) (fun y => Δ2_f2 (y + d) h1 h2 * Δ2_f3 (y + 2 * d) h1 h2))) := by
      rw [sumInt_swap]; apply sumInt_congr; intro d _; rw [sumInt_swap]
    rw [hsw]
    have hsh2 : sumInt (List.range N) (fun d =>
        sumInt (List.range N) (fun h2 =>
          sumInt (List.range N) (fun y => Δ2_f2 (y + d) h1 h2 * Δ2_f3 (y + 2 * d) h1 h2))) =
        sumInt (List.range N) (fun d =>
          sumInt (List.range N) (fun h2 =>
            sumInt (List.range N) (fun z => Δ2_f2 z h1 h2 * Δ2_f3 (z + d) h1 h2))) := by
      apply sumInt_congr; intro d _
      apply sumInt_congr; intro h2 _
      have hrew := sumInt_range_shift hN d (fun z => Δ2_f2 z h1 h2 * Δ2_f3 (z + d) h1 h2)
      have hL : sumInt (List.range N) (fun y => Δ2_f2 (y + d) h1 h2 * Δ2_f3 (y + 2 * d) h1 h2) =
          sumInt (List.range N) (fun y => Δ2_f2 ((y + d) % N) h1 h2 * Δ2_f3 ((y + d) % N + d) h1 h2) := by
        apply sumInt_congr; intro y _
        dsimp only [Δ2_f2, Δ2_f3, Δ1_f2, Δ1_f3]
        have r1 : ((y + d) % N) % N = (y + d) % N := Nat.mod_mod _ _
        have r2 : ((y + d) % N + 2 * h1) % N = (y + d + 2 * h1) % N := hmod_add _ _
        have r3 : ((y + d) % N + h2) % N = (y + d + h2) % N := hmod_add _ _
        have r4 : ((y + d) % N + h2 + 2 * h1) % N = (y + d + h2 + 2 * h1) % N := by
          rw [Nat.add_mod ((y + d) % N + h2), r3, ← Nat.add_mod]
        have r5 : ((y + d) % N + d) % N = (y + 2 * d) % N := by
          rw [hmod_add]; exact congrArg (· % N) (by omega)
        have r6 : ((y + d) % N + d + 3 * h1) % N = (y + 2 * d + 3 * h1) % N := by
          rw [Nat.add_mod ((y + d) % N + d), r5, ← Nat.add_mod]
        have r7 : ((y + d) % N + d + 2 * h2) % N = (y + 2 * d + 2 * h2) % N := by
          rw [Nat.add_mod ((y + d) % N + d), r5, ← Nat.add_mod]
        have r8 : ((y + d) % N + d + 2 * h2 + 3 * h1) % N = (y + 2 * d + 2 * h2 + 3 * h1) % N := by
          rw [Nat.add_mod ((y + d) % N + d + 2 * h2), r7, ← Nat.add_mod]
        rw [r1, r2, r3, r4, r5, r6, r7, r8]
      rw [hL, hrew]
    rw [hsh2, sumInt_swap]
    apply sumInt_congr; intro h2 _
    rw [sumInt_swap]
    apply sumInt_congr; intro z _
    dsimp only [G3]
    rw [← sumInt_mul_left]
  -- Step 3: CS over `(h1, h2, z)` eliminates `Δ2_f2`!
  let S3 := sumInt (List.range N) (fun h1 =>
    sumInt (List.range N) (fun h2 =>
      sumInt (List.range N) (fun z => G3 z h1 h2 * G3 z h1 h2)))
  have hS2_nn : 0 ≤ S2 :=
    sumInt_nonneg_of _ _ (fun h1 _ => sumInt_nonneg_of _ _ (fun y _ => hsq_nn (G2 y h1)))
  have hcs3 : S2 ^ 2 ≤ (N : Int) ^ 3 * S3 := by
    let triples := (List.range N).flatMap (fun h1 =>
      (List.range N).flatMap (fun h2 => (List.range N).map (fun z => (h1, h2, z))))
    have hflat3 : ∀ (w : Nat × Nat × Nat → Int),
        sumInt triples w = sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun h2 => sumInt (List.range N) (fun z => w (h1, h2, z)))) := by
      intro w
      dsimp only [triples]
      have hgen : ∀ (L1 L2 L3 : List Nat),
          sumInt (L1.flatMap (fun h1 => L2.flatMap (fun h2 => L3.map (fun z => (h1, h2, z))))) w =
          sumInt L1 (fun h1 => sumInt L2 (fun h2 => sumInt L3 (fun z => w (h1, h2, z)))) := by
        intro L1 L2 L3
        induction L1 with
        | nil => rfl
        | cons a1 t1 ih1 =>
          rw [List.flatMap_cons, sumInt_append, sumInt_cons, ih1]
          congr 1
          clear ih1
          induction L2 with
          | nil => rfl
          | cons a2 t2 ih2 =>
            rw [List.flatMap_cons, sumInt_append, sumInt_cons, ih2, sumInt_map]
      exact hgen (List.range N) (List.range N) (List.range N)
    have h1 := sumInt_cauchy_schwarz triples (fun p => Δ2_f2 p.2.2 p.1 p.2.1) (fun p => G3 p.2.2 p.1 p.2.1)
    rw [hflat3, hflat3, hflat3, ← hS2_eq] at h1
    have hbd2 : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 =>
          sumInt (List.range N) (fun z => Δ2_f2 z h1 h2 * Δ2_f2 z h1 h2))) ≤ (N : Int) ^ 3 := by
      have hle : sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun h2 =>
            sumInt (List.range N) (fun z => Δ2_f2 z h1 h2 * Δ2_f2 z h1 h2))) ≤
          sumInt (List.range N) (fun _ => sumInt (List.range N) (fun _ =>
            sumInt (List.range N) (fun _ => (1 : Int)))) := by
        apply sumInt_le_sumInt; intro h1 _
        apply sumInt_le_sumInt; intro h2 _
        apply sumInt_le_sumInt; intro z _
        dsimp only [Δ2_f2, Δ1_f2]
        have hmul1 : ∀ u v : Int, u * u ≤ 1 → v * v ≤ 1 → (u * v) * (u * v) ≤ 1 := by
          intro u v hu hv
          have hnn : 0 ≤ u * u := hsq_nn u
          have hp := Int.mul_le_mul_of_nonneg_left hv hnn
          have heq : (u * v) * (u * v) = (u * u) * (v * v) := by grind
          omega
        exact hmul1 _ _ (hmul1 _ _ (hb2 _) (hb2 _)) (hmul1 _ _ (hb2 _) (hb2 _))
      simp only [sumInt_const_eq, List.length_range, Int.mul_one] at hle
      have hpow : (N : Int) * ((N : Int) * (N : Int)) = (N : Int) ^ 3 := by
        simp [Int.pow_succ, Int.pow_zero]; grind
      omega
    have hS3_nn : 0 ≤ S3 :=
      sumInt_nonneg_of _ _ (fun h1 _ => sumInt_nonneg_of _ _ (fun h2 _ =>
        sumInt_nonneg_of _ _ (fun z _ => hsq_nn (G3 z h1 h2))))
    exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_right hbd2 hS3_nn)
  -- Step 4: Identify `S3 = N * U3_pow8 N f3` using coprime scaling `3 * h1` and `2 * h2`!
  have hS3_eq : S3 = (N : Int) * U3_pow8 N f3 := by
    dsimp only [S3]
    have hG3_indep : ∀ h1 h2 z,
        G3 z h1 h2 = sumInt (List.range N) (fun x => Δ2_f3 x h1 h2) := by
      intro h1 h2 z
      dsimp only [G3]
      have hsh := sumInt_range_shift hN z (fun x => Δ2_f3 x h1 h2)
      have hL : sumInt (List.range N) (fun d => Δ2_f3 (z + d) h1 h2) =
          sumInt (List.range N) (fun d => Δ2_f3 ((d + z) % N) h1 h2) := by
        apply sumInt_congr; intro d _
        dsimp only [Δ2_f3, Δ1_f3]
        have c1 : (d + z) % N % N = (z + d) % N := by rw [Nat.mod_mod, Nat.add_comm]
        have c2 : ((d + z) % N + 3 * h1) % N = (z + d + 3 * h1) % N := by
          rw [hmod_add, Nat.add_comm d z]
        have c3 : ((d + z) % N + 2 * h2) % N = (z + d + 2 * h2) % N := by
          rw [hmod_add, Nat.add_comm d z]
        have c4 : ((d + z) % N + 2 * h2 + 3 * h1) % N = (z + d + 2 * h2 + 3 * h1) % N := by
          rw [Nat.add_mod ((d + z) % N + 2 * h2), c3, ← Nat.add_mod]
        rw [c1, c2, c3, c4]
      rw [hL, hsh]
    have hconst_z : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 =>
          sumInt (List.range N) (fun z => G3 z h1 h2 * G3 z h1 h2))) =
        (N : Int) * sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun h2 =>
            (sumInt (List.range N) (fun x => Δ2_f3 x h1 h2)) ^ 2)) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro h1 _
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro h2 _
      have heq : sumInt (List.range N) (fun z => G3 z h1 h2 * G3 z h1 h2) =
          sumInt (List.range N) (fun _ => (sumInt (List.range N) (fun x => Δ2_f3 x h1 h2)) ^ 2) := by
        apply sumInt_congr; intro z _
        rw [hG3_indep h1 h2 z]; simp [Int.pow_succ, Int.pow_zero]
      rw [heq, sumInt_const_eq, List.length_range]
    rw [hconst_z]
    congr 1
    let cubeSum (a b : Nat) : Int :=
      sumInt (List.range N) (fun x =>
        sumInt (List.range N) (fun h3 =>
          f3 (x % N) * f3 ((x + a) % N) * f3 ((x + b) % N) * f3 ((x + a + b) % N) *
          f3 ((x + h3) % N) * f3 ((x + a + h3) % N) * f3 ((x + b + h3) % N) *
          f3 ((x + a + b + h3) % N)))
    have hsq_cube : ∀ h1 h2,
        (sumInt (List.range N) (fun x => Δ2_f3 x h1 h2)) ^ 2 = cubeSum ((3 * h1) % N) ((2 * h2) % N) := by
      intro h1 h2
      have hmod_x : sumInt (List.range N) (fun x => Δ2_f3 x h1 h2) =
          sumInt (List.range N) (fun x => Δ2_f3 (x % N) h1 h2) :=
        sumInt_congr _ _ _ (fun x hx => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hx)])
      rw [hmod_x, hsq_shift (fun x => Δ2_f3 x h1 h2)]
      dsimp only [cubeSum, Δ2_f3, Δ1_f3]
      apply sumInt_congr; intro x _
      apply sumInt_congr; intro h3 _
      have hmc : ∀ a1 a2 b1 b2 : Nat,
          a1 % N = a2 % N → b1 % N = b2 % N → (a1 + b1) % N = (a2 + b2) % N := by
        intro a1 a2 b1 b2 ha hb; rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
      have m1 : (x % N) % N = x % N := Nat.mod_mod _ _
      have m2 : (x % N + 3 * h1) % N = (x + (3 * h1) % N) % N :=
        hmc _ _ _ _ (Nat.mod_mod _ _) (Nat.mod_mod _ _).symm
      have m3 : (x % N + 2 * h2) % N = (x + (2 * h2) % N) % N :=
        hmc _ _ _ _ (Nat.mod_mod _ _) (Nat.mod_mod _ _).symm
      have m4 : (x % N + 2 * h2 + 3 * h1) % N = (x + (3 * h1) % N + (2 * h2) % N) % N := by
        calc (x % N + 2 * h2 + 3 * h1) % N
            = (x + 2 * h2 + 3 * h1) % N := hmc _ _ _ _ (hmc _ _ _ _ (Nat.mod_mod _ _) rfl) rfl
          _ = (x + 3 * h1 + 2 * h2) % N := congrArg (· % N) (by omega)
          _ = (x + (3 * h1) % N + (2 * h2) % N) % N :=
              hmc _ _ _ _ (hmc _ _ _ _ rfl (Nat.mod_mod _ _).symm) (Nat.mod_mod _ _).symm
      have m5 : ((x + h3) % N) % N = (x + h3) % N := Nat.mod_mod _ _
      have m6 : ((x + h3) % N + 3 * h1) % N = (x + (3 * h1) % N + h3) % N := by
        calc ((x + h3) % N + 3 * h1) % N
            = (x + h3 + 3 * h1) % N := hmc _ _ _ _ (Nat.mod_mod _ _) rfl
          _ = (x + 3 * h1 + h3) % N := congrArg (· % N) (by omega)
          _ = (x + (3 * h1) % N + h3) % N :=
              hmc _ _ _ _ (hmc _ _ _ _ rfl (Nat.mod_mod _ _).symm) rfl
      have m7 : ((x + h3) % N + 2 * h2) % N = (x + (2 * h2) % N + h3) % N := by
        calc ((x + h3) % N + 2 * h2) % N
            = (x + h3 + 2 * h2) % N := hmc _ _ _ _ (Nat.mod_mod _ _) rfl
          _ = (x + 2 * h2 + h3) % N := congrArg (· % N) (by omega)
          _ = (x + (2 * h2) % N + h3) % N :=
              hmc _ _ _ _ (hmc _ _ _ _ rfl (Nat.mod_mod _ _).symm) rfl
      have m8 : ((x + h3) % N + 2 * h2 + 3 * h1) % N = (x + (3 * h1) % N + (2 * h2) % N + h3) % N := by
        calc ((x + h3) % N + 2 * h2 + 3 * h1) % N
            = (x + h3 + 2 * h2 + 3 * h1) % N :=
              hmc _ _ _ _ (hmc _ _ _ _ (Nat.mod_mod _ _) rfl) rfl
          _ = (x + 3 * h1 + 2 * h2 + h3) % N := congrArg (· % N) (by omega)
          _ = (x + (3 * h1) % N + (2 * h2) % N + h3) % N :=
              hmc _ _ _ _ (hmc _ _ _ _ (hmc _ _ _ _ rfl (Nat.mod_mod _ _).symm) (Nat.mod_mod _ _).symm) rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8]
      grind
    have hstep_cube : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 =>
          (sumInt (List.range N) (fun x => Δ2_f3 x h1 h2)) ^ 2)) =
        sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun h2 => cubeSum ((3 * h1) % N) ((2 * h2) % N))) := by
      apply sumInt_congr; intro h1 _
      apply sumInt_congr; intro h2 _
      exact hsq_cube h1 h2
    rw [hstep_cube]
    have hscale2 : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 => cubeSum ((3 * h1) % N) ((2 * h2) % N))) =
        sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun h2 => cubeSum ((3 * h1) % N) h2)) := by
      apply sumInt_congr; intro h1 _
      exact sumInt_range_mul_coprime hN hcop2 (fun b => cubeSum ((3 * h1) % N) b)
    rw [hscale2]
    have hscale3 : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 => cubeSum ((3 * h1) % N) h2)) =
        sumInt (List.range N) (fun h1 =>
          sumInt (List.range N) (fun h2 => cubeSum h1 h2)) :=
      sumInt_range_mul_coprime hN hcop3 (fun a => sumInt (List.range N) (fun h2 => cubeSum a h2))
    rw [hscale3]
    unfold U3_pow8
    dsimp only [cubeSum]
    have hswA : sumInt (List.range N) (fun h1 =>
        sumInt (List.range N) (fun h2 =>
          sumInt (List.range N) (fun x =>
            sumInt (List.range N) (fun h3 =>
              f3 (x % N) * f3 ((x + h1) % N) * f3 ((x + h2) % N) * f3 ((x + h1 + h2) % N) *
              f3 ((x + h3) % N) * f3 ((x + h1 + h3) % N) * f3 ((x + h2 + h3) % N) *
              f3 ((x + h1 + h2 + h3) % N))))) =
        sumInt (List.range N) (fun x =>
          sumInt (List.range N) (fun h1 =>
            sumInt (List.range N) (fun h2 =>
              sumInt (List.range N) (fun h3 =>
                f3 (x % N) * f3 ((x + h1) % N) * f3 ((x + h2) % N) * f3 ((x + h1 + h2) % N) *
                f3 ((x + h3) % N) * f3 ((x + h1 + h3) % N) * f3 ((x + h2 + h3) % N) *
                f3 ((x + h1 + h2 + h3) % N))))) := by
      have h1_sw : ∀ h1,
          sumInt (List.range N) (fun h2 =>
            sumInt (List.range N) (fun x =>
              sumInt (List.range N) (fun h3 =>
                f3 (x % N) * f3 ((x + h1) % N) * f3 ((x + h2) % N) * f3 ((x + h1 + h2) % N) *
                f3 ((x + h3) % N) * f3 ((x + h1 + h3) % N) * f3 ((x + h2 + h3) % N) *
                f3 ((x + h1 + h2 + h3) % N)))) =
          sumInt (List.range N) (fun x =>
            sumInt (List.range N) (fun h2 =>
              sumInt (List.range N) (fun h3 =>
                f3 (x % N) * f3 ((x + h1) % N) * f3 ((x + h2) % N) * f3 ((x + h1 + h2) % N) *
                f3 ((x + h3) % N) * f3 ((x + h1 + h3) % N) * f3 ((x + h2 + h3) % N) *
                f3 ((x + h1 + h2 + h3) % N)))) := fun h1 => sumInt_swap _ _ _
      rw [sumInt_congr _ _ _ (fun h1 _ => h1_sw h1)]
      exact sumInt_swap _ _ _
    rw [hswA]
    apply sumInt_congr; intro x hx
    apply sumInt_congr; intro h1 _
    apply sumInt_congr; intro h2 _
    apply sumInt_congr; intro h3 _
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hx)]
  -- Combine Steps 1–4 algebraically!
  have hpow2_le : ∀ a b : Int, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := by
    intro a b ha hab
    have hnn : 0 ≤ b := Int.le_trans ha hab
    have h1 := Int.mul_le_mul hab hab ha hnn
    simpa [Int.pow_succ, Int.pow_zero] using h1
  have hT2_nn : 0 ≤ (T4_asym N f0 f1 f2 f3) ^ 2 := int_sq_nonneg _
  have h1 : (T4_asym N f0 f1 f2 f3) ^ 2 ≤ (N : Int) * S1 := by
    rw [hS1_eq] at hcs1; exact hcs1
  have h2 : (T4_asym N f0 f1 f2 f3) ^ 4 ≤ (N : Int) ^ 2 * S1 ^ 2 := by
    have hsq := hpow2_le _ _ hT2_nn h1
    have hl : ((T4_asym N f0 f1 f2 f3) ^ 2) ^ 2 = (T4_asym N f0 f1 f2 f3) ^ 4 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have hr : ((N : Int) * S1) ^ 2 = (N : Int) ^ 2 * S1 ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have h3' : (T4_asym N f0 f1 f2 f3) ^ 4 ≤ (N : Int) ^ 4 * S2 := by
    have hN2_nn : (0 : Int) ≤ (N : Int) ^ 2 := int_sq_nonneg _
    have hm := Int.mul_le_mul_of_nonneg_left hcs2 hN2_nn
    have hN4 : (N : Int) ^ 2 * ((N : Int) ^ 2 * S2) = (N : Int) ^ 4 * S2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have hT4_nn : 0 ≤ (T4_asym N f0 f1 f2 f3) ^ 4 := by
    have hsq := int_sq_nonneg ((T4_asym N f0 f1 f2 f3) ^ 2)
    have hl : ((T4_asym N f0 f1 f2 f3) ^ 2) ^ 2 = (T4_asym N f0 f1 f2 f3) ^ 4 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have h4 : (T4_asym N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 8 * S2 ^ 2 := by
    have hsq := hpow2_le _ _ hT4_nn h3'
    have hl : ((T4_asym N f0 f1 f2 f3) ^ 4) ^ 2 = (T4_asym N f0 f1 f2 f3) ^ 8 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have hr : ((N : Int) ^ 4 * S2) ^ 2 = (N : Int) ^ 8 * S2 ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have h5 : (T4_asym N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 11 * S3 := by
    have hN8_nn : (0 : Int) ≤ (N : Int) ^ 8 := by
      have hsq := int_sq_nonneg ((N : Int) ^ 4)
      have hl : ((N : Int) ^ 4) ^ 2 = (N : Int) ^ 8 := by
        simp [Int.pow_succ, Int.pow_zero]; grind
      omega
    have hm := Int.mul_le_mul_of_nonneg_left hcs3 hN8_nn
    have hN11 : (N : Int) ^ 8 * ((N : Int) ^ 3 * S3) = (N : Int) ^ 11 * S3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  rw [hS3_eq] at h5
  have hN12 : (N : Int) ^ 11 * ((N : Int) * U3_pow8 N f3) = (N : Int) ^ 12 * U3_pow8 N f3 := by
    simp [Int.pow_succ, Int.pow_zero]; grind
  omega

/-! ## Section 5: Off-Diagonal 4-AP Avoidance Crowns (`p = 5` Overtake, All-Even `1/8`, All-`N ≥ 4` `≥ 1/196`) -/

/-- Exact cyclic nontrivial 4-AP count for an asymmetric quadruple `(A0, A1, A2, A3)` on `Z/NZ`. -/
def offDiag4APCount (N : Nat) (A0 A1 A2 A3 : Nat → Bool) : Nat :=
  sumNat (List.range N) (fun x =>
    sumNat (List.range N) (fun d =>
      if d != 0 && A0 x && A1 ((x + d) % N) && A2 ((x + 2 * d) % N) && A3 ((x + 3 * d) % N)
      then 1 else 0))

/-- Exact cyclic nontrivial 4-AP count for a single subset `A ⊆ Z/NZ`. -/
def diag4APCount (N : Nat) (A : Nat → Bool) : Nat := offDiag4APCount N A A A A

/-- **Theorem 4.5 (Exact First-Prime Strict Off-Diagonal 4-AP Overtake on `Z/5Z`: `90 > 81 = 3^4`):**
    Over `Z/5Z`:
    1. Every subset `A ⊆ Z/5Z` with `|A| ≥ 4` contains a nontrivial 4-AP (`r_4(Z/5Z) = 3`, `r_4^4 = 81`);
    2. The asymmetric quadruple `A0 = {0,1}`, `A1 = Z/5Z`, `A2 = {0,1,3}`, `A3 = {0,1,3}` has
       ZERO nontrivial 4-APs and product `|A0| * |A1| * |A2| * |A3| = 2 * 5 * 3 * 3 = 90 > 81`! -/
theorem offdiag_4ap_overtake_z5 :
    let A0 : Nat → Bool := fun x => x == 0 || x == 1
    let A1 : Nat → Bool := fun _ => true
    let A2 : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
    let A3 : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
    (∀ mask : Fin 32,
      let S : Nat → Bool := fun x => ((mask.val >>> x) &&& 1) == 1
      diag4APCount 5 S = 0 → cardRange 5 S ≤ 3) ∧
    offDiag4APCount 5 A0 A1 A2 A3 = 0 ∧
    cardRange 5 A0 * cardRange 5 A1 * cardRange 5 A2 * cardRange 5 A3 = 90 ∧
    90 > 3 ^ 4 := by
  decide

/-- **Theorem 4.6a (Universal All-Even-`N` Constant-Density `1/8` Off-Diagonal 4-AP Avoidance):**
    For EVERY `m ≥ 1` (`N = 2 * m`), the quadruple `(even, even, odd, all)` over `Z/(2m)Z`
    contains ZERO 4-APs (not even `d = 0`!) while achieving exact product density
      `8 * |A0| * |A1| * |A2| * |A3| = (2 * m) ^ 4`! -/
theorem offdiag_4ap_const_eighth_all_even (m : Nat) (_hm : 1 ≤ m) :
    let N := 2 * m
    let A0 : Nat → Bool := fun x => x % 2 == 0
    let A1 : Nat → Bool := fun x => x % 2 == 0
    let A2 : Nat → Bool := fun x => x % 2 == 1
    let A3 : Nat → Bool := fun _ => true
    (∀ x d, ¬ (A0 x = true ∧ A1 ((x + d) % N) = true ∧ A2 ((x + 2 * d) % N) = true ∧ A3 ((x + 3 * d) % N) = true)) ∧
    cardRange N A0 = m ∧ cardRange N A1 = m ∧ cardRange N A2 = m ∧ cardRange N A3 = 2 * m ∧
    8 * (cardRange N A0 * cardRange N A1 * cardRange N A2 * cardRange N A3) = N ^ 4 := by
  dsimp only
  have hmod2 : ∀ u, (u % (2 * m)) % 2 = u % 2 := fun u => by
    have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
    exact Nat.mod_mod_of_dvd u hdvd
  have hno : ∀ x d, ¬ ((x % 2 == 0) = true ∧ ((x + d) % (2 * m) % 2 == 0) = true ∧
      ((x + 2 * d) % (2 * m) % 2 == 1) = true ∧ true = true) := by
    intro x d ⟨h0, h1, h2, _⟩
    simp only [beq_iff_eq] at h0 h1 h2
    rw [hmod2] at h1 h2
    omega
  have heven_odd : ∀ k : Nat,
      cardRange (2 * k) (fun x => x % 2 == 0) = k ∧
      cardRange (2 * k) (fun x => x % 2 == 1) = k := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      unfold cardRange at ih ⊢
      have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2k, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      have hm0 : (2 * k) % 2 = 0 := by omega
      have hm1 : (2 * k + 1) % 2 = 1 := by omega
      simp [hm0, hm1, ih.1, ih.2]
  have hall : cardRange (2 * m) (fun _ => true) = 2 * m := by
    unfold cardRange
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]
  have ⟨he, ho⟩ := heven_odd m
  refine ⟨hno, he, he, ho, hall, ?_⟩
  rw [he, ho, hall]
  simp [Nat.pow_succ, Nat.pow_zero]; grind

/-- **Theorem 4.6b (Universal ALL-`N ≥ 4` Constant-Density `≥ 1/196` Cyclic Off-Diagonal 4-AP Avoidance):**
    For EVERY integer `N ≥ 4` (including EVERY odd prime `p ≥ 5` AND every composite!), setting `a = N / 4`:
    `A0 = [0, a)`, `A1 = [0, a)`, `A2 = [2a, N - a)`, `A3 = [0, N)` contains ZERO cyclic 4-APs
    in `Z/NZ` (not even `d = 0`!) while achieving universal constant product density
      `196 * |A0| * |A1| * |A2| * |A3| ≥ N ^ 4` (escaping Szemeredi `o(1)` decay across ALL `N ≥ 4`)! -/
theorem offdiag_4ap_const_196th_all_N (N : Nat) (hN : 4 ≤ N) :
    let a := N / 4
    let A0 : Nat → Bool := fun x => decide (x < a)
    let A1 : Nat → Bool := fun x => decide (x < a)
    let A2 : Nat → Bool := fun x => decide (2 * a ≤ x ∧ x < N - a)
    let A3 : Nat → Bool := fun _ => true
    (∀ x < N, ∀ d, ¬ (A0 x = true ∧ A1 ((x + d) % N) = true ∧ A2 ((x + 2 * d) % N) = true ∧ A3 ((x + 3 * d) % N) = true)) ∧
    cardRange N A0 = a ∧ cardRange N A1 = a ∧ cardRange N A2 = N - 3 * a ∧ cardRange N A3 = N ∧
    N ^ 4 ≤ 196 * (cardRange N A0 * cardRange N A1 * cardRange N A2 * cardRange N A3) := by
  dsimp only
  let a := N / 4
  have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr (by omega)
  have h4a : 4 * a ≤ N := Nat.mul_div_le N 4
  have h7a : N ≤ 7 * a := by
    have hrem : N % 4 < 4 := Nat.mod_lt N (by omega)
    have hdiv : 4 * a + N % 4 = N := Nat.div_add_mod N 4
    omega
  have hno : ∀ x < N, ∀ d, ¬ (decide (x < a) = true ∧ decide ((x + d) % N < a) = true ∧
      decide (2 * a ≤ (x + 2 * d) % N ∧ (x + 2 * d) % N < N - a) = true ∧ true = true) := by
    intro x hxN d ⟨h0, h1, h2, _⟩
    simp only [decide_eq_true_eq] at h0 h1 h2
    let y := (x + d) % N
    -- Notice `(x + 2 * d) + x = 2 * (x + d) ≡ 2 * y (mod N)`!
    let z := (x + 2 * d) % N
    have hcong : (z + x) % N = (2 * y) % N := by
      have hL : ((x + 2 * d) % N + x) % N = (2 * (x + d)) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact congrArg (· % N) (by omega)
      have hR : (2 * ((x + d) % N)) % N = (2 * (x + d)) % N := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      exact hL.trans hR.symm
    have h2y_lt : 2 * y < N := by omega
    rw [Nat.mod_eq_of_lt h2y_lt] at hcong
    have hzx_lt : z + x < N := by omega
    rw [Nat.mod_eq_of_lt hzx_lt] at hcong
    -- Now `z + x = 2 * y < 2 * a`, contradicting `2 * a ≤ z`!
    omega
  -- Compute exact cardinalities on `List.range N`!
  have hcard_lt : ∀ k ≤ N, cardRange N (fun x => decide (x < k)) = k := by
    intro k hk
    unfold cardRange
    have hiff : ∀ u, u ∈ (List.range N).filter (fun x => decide (x < k)) ↔ u ∈ List.range k := by
      intro u
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have heq := length_nodup_eq_of_mem_iff _ (List.range k) (List.nodup_range.filter _)
      List.nodup_range hiff
    simpa [List.length_range] using heq
  have hcard_int : cardRange N (fun x => decide (2 * a ≤ x ∧ x < N - a)) = N - 3 * a := by
    unfold cardRange
    let R := (List.range (N - 3 * a)).map (fun t => 2 * a + t)
    have hRnd : R.Nodup := nodup_map_of_inj_on _ _ List.nodup_range (fun i _ j _ h => by omega)
    have hiff : ∀ u, u ∈ (List.range N).filter (fun x => decide (2 * a ≤ x ∧ x < N - a)) ↔ u ∈ R := by
      intro u
      simp only [R, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hlo, hhi⟩
        exact ⟨u - 2 * a, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by omega, by omega, by omega⟩
    have heq := length_nodup_eq_of_mem_iff _ R (List.nodup_range.filter _) hRnd hiff
    simpa [R, List.length_map, List.length_range] using heq
  have hA0 : cardRange N (fun x => decide (x < a)) = a := hcard_lt a (by omega)
  have hA3 : cardRange N (fun _ => true) = N := by
    unfold cardRange
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]
  refine ⟨hno, hA0, hA0, hcard_int, hA3, ?_⟩
  rw [hA0, hcard_int, hA3]
  -- `N ≤ 7 * a` AND `N ≤ 4 * (N - 3 * a)` ⟹ `N^4 = N * N * N * N ≤ (7a) * (7a) * (4*(N-3a)) * N = 196 * a * a * (N - 3a) * N`!
  have h4rem : N ≤ 4 * (N - 3 * a) := by omega
  have hp1 : N * N ≤ (7 * a) * (7 * a) := Nat.mul_le_mul h7a h7a
  have hp2 : N * N ≤ (4 * (N - 3 * a)) * N := Nat.mul_le_mul_right N h4rem
  have hp3 := Nat.mul_le_mul hp1 hp2
  have hL : N ^ 4 = (N * N) * (N * N) := by simp [Nat.pow_succ, Nat.pow_zero]; grind
  have hR : 196 * (a * a * (N - 3 * a) * N) = ((7 * a) * (7 * a)) * ((4 * (N - 3 * a)) * N) := by grind
  omega

end FrontierSplit
