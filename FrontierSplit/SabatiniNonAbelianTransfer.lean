/-
  FrontierSplit/SabatiniNonAbelianTransfer.lean
  Pillar 3 (M18 Split): Universal Non-Abelian Subgroup-Coset Transfer, Class-2 Nilpotent
  Commutator Calculus & Order Bound (Sabatini arXiv:2611.14464), Unconditional Abelian-to-
  Non-Abelian Progression-Free Transfer on ALL Finite Heisenberg Groups Heis_3(Z/pZ) and
  ALL Dihedral Groups D_{2m}, and Exact S_3 eq-vs-prog Left-Coset Separation.

  Zero Mathlib, zero floats, zero `sorry`, zero `native_decide`, zero custom axioms.
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/
import FrontierSplit.Core

namespace FrontierSplit

/-! ## Section 1: Standalone Finite Group Algebra & Cardinality Helpers -/

/-- Standalone zero-Mathlib finite group structure on `Fin N`. -/
structure FinGroup (N : Nat) where
  op : Fin N → Fin N → Fin N
  one : Fin N
  inv : Fin N → Fin N
  mul_assoc : ∀ a b c : Fin N, op (op a b) c = op a (op b c)
  one_mul : ∀ a : Fin N, op one a = a
  mul_one : ∀ a : Fin N, op a one = a
  inv_mul : ∀ a : Fin N, op (inv a) a = one
  mul_inv : ∀ a : Fin N, op a (inv a) = one

namespace FinGroup

variable {N : Nat} (G : FinGroup N)

theorem mul_left_cancel {a b c : Fin N} (h : G.op a b = G.op a c) : b = c := by
  have h1 := congrArg (G.op (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : Fin N} (h : G.op a c = G.op b c) : a = b := by
  have h1 := congrArg (fun x => G.op x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_one : G.inv G.one = G.one := by
  have h : G.op (G.inv G.one) G.one = G.op G.one G.one := by
    rw [G.inv_mul, G.one_mul]
  exact G.mul_right_cancel h

theorem inv_inv (a : Fin N) : G.inv (G.inv a) = a := by
  have h : G.op (G.inv a) (G.inv (G.inv a)) = G.op (G.inv a) a := by
    rw [G.mul_inv, G.inv_mul]
  exact G.mul_left_cancel h

theorem inv_op (a b : Fin N) : G.inv (G.op a b) = G.op (G.inv b) (G.inv a) := by
  have h : G.op (G.op a b) (G.inv (G.op a b)) = G.op (G.op a b) (G.op (G.inv b) (G.inv a)) := by
    rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv, G.one_mul, G.mul_inv]
  exact G.mul_left_cancel h

/-- Natural power `g^m` in `FinGroup N`. -/
def gpow (G : FinGroup N) (g : Fin N) : Nat → Fin N
  | 0 => G.one
  | m + 1 => G.op (G.gpow g m) g

theorem gpow_zero (G : FinGroup N) (g : Fin N) : G.gpow g 0 = G.one := rfl

theorem gpow_one (G : FinGroup N) (g : Fin N) : G.gpow g 1 = g := by
  simp only [gpow, G.one_mul]

theorem gpow_succ (G : FinGroup N) (g : Fin N) (m : Nat) : G.gpow g (m + 1) = G.op (G.gpow g m) g := rfl

theorem gpow_add (G : FinGroup N) (g : Fin N) (m n : Nat) :
    G.gpow g (m + n) = G.op (G.gpow g m) (G.gpow g n) := by
  induction n with
  | zero => simp [gpow, G.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, gpow_succ, ih, G.mul_assoc, gpow_succ]

theorem gpow_succ_left (G : FinGroup N) (g : Fin N) (m : Nat) : G.gpow g (m + 1) = G.op g (G.gpow g m) := by
  have h := G.gpow_add g 1 m
  rw [Nat.add_comm] at h
  rw [h, G.gpow_one]

/-- List of all elements of `Fin N` in canonical order `0, 1, ..., N - 1`. -/
def allFin (N : Nat) : List (Fin N) := List.finRange N

theorem mem_allFin {N : Nat} (x : Fin N) : x ∈ allFin N := List.mem_finRange x

theorem nodup_allFin (N : Nat) : (allFin N).Nodup := List.nodup_finRange N

theorem length_allFin (N : Nat) : (allFin N).length = N := List.length_finRange

/-- Cardinality of a Boolean predicate on `Fin N`. -/
def cardFin {N : Nat} (S : Fin N → Bool) : Nat :=
  ((allFin N).filter S).length

theorem cardFin_eq_sumNat {N : Nat} (S : Fin N → Bool) :
    cardFin S = sumNat (allFin N) (fun x => if S x then 1 else 0) := by
  unfold cardFin
  generalize allFin N = L
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, sumNat_cons]
    cases S a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    · simp only [eq_self, ↓reduceIte, List.length_cons]; omega

/-- Bijection invariance of `sumNat` over `Fin N`. -/
theorem sumNat_allFin_bijection {N : Nat} (f : Fin N → Fin N) (g : Fin N → Fin N)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (w : Fin N → Nat) :
    sumNat (allFin N) (fun x => w (f x)) = sumNat (allFin N) w := by
  have hinj : ∀ a ∈ allFin N, ∀ b ∈ allFin N, f a = f b → a = b := by
    intro a _ b _ heq
    have := congrArg g heq
    rw [hgf a, hgf b] at this
    exact this
  have hndMap : ((allFin N).map f).Nodup := nodup_map_of_inj_on (allFin N) f (nodup_allFin N) hinj
  have hiff : ∀ y : Fin N, y ∈ (allFin N).map f ↔ y ∈ allFin N := by
    intro y
    constructor
    · intro _; exact mem_allFin y
    · intro _; exact List.mem_map.mpr ⟨g y, mem_allFin (g y), hfg y⟩
  have hperm := sumNat_nodup_perm_eq ((allFin N).map f) (allFin N) hndMap (nodup_allFin N) hiff w
  rw [← hperm]
  clear hperm hiff hndMap hinj
  generalize allFin N = L
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumNat_cons, ih]

end FinGroup

/-! ## Section 2: Universal Non-Abelian Subgroup-Coset Transfer (All `G`, All `H ≤ G`, All `k`) -/

/-- Subgroup predicate on `FinGroup N`. -/
structure IsSubgroup {N : Nat} (G : FinGroup N) (H : Fin N → Bool) : Prop where
  one_mem : H G.one = true
  mul_mem : ∀ a b, H a = true → H b = true → H (G.op a b) = true
  inv_mem : ∀ a, H a = true → H (G.inv a) = true

/-- Distinct non-abelian `k`-term progression-free predicate in `G`:
    no `x, d : Fin N` such that `d^1, ..., d^{k-1} ≠ 1` (all `k` terms pairwise distinct)
    and `x * d^i ∈ A` for all `0 ≤ i < k`. -/
def IsProgFree {N : Nat} (G : FinGroup N) (k : Nat) (A : Fin N → Bool) : Prop :=
  ∀ (x d : Fin N),
    (∀ r, 1 ≤ r → r < k → G.gpow d r ≠ G.one) →
    ¬ (∀ i, i < k → A (G.op x (G.gpow d i)) = true)

/-- Distinct `k`-AP-free predicate restricted to a subgroup `H ≤ G`:
    `B ⊆ H` and no `x ∈ H, d ∈ H` with `d^1, ..., d^{k-1} ≠ 1` has `x * d^i ∈ B` for all `i < k`. -/
def IsProgFreeIn {N : Nat} (G : FinGroup N) (H : Fin N → Bool) (k : Nat) (B : Fin N → Bool) : Prop :=
  (∀ x, B x = true → H x = true) ∧
  ∀ (x d : Fin N), H x = true → H d = true →
    (∀ r, 1 ≤ r → r < k → G.gpow d r ≠ G.one) →
    ¬ (∀ i, i < k → B (G.op x (G.gpow d i)) = true)

/-- **Theorem 3.1 (Universal Non-Abelian Subgroup-Coset Averaging Transfer):**
    For EVERY finite group `G : FinGroup N`, EVERY subgroup `H ≤ G`, EVERY `k ≥ 1`,
    and EVERY `k`-AP-free subset `A ⊆ G`:
    If every `k`-AP-free subset `B ⊆ H` obeys `|B| ≤ R_H`, then
      `|H| * |A| ≤ N * R_H`!
    (Zero coset choice, zero division, zero Mathlib — proved by exact double counting over `G × H`!) -/
theorem nonabelian_subgroup_coset_transfer {N : Nat} (G : FinGroup N)
    (H : Fin N → Bool) (_hH : IsSubgroup G H) (k R_H : Nat)
    (hbound : ∀ B : Fin N → Bool, IsProgFreeIn G H k B → FinGroup.cardFin B ≤ R_H)
    (A : Fin N → Bool) (hA : IsProgFree G k A) :
    FinGroup.cardFin H * FinGroup.cardFin A ≤ N * R_H := by
  let hList := (FinGroup.allFin N).filter H
  have hHlen : hList.length = FinGroup.cardFin H := rfl
  -- Double sum `S := ∑_{g ∈ G} ∑_{h ∈ H} 1_A(g * h)`
  -- Evaluation 1: swap sums and use right-multiplication bijection `g ↦ g * h`!
  have hlhs : sumNat (FinGroup.allFin N) (fun g => sumNat hList (fun h => if A (G.op g h) then 1 else 0)) =
      FinGroup.cardFin H * FinGroup.cardFin A := by
    rw [sumNat_swap]
    have hinner : ∀ h ∈ hList,
        sumNat (FinGroup.allFin N) (fun g => if A (G.op g h) then 1 else 0) = FinGroup.cardFin A := by
      intro h _
      rw [FinGroup.cardFin_eq_sumNat]
      exact FinGroup.sumNat_allFin_bijection (fun g => G.op g h) (fun u => G.op u (G.inv h))
        (fun u => by rw [G.mul_assoc, G.inv_mul, G.mul_one])
        (fun g => by rw [G.mul_assoc, G.mul_inv, G.mul_one])
        (fun x => if A x then 1 else 0)
    rw [sumNat_congr hList _ (fun _ => FinGroup.cardFin A) hinner, sumNat_const, hHlen]
  -- Evaluation 2: for each `g ∈ G`, the shifted slice `B_g(h) := H h && A (g * h)` is `k`-AP-free in `H`!
  have hrhs : sumNat (FinGroup.allFin N) (fun g => sumNat hList (fun h => if A (G.op g h) then 1 else 0)) ≤
      N * R_H := by
    have hslice : ∀ g ∈ FinGroup.allFin N,
        sumNat hList (fun h => if A (G.op g h) then 1 else 0) ≤ R_H := by
      intro g _
      let Bg : Fin N → Bool := fun h => H h && A (G.op g h)
      have hBg_free : IsProgFreeIn G H k Bg := by
        refine ⟨fun x hx => by simp [Bg] at hx; exact hx.1, ?_⟩
        intro x d _ _ hdist hall
        apply hA (G.op g x) d hdist
        intro i hi
        have hmem := hall i hi
        simp only [Bg, Bool.and_eq_true] at hmem
        rw [G.mul_assoc]
        exact hmem.2
      have hcard_eq : sumNat hList (fun h => if A (G.op g h) then 1 else 0) = FinGroup.cardFin Bg := by
        rw [FinGroup.cardFin_eq_sumNat]
        dsimp only [hList, Bg]
        clear hBg_free
        generalize FinGroup.allFin N = L
        induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, sumNat_cons]
          by_cases ha : H a = true
          · simp only [ha, Bool.true_and, ↓reduceIte, sumNat_cons, ih]
          · have haf : H a = false := Bool.eq_false_iff.mpr ha
            simp only [haf, Bool.false_eq_true, Bool.false_and, ↓reduceIte, Nat.zero_add]
            exact ih
      rw [hcard_eq]
      exact hbound Bg hBg_free
    calc sumNat (FinGroup.allFin N) (fun g => sumNat hList (fun h => if A (G.op g h) then 1 else 0))
        ≤ sumNat (FinGroup.allFin N) (fun _ => R_H) := sumNat_le_sumNat _ _ _ hslice
      _ = (FinGroup.allFin N).length * R_H := sumNat_const _ _
      _ = N * R_H := by rw [FinGroup.length_allFin]
  rw [← hlhs]
  exact hrhs

/-! ## Section 3: Class-2 Nilpotent Commutator Calculus & Sabatini (`arXiv:2611.14464`) Transfer -/

/-- Commutator `[x, y] := x⁻¹ y⁻¹ x y` (satisfying `x y = y x [x, y]`). -/
def comm {N : Nat} (G : FinGroup N) (x y : Fin N) : Fin N :=
  G.op (G.op (G.inv x) (G.inv y)) (G.op x y)

/-- Element `z` lies in the center `Z(G)`. -/
def InCenter {N : Nat} (G : FinGroup N) (z : Fin N) : Prop :=
  ∀ g : Fin N, G.op z g = G.op g z

/-- Nilpotency class `≤ 2`: every commutator `[x, y]` lies in the center `Z(G)` (`[G, G] ≤ Z(G)`). -/
def IsClass2 {N : Nat} (G : FinGroup N) : Prop :=
  ∀ x y : Fin N, InCenter G (comm G x y)

theorem op_eq_swap_comm {N : Nat} (G : FinGroup N) (x y : Fin N) :
    G.op x y = G.op (G.op y x) (comm G x y) := by
  unfold comm
  rw [← G.mul_assoc (G.op y x), ← G.mul_assoc (G.op y x) (G.inv x) (G.inv y),
      G.mul_assoc y x (G.inv x), G.mul_inv, G.mul_one, G.mul_inv, G.one_mul]

theorem comm_self {N : Nat} (G : FinGroup N) (x : Fin N) : comm G x x = G.one := by
  unfold comm
  rw [G.mul_assoc (G.inv x) (G.inv x), ← G.mul_assoc (G.inv x) x, G.inv_mul, G.one_mul, G.inv_mul]

theorem comm_one_left {N : Nat} (G : FinGroup N) (y : Fin N) : comm G G.one y = G.one := by
  unfold comm
  rw [G.inv_one, G.one_mul, G.one_mul, G.inv_mul]

theorem comm_one_right {N : Nat} (G : FinGroup N) (x : Fin N) : comm G x G.one = G.one := by
  unfold comm
  rw [G.inv_one, G.mul_one, G.mul_one, G.inv_mul]

theorem comm_eq_one_iff {N : Nat} (G : FinGroup N) (x y : Fin N) :
    comm G x y = G.one ↔ G.op x y = G.op y x := by
  constructor
  · intro h
    rw [op_eq_swap_comm G x y, h, G.mul_one]
  · intro h
    have h1 := op_eq_swap_comm G x y
    rw [h] at h1
    have h2 : G.op (G.op y x) G.one = G.op (G.op y x) (comm G x y) := by
      rw [G.mul_one]; exact h1
    exact (G.mul_left_cancel h2).symm

theorem comm_inv_swap {N : Nat} (G : FinGroup N) (x y : Fin N) :
    G.inv (comm G x y) = comm G y x := by
  unfold comm
  rw [G.inv_op, G.inv_op, G.inv_op, G.inv_inv, G.inv_inv]

/-- **Theorem 3.2a (Class-2 Left & Right Commutator Bimultiplicativity):**
    In any class-2 nilpotent group (`[G, G] ≤ Z(G)`):
    `[x₁ x₂, y] = [x₁, y] [x₂, y]` and `[x, y₁ y₂] = [x, y₁] [x, y₂]`! -/
theorem class2_comm_mul_left {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G) (x1 x2 y : Fin N) :
    comm G (G.op x1 x2) y = G.op (comm G x1 y) (comm G x2 y) := by
  -- Proof via `x₁ x₂ y = y x₁ x₂ [x₁ x₂, y]` vs commuting `y` past `x₂` then `x₁`!
  have h1 : G.op (G.op x1 x2) y = G.op (G.op y (G.op x1 x2)) (comm G (G.op x1 x2) y) :=
    op_eq_swap_comm G (G.op x1 x2) y
  have h2 : G.op (G.op x1 x2) y = G.op (G.op y (G.op x1 x2)) (G.op (comm G x1 y) (comm G x2 y)) := by
    calc G.op (G.op x1 x2) y
        = G.op x1 (G.op x2 y) := G.mul_assoc x1 x2 y
      _ = G.op x1 (G.op (G.op y x2) (comm G x2 y)) := by rw [op_eq_swap_comm G x2 y]
      _ = G.op (G.op x1 (G.op y x2)) (comm G x2 y) := (G.mul_assoc _ _ _).symm
      _ = G.op (G.op (G.op x1 y) x2) (comm G x2 y) := by rw [← G.mul_assoc x1 y x2]
      _ = G.op (G.op (G.op (G.op y x1) (comm G x1 y)) x2) (comm G x2 y) := by rw [op_eq_swap_comm G x1 y]
      _ = G.op (G.op (G.op y x1) (G.op (comm G x1 y) x2)) (comm G x2 y) := by rw [G.mul_assoc (G.op y x1)]
      _ = G.op (G.op (G.op y x1) (G.op x2 (comm G x1 y))) (comm G x2 y) := by rw [hc2 x1 y x2]
      _ = G.op (G.op (G.op (G.op y x1) x2) (comm G x1 y)) (comm G x2 y) := by rw [← G.mul_assoc (G.op y x1) x2]
      _ = G.op (G.op y (G.op x1 x2)) (G.op (comm G x1 y) (comm G x2 y)) := by
          rw [G.mul_assoc y x1 x2, G.mul_assoc]
  exact G.mul_left_cancel (h1.symm.trans h2)

theorem class2_comm_mul_right {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G) (x y1 y2 : Fin N) :
    comm G x (G.op y1 y2) = G.op (comm G x y1) (comm G x y2) := by
  have h1 := class2_comm_mul_left G hc2 y1 y2 x
  have h2 := congrArg G.inv h1
  rw [comm_inv_swap, G.inv_op, comm_inv_swap, comm_inv_swap] at h2
  rw [h2, hc2 x y2 (comm G x y1)]

theorem class2_comm_inv_left {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G) (x y : Fin N) :
    comm G (G.inv x) y = G.inv (comm G x y) := by
  have h := class2_comm_mul_left G hc2 (G.inv x) x y
  rw [G.inv_mul, comm_one_left] at h
  have h2 : G.op (comm G (G.inv x) y) (comm G x y) = G.op (G.inv (comm G x y)) (comm G x y) := by
    rw [← h, G.inv_mul]
  exact G.mul_right_cancel h2

theorem class2_comm_gpow_left {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G) (x y : Fin N) (m : Nat) :
    comm G (G.gpow x m) y = G.gpow (comm G x y) m := by
  induction m with
  | zero => exact comm_one_left G y
  | succ m ih =>
    rw [FinGroup.gpow_succ, class2_comm_mul_left G hc2, ih, FinGroup.gpow_succ]

theorem class2_inCenter_gpow {N : Nat} (G : FinGroup N) {z : Fin N} (hz : InCenter G z) (m : Nat) :
    InCenter G (G.gpow z m) := by
  induction m with
  | zero => intro g; rw [FinGroup.gpow_zero, G.one_mul, G.mul_one]
  | succ m ih =>
    intro g
    rw [FinGroup.gpow_succ, G.mul_assoc, hz g, ← G.mul_assoc, ih g, G.mul_assoc]

/-- **Theorem 3.2b (Class-2 Hall–Petresco Power Formula):**
    In EVERY class-2 nilpotent group `G`, for ALL `x, y ∈ G` and ALL `m : Nat`:
      `(x y)^m = x^m y^m [y, x]^{m(m-1)/2}`! -/
theorem class2_power_formula {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G) (x y : Fin N) (m : Nat) :
    G.gpow (G.op x y) m =
      G.op (G.op (G.gpow x m) (G.gpow y m)) (G.gpow (comm G y x) (m * (m - 1) / 2)) := by
  induction m with
  | zero => simp [FinGroup.gpow, G.one_mul]
  | succ m ih =>
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      cases m with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by grind
        rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have hcomm_ym : G.op (G.gpow y m) x = G.op (G.op x (G.gpow y m)) (G.gpow (comm G y x) m) := by
      rw [op_eq_swap_comm G (G.gpow y m) x, class2_comm_gpow_left G hc2 y x m]
    have hz1 : InCenter G (G.gpow (comm G y x) (m * (m - 1) / 2)) :=
      class2_inCenter_gpow G (hc2 y x) _
    have hz2 : InCenter G (G.gpow (comm G y x) m) :=
      class2_inCenter_gpow G (hc2 y x) _
    rw [FinGroup.gpow_succ, ih, Nat.add_sub_cancel, htri]
    calc G.op (G.op (G.op (G.gpow x m) (G.gpow y m)) (G.gpow (comm G y x) (m * (m - 1) / 2))) (G.op x y)
        = G.op (G.op (G.gpow x m) (G.gpow y m)) (G.op (G.gpow (comm G y x) (m * (m - 1) / 2)) (G.op x y)) :=
            G.mul_assoc _ _ _
      _ = G.op (G.op (G.gpow x m) (G.gpow y m)) (G.op (G.op x y) (G.gpow (comm G y x) (m * (m - 1) / 2))) := by
            rw [hz1 (G.op x y)]
      _ = G.op (G.op (G.op (G.gpow x m) (G.gpow y m)) (G.op x y)) (G.gpow (comm G y x) (m * (m - 1) / 2)) :=
            (G.mul_assoc _ _ _).symm
      _ = G.op (G.op (G.op (G.gpow x m) (G.op (G.gpow y m) x)) y) (G.gpow (comm G y x) (m * (m - 1) / 2)) := by
            rw [← G.mul_assoc (G.op (G.gpow x m) (G.gpow y m)) x y, G.mul_assoc (G.gpow x m) (G.gpow y m) x]
      _ = G.op (G.op (G.op (G.gpow x m) (G.op (G.op x (G.gpow y m)) (G.gpow (comm G y x) m))) y)
            (G.gpow (comm G y x) (m * (m - 1) / 2)) := by rw [hcomm_ym]
      _ = G.op (G.op (G.op (G.op (G.gpow x m) (G.op x (G.gpow y m))) (G.gpow (comm G y x) m)) y)
            (G.gpow (comm G y x) (m * (m - 1) / 2)) := by rw [← G.mul_assoc (G.gpow x m)]
      _ = G.op (G.op (G.op (G.gpow x m) (G.op x (G.gpow y m))) (G.op (G.gpow (comm G y x) m) y))
            (G.gpow (comm G y x) (m * (m - 1) / 2)) := by
            rw [G.mul_assoc (G.op (G.gpow x m) (G.op x (G.gpow y m))) (G.gpow (comm G y x) m) y]
      _ = G.op (G.op (G.op (G.gpow x m) (G.op x (G.gpow y m))) (G.op y (G.gpow (comm G y x) m)))
            (G.gpow (comm G y x) (m * (m - 1) / 2)) := by rw [hz2 y]
      _ = G.op (G.op (G.op (G.op (G.gpow x m) x) (G.op (G.gpow y m) y)) (G.gpow (comm G y x) m))
            (G.gpow (comm G y x) (m * (m - 1) / 2)) := by
            rw [← G.mul_assoc (G.gpow x m) x (G.gpow y m), ← G.mul_assoc _ y, G.mul_assoc (G.op (G.gpow x m) x)]
      _ = G.op (G.op (G.gpow x (m + 1)) (G.gpow y (m + 1)))
            (G.op (G.gpow (comm G y x) m) (G.gpow (comm G y x) (m * (m - 1) / 2))) := by
            rw [G.mul_assoc, FinGroup.gpow_succ, FinGroup.gpow_succ]
      _ = G.op (G.op (G.gpow x (m + 1)) (G.gpow y (m + 1)))
            (G.op (G.gpow (comm G y x) (m * (m - 1) / 2)) (G.gpow (comm G y x) m)) := by
            rw [hz2]
      _ = G.op (G.op (G.gpow x (m + 1)) (G.gpow y (m + 1)))
            (G.gpow (comm G y x) (m * (m - 1) / 2 + m)) := by
            rw [← G.gpow_add (comm G y x)]

/-- Subset `A` is a **self-centralizing abelian subgroup** (`C_G(A) = A`, satisfied by every
    maximal abelian subgroup of `G`!) generated by a finite list `gens` (meaning any element
    commuting with every `s ∈ gens` commutes with every `a ∈ A`). -/
structure SelfCentralizingAbelian {N : Nat} (G : FinGroup N) (A : Fin N → Bool)
    (gens : List (Fin N)) : Prop where
  isSub : IsSubgroup G A
  isAbelian : ∀ a b, A a = true → A b = true → G.op a b = G.op b a
  selfCent : ∀ g, (∀ a, A a = true → comm G g a = G.one) → A g = true
  genComm : ∀ g, (∀ s ∈ gens, comm G g s = G.one) → ∀ a, A a = true → comm G g a = G.one

/-- Exact count of length-`r` tuples drawn from a list `D` of length `|D|` equals `|D|^r`. -/
def tuplesOf {α : Type} (D : List α) : Nat → List (List α)
  | 0 => [[]]
  | r + 1 => D.flatMap (fun d => (tuplesOf D r).map (fun t => d :: t))

theorem tuplesOf_length {α : Type} (D : List α) (r : Nat) :
    (tuplesOf D r).length = D.length ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [tuplesOf, Nat.pow_succ]
    have hflat : ∀ (L : List α),
        (L.flatMap (fun d => (tuplesOf D r).map (fun t => d :: t))).length =
        L.length * (tuplesOf D r).length := by
      intro L
      induction L with
      | nil => simp
      | cons a t ihL =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          ihL, Nat.succ_mul]
        omega
    rw [hflat D, ih, Nat.mul_comm]

theorem mem_tuplesOf_iff {α : Type} {D : List α} :
    ∀ {r : Nat} {L : List α}, L ∈ tuplesOf D r ↔ L.length = r ∧ ∀ x ∈ L, x ∈ D := by
  intro r
  induction r with
  | zero =>
    intro L
    cases L with
    | nil => simp [tuplesOf]
    | cons a t => simp [tuplesOf]
  | succ r ih =>
    intro L
    simp only [tuplesOf, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨d, hd, t, ht, rfl⟩
      have ⟨hlen, hmem⟩ := ih.mp ht
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact hd
      | inr h => exact hmem x h
    · rintro ⟨hlen, hmem⟩
      cases L with
      | nil => simp at hlen
      | cons d t =>
        refine ⟨d, hmem d (List.mem_cons_self ..), t, ?_, rfl⟩
        exact ih.mpr ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem d hx)⟩

/-- **Theorem 3.2c (Class-2 Commutator Homomorphism Order Bound, Sabatini `arXiv:2611.14464`):**
    In EVERY class-2 nilpotent group `G : FinGroup N` whose commutators lie in `D : Fin N → Bool`,
    for ANY self-centralizing abelian subgroup `A` (`C_G(A) = A`) generated by `gens`:
      `N ≤ |A| * |D|^{gens.length}`!
    Proof: The map `Φ(g) := gens.map (comm G g)` lands in `tuplesOf D_list gens.length` (`|D|^r` buckets),
    and if `Φ(g1) = Φ(g2)` then `g2⁻¹ g1 ∈ C_G(A) = A`, so every fiber has cardinality `≤ |A|`! -/
theorem class2_commutator_order_bound {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G)
    (D A : Fin N → Bool) (gens : List (Fin N))
    (hD : ∀ x y : Fin N, D (comm G x y) = true)
    (hA : SelfCentralizingAbelian G A gens) :
    N ≤ FinGroup.cardFin A * (FinGroup.cardFin D) ^ gens.length := by
  let Dlist := (FinGroup.allFin N).filter D
  let buckets := tuplesOf Dlist gens.length
  let phi : Fin N → List (Fin N) := fun g => gens.map (fun s => comm G g s)
  have hphi_mem : ∀ g : Fin N, phi g ∈ buckets := by
    intro g
    apply (mem_tuplesOf_iff (D := Dlist)).mpr
    refine ⟨by simp [phi], fun x hx => ?_⟩
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_filter.mpr ⟨FinGroup.mem_allFin _, hD g s⟩
  -- Every fiber `{g ∈ G | phi g = b}` has size `≤ |A|`!
  have hfiber : ∀ b ∈ buckets,
      ((FinGroup.allFin N).filter (fun g => decide (phi g = b))).length ≤ FinGroup.cardFin A := by
    intro b _
    let fib := (FinGroup.allFin N).filter (fun g => decide (phi g = b))
    change fib.length ≤ FinGroup.cardFin A
    cases hfib : fib with
    | nil => exact Nat.zero_le _
    | cons g0 rest =>
      have hg0_mem : g0 ∈ fib := by rw [hfib]; exact List.mem_cons_self ..
      have hg0_eq : phi g0 = b := by simpa using (List.mem_filter.mp hg0_mem).2
      -- Map `g ∈ fib ↦ g0⁻¹ * g ∈ A` injectively!
      let shift : Fin N → Fin N := fun g => G.op (G.inv g0) g
      have hshift_in : ∀ g ∈ fib, shift g ∈ (FinGroup.allFin N).filter A := by
        intro g hg
        have hg_eq : phi g = b := by simpa using (List.mem_filter.mp hg).2
        have hpeq : phi g = phi g0 := hg_eq.trans hg0_eq.symm
        apply List.mem_filter.mpr
        refine ⟨FinGroup.mem_allFin _, hA.selfCent (shift g) (hA.genComm (shift g) ?_)⟩
        intro s hs
        -- Since `phi g = phi g0`, `comm G g s = comm G g0 s`, so `comm G (g0⁻¹ g) s = 1`!
        have hcomm_eq : comm G g s = comm G g0 s := by
          have hmap : ∀ (L : List (Fin N)),
              L.map (fun u => comm G g u) = L.map (fun u => comm G g0 u) →
              ∀ u ∈ L, comm G g u = comm G g0 u := by
            intro L
            induction L with
            | nil => intro _ _ h; cases h
            | cons a t ih =>
              intro hm u hu
              simp only [List.map_cons, List.cons.injEq] at hm
              cases List.mem_cons.mp hu with
              | inl h => subst h; exact hm.1
              | inr h => exact ih hm.2 u h
          exact hmap gens hpeq s hs
        dsimp only [shift]
        rw [class2_comm_mul_left G hc2 (G.inv g0) g s, class2_comm_inv_left G hc2 g0 s,
            hcomm_eq, G.inv_mul]
      have hshift_inj : ∀ g1 ∈ fib, ∀ g2 ∈ fib, shift g1 = shift g2 → g1 = g2 :=
        fun g1 _ g2 _ heq => G.mul_left_cancel heq
      have hnd_fib : fib.Nodup := (FinGroup.nodup_allFin N).filter _
      have hnd_map : (fib.map shift).Nodup := nodup_map_of_inj_on fib shift hnd_fib hshift_inj
      have hle := length_nodup_le_of_subset (fib.map shift) ((FinGroup.allFin N).filter A) hnd_map
        (fun x hx => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hshift_in g hg)
      rw [List.length_map] at hle
      rw [hfib] at hle
      exact hle
  -- Partition `allFin N` across `buckets`: `N ≤ ∑_{b ∈ buckets} |fiber b| ≤ |buckets| * |A|`!
  have hpart : (FinGroup.allFin N).length ≤
      sumNat buckets (fun b => ((FinGroup.allFin N).filter (fun g => decide (phi g = b))).length) := by
    have hcount : ∀ (L : List (Fin N)), (∀ g ∈ L, phi g ∈ buckets) →
        L.length ≤ sumNat buckets (fun b => (L.filter (fun g => decide (phi g = b))).length) := by
      intro L
      induction L with
      | nil => intro _; simp [sumNat]
      | cons a t ih =>
        intro hmem
        have hih := ih (fun g hg => hmem g (List.mem_cons_of_mem a hg))
        have haB : phi a ∈ buckets := hmem a (List.mem_cons_self ..)
        have hstep : sumNat buckets (fun b => ((a :: t).filter (fun g => decide (phi g = b))).length) =
            sumNat buckets (fun b => (t.filter (fun g => decide (phi g = b))).length) +
            sumNat buckets (fun b => if phi a = b then 1 else 0) := by
          rw [← sumNat_add]
          apply sumNat_congr
          intro b _
          simp only [List.filter_cons]
          by_cases h : phi a = b
          · simp [h]
          · simp [h]
        have hpos : 1 ≤ sumNat buckets (fun b => if phi a = b then 1 else 0) := by
          have hgen : ∀ (B : List (List (Fin N))), phi a ∈ B →
              1 ≤ sumNat B (fun b => if phi a = b then 1 else 0) := by
            intro B
            induction B with
            | nil => intro h; cases h
            | cons b0 rest ihB =>
              intro h
              simp only [sumNat_cons]
              cases List.mem_cons.mp h with
              | inl heq => subst heq; simp
              | inr hrest => have := ihB hrest; omega
          exact hgen buckets haB
        simp only [List.length_cons]
        omega
    exact hcount (FinGroup.allFin N) (fun g _ => hphi_mem g)
  have hsum_le : sumNat buckets (fun b => ((FinGroup.allFin N).filter (fun g => decide (phi g = b))).length) ≤
      buckets.length * FinGroup.cardFin A := by
    calc sumNat buckets (fun b => ((FinGroup.allFin N).filter (fun g => decide (phi g = b))).length)
        ≤ sumNat buckets (fun _ => FinGroup.cardFin A) := sumNat_le_sumNat buckets _ _ hfiber
      _ = buckets.length * FinGroup.cardFin A := sumNat_const _ _
  have hblen : buckets.length = (FinGroup.cardFin D) ^ gens.length := tuplesOf_length Dlist gens.length
  rw [FinGroup.length_allFin] at hpart
  rw [hblen, Nat.mul_comm] at hsum_le
  exact Nat.le_trans hpart hsum_le

/-- **Theorem 3.2d (Sabatini `arXiv:2611.14464` Class-2 Abelian-to-Non-Abelian Transfer):**
    In EVERY class-2 nilpotent group `G : FinGroup N` with commutator set `D` and self-centralizing
    abelian subgroup `A` generated by `gens`:
    1. Large abelian subgroup guarantee: `N ≤ |A| * |D|^{gens.length}`, AND
    2. Exact progression-free density transfer: for every `k ≥ 1` and every `k`-AP-free `S ⊆ G`,
       `|A| * |S| ≤ N * R_A` whenever every `k`-AP-free subset of abelian `A` has size `≤ R_A`! -/
theorem sabatini_class2_abelian_transfer {N : Nat} (G : FinGroup N) (hc2 : IsClass2 G)
    (D A : Fin N → Bool) (gens : List (Fin N))
    (hD : ∀ x y : Fin N, D (comm G x y) = true)
    (hA : SelfCentralizingAbelian G A gens)
    (k R_A : Nat)
    (hbound : ∀ B : Fin N → Bool, IsProgFreeIn G A k B → FinGroup.cardFin B ≤ R_A)
    (S : Fin N → Bool) (hS : IsProgFree G k S) :
    N ≤ FinGroup.cardFin A * (FinGroup.cardFin D) ^ gens.length ∧
    FinGroup.cardFin A * FinGroup.cardFin S ≤ N * R_A :=
  ⟨class2_commutator_order_bound G hc2 D A gens hD hA,
   nonabelian_subgroup_coset_transfer G A hA.isSub k R_A hbound S hS⟩

/-! ## Section 4: ALL Finite Heisenberg Groups `Heis_3(Z/pZ)` (`∀ p ≥ 2`, Class-2 Non-Abelian) -/

/-- Coordinates `(x, y, z) ∈ [0, p)^3` unpacked from `idx : Fin (p * p * p)`. -/
def heisX (p : Nat) (idx : Nat) : Nat := idx / (p * p)
def heisY (p : Nat) (idx : Nat) : Nat := (idx / p) % p
def heisZ (p : Nat) (idx : Nat) : Nat := idx % p

/-- Pack `(x, y, z) ∈ [0, p)^3` into `Nat < p * p * p`. -/
def heisPack (p x y z : Nat) : Nat := (x % p) * (p * p) + (y % p) * p + (z % p)

theorem heisPack_lt {p : Nat} (hp : 0 < p) (x y z : Nat) :
    heisPack p x y z < p * p * p := by
  unfold heisPack
  have hx : x % p < p := Nat.mod_lt x hp
  have hy : y % p < p := Nat.mod_lt y hp
  have hz : z % p < p := Nat.mod_lt z hp
  have h1 : (y % p) * p + z % p < p * p := by
    have : (y % p) * p + p ≤ p * p := by
      have hle : y % p + 1 ≤ p := by omega
      have hm := Nat.mul_le_mul_right p hle
      rw [Nat.add_mul, Nat.one_mul] at hm
      exact hm
    omega
  have h2 : (x % p) * (p * p) + p * p ≤ p * p * p := by
    have hle : x % p + 1 ≤ p := by omega
    have hm := Nat.mul_le_mul_right (p * p) hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hassoc : p * (p * p) = p * p * p := (Nat.mul_assoc p p p).symm
    omega
  omega

theorem mod_add_mod_left (p a b : Nat) : (a % p + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_add_mod_right (p a b : Nat) : (a + b % p) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_mul_mod_left (p a b : Nat) : (a % p * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod_mul_mod_right (p a b : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem heisX_pack {p : Nat} (hp : 0 < p) (x y z : Nat) :
    heisX p (heisPack p x y z) = x % p := by
  unfold heisX heisPack
  have hy : y % p < p := Nat.mod_lt y hp
  have hz : z % p < p := Nat.mod_lt z hp
  have hrem : (y % p) * p + z % p < p * p := by
    have hle : y % p + 1 ≤ p := by omega
    have hm := Nat.mul_le_mul_right p hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  rw [Nat.add_assoc, Nat.add_comm ((x % p) * (p * p)), Nat.add_mul_div_right _ _ hp2,
      Nat.div_eq_of_lt hrem, Nat.zero_add]

theorem heisY_pack {p : Nat} (hp : 0 < p) (x y z : Nat) :
    heisY p (heisPack p x y z) = y % p := by
  unfold heisY heisPack
  have hz : z % p < p := Nat.mod_lt z hp
  have h1 : (x % p) * (p * p) + (y % p) * p + z % p =
      z % p + ((x % p) * p + y % p) * p := by grind
  rw [h1, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hz, Nat.zero_add,
      Nat.add_comm ((x % p) * p), Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem heisZ_pack (p x y z : Nat) :
    heisZ p (heisPack p x y z) = z % p := by
  unfold heisZ heisPack
  have h1 : (x % p) * (p * p) + (y % p) * p + z % p =
      z % p + ((x % p) * p + y % p) * p := by grind
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem heisPack_unpack {p : Nat} {idx : Nat} (hlt : idx < p * p * p) :
    heisPack p (heisX p idx) (heisY p idx) (heisZ p idx) = idx := by
  unfold heisPack heisX heisY heisZ
  have hxlt : idx / (p * p) < p := Nat.div_lt_of_lt_mul hlt
  have hxm : idx / (p * p) % p = idx / (p * p) := Nat.mod_eq_of_lt hxlt
  have hym : (idx / p % p) % p = idx / p % p := Nat.mod_mod _ _
  have hzm : (idx % p) % p = idx % p := Nat.mod_mod _ _
  rw [hxm, hym, hzm]
  have hd1 : idx / (p * p) = (idx / p) / p := (Nat.div_div_eq_div_mul idx p p).symm
  have hd2 : p * (idx / p) + idx % p = idx := Nat.div_add_mod idx p
  have hd3 : p * ((idx / p) / p) + (idx / p) % p = idx / p := Nat.div_add_mod (idx / p) p
  rw [hd1]
  have halg : (idx / p / p) * (p * p) + (idx / p % p) * p + idx % p =
      p * (p * (idx / p / p) + idx / p % p) + idx % p := by grind
  rw [halg, hd3, hd2]

/-- Modular subtraction `(p - a % p) % p` satisfying `(a + negMod p a) % p = 0`. -/
def negMod (p a : Nat) : Nat := (p - a % p) % p

theorem add_negMod {p : Nat} (hp : 0 < p) (a : Nat) : (a + negMod p a) % p = 0 := by
  unfold negMod
  have hlt : a % p < p := Nat.mod_lt a hp
  rw [mod_add_mod_right, ← mod_add_mod_left]
  have hsum : a % p + (p - a % p) = p := Nat.add_sub_of_le (Nat.le_of_lt hlt)
  rw [hsum, Nat.mod_self]

theorem negMod_add {p : Nat} (hp : 0 < p) (a : Nat) : (negMod p a + a) % p = 0 := by
  rw [Nat.add_comm]; exact add_negMod hp a

/-- **Heisenberg Group `Heis_3(Z/pZ)`** on `Fin (p * p * p)` for EVERY modulus `p ≥ 2`!
    Law: `(x1, y1, z1) * (x2, y2, z2) = (x1 + x2, y1 + y2, z1 + z2 + x1 * y2) mod p`. -/
def heisGroup (p : Nat) (hp : 2 ≤ p) : FinGroup (p * p * p) where
  op a b :=
    let x1 := heisX p a.val; let y1 := heisY p a.val; let z1 := heisZ p a.val
    let x2 := heisX p b.val; let y2 := heisY p b.val; let z2 := heisZ p b.val
    ⟨heisPack p (x1 + x2) (y1 + y2) (z1 + z2 + x1 * y2), heisPack_lt (by omega) _ _ _⟩
  one := ⟨0, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)⟩
  inv a :=
    let x := heisX p a.val; let y := heisY p a.val; let z := heisZ p a.val
    ⟨heisPack p (negMod p x) (negMod p y) (negMod p z + x * y), heisPack_lt (by omega) _ _ _⟩
  mul_assoc a b c := by
    have hp0 : 0 < p := by omega
    apply Fin.ext
    dsimp only
    rw [heisX_pack hp0, heisY_pack hp0, heisZ_pack,
        heisX_pack hp0, heisY_pack hp0, heisZ_pack]
    unfold heisPack
    have hx : ((heisX p a.val + heisX p b.val) % p + heisX p c.val) % p =
        (heisX p a.val + (heisX p b.val + heisX p c.val) % p) % p := by
      rw [mod_add_mod_left, mod_add_mod_right, Nat.add_assoc]
    have hy : ((heisY p a.val + heisY p b.val) % p + heisY p c.val) % p =
        (heisY p a.val + (heisY p b.val + heisY p c.val) % p) % p := by
      rw [mod_add_mod_left, mod_add_mod_right, Nat.add_assoc]
    have hz : ((heisZ p a.val + heisZ p b.val + heisX p a.val * heisY p b.val) % p + heisZ p c.val +
        (heisX p a.val + heisX p b.val) % p * heisY p c.val) % p =
        (heisZ p a.val + (heisZ p b.val + heisZ p c.val + heisX p b.val * heisY p c.val) % p +
        heisX p a.val * ((heisY p b.val + heisY p c.val) % p)) % p := by
      have hL1 : ((heisZ p a.val + heisZ p b.val + heisX p a.val * heisY p b.val) % p + heisZ p c.val) % p =
          (heisZ p a.val + heisZ p b.val + heisX p a.val * heisY p b.val + heisZ p c.val) % p :=
        mod_add_mod_left p _ _
      have hL2 : ((heisX p a.val + heisX p b.val) % p * heisY p c.val) % p =
          ((heisX p a.val + heisX p b.val) * heisY p c.val) % p :=
        mod_mul_mod_left p _ _
      have hL : ((heisZ p a.val + heisZ p b.val + heisX p a.val * heisY p b.val) % p + heisZ p c.val +
          (heisX p a.val + heisX p b.val) % p * heisY p c.val) % p =
          (heisZ p a.val + heisZ p b.val + heisX p a.val * heisY p b.val + heisZ p c.val +
          (heisX p a.val + heisX p b.val) * heisY p c.val) % p := by
        rw [Nat.add_mod, hL1, hL2, ← Nat.add_mod]
      have hR1 : (heisZ p a.val + (heisZ p b.val + heisZ p c.val + heisX p b.val * heisY p c.val) % p) % p =
          (heisZ p a.val + (heisZ p b.val + heisZ p c.val + heisX p b.val * heisY p c.val)) % p :=
        mod_add_mod_right p _ _
      have hR2 : (heisX p a.val * ((heisY p b.val + heisY p c.val) % p)) % p =
          (heisX p a.val * (heisY p b.val + heisY p c.val)) % p :=
        mod_mul_mod_right p _ _
      have hR : (heisZ p a.val + (heisZ p b.val + heisZ p c.val + heisX p b.val * heisY p c.val) % p +
          heisX p a.val * ((heisY p b.val + heisY p c.val) % p)) % p =
          (heisZ p a.val + (heisZ p b.val + heisZ p c.val + heisX p b.val * heisY p c.val) +
          heisX p a.val * (heisY p b.val + heisY p c.val)) % p := by
        rw [Nat.add_mod, hR1, hR2, ← Nat.add_mod]
      rw [hL, hR]
      congr 1
      grind
    rw [hx, hy, hz]
  one_mul a := by
    apply Fin.ext
    dsimp only
    have h0x : heisX p 0 = 0 := by simp [heisX]
    have h0y : heisY p 0 = 0 := by simp [heisY]
    have h0z : heisZ p 0 = 0 := by simp [heisZ]
    rw [h0x, h0y, h0z]
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact heisPack_unpack a.isLt
  mul_one a := by
    apply Fin.ext
    dsimp only
    have h0x : heisX p 0 = 0 := by simp [heisX]
    have h0y : heisY p 0 = 0 := by simp [heisY]
    have h0z : heisZ p 0 = 0 := by simp [heisZ]
    rw [h0x, h0y, h0z]
    simp only [Nat.add_zero, Nat.mul_zero]
    exact heisPack_unpack a.isLt
  inv_mul a := by
    have hp0 : 0 < p := by omega
    apply Fin.ext
    dsimp only
    rw [heisX_pack hp0, heisY_pack hp0, heisZ_pack]
    unfold heisPack
    have hx : (negMod p (heisX p a.val) % p + heisX p a.val) % p = 0 := by
      rw [mod_add_mod_left]; exact negMod_add hp0 _
    have hy : (negMod p (heisY p a.val) % p + heisY p a.val) % p = 0 := by
      rw [mod_add_mod_left]; exact negMod_add hp0 _
    have hz : ((negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val) % p + heisZ p a.val +
        negMod p (heisX p a.val) % p * heisY p a.val) % p = 0 := by
      have h1a : ((negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val) % p + heisZ p a.val) % p =
          (negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val + heisZ p a.val) % p :=
        mod_add_mod_left p _ _
      have h1b : (negMod p (heisX p a.val) % p * heisY p a.val) % p =
          (negMod p (heisX p a.val) * heisY p a.val) % p :=
        mod_mul_mod_left p _ _
      have h1 : ((negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val) % p + heisZ p a.val +
          negMod p (heisX p a.val) % p * heisY p a.val) % p =
          ((negMod p (heisZ p a.val) + heisZ p a.val) +
          (negMod p (heisX p a.val) + heisX p a.val) * heisY p a.val) % p := by
        rw [Nat.add_mod, h1a, h1b, ← Nat.add_mod]
        congr 1; grind
      rw [h1, Nat.add_mod, negMod_add hp0, Nat.mul_mod, negMod_add hp0]
      simp
    rw [hx, hy, hz]; simp
  mul_inv a := by
    have hp0 : 0 < p := by omega
    apply Fin.ext
    dsimp only
    rw [heisX_pack hp0, heisY_pack hp0, heisZ_pack]
    unfold heisPack
    have hx : (heisX p a.val + negMod p (heisX p a.val) % p) % p = 0 := by
      rw [mod_add_mod_right]; exact add_negMod hp0 _
    have hy : (heisY p a.val + negMod p (heisY p a.val) % p) % p = 0 := by
      rw [mod_add_mod_right]; exact add_negMod hp0 _
    have hz : (heisZ p a.val + (negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val) % p +
        heisX p a.val * (negMod p (heisY p a.val) % p)) % p = 0 := by
      have h1a : (heisZ p a.val + (negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val) % p) % p =
          (heisZ p a.val + (negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val)) % p :=
        mod_add_mod_right p _ _
      have h1b : (heisX p a.val * (negMod p (heisY p a.val) % p)) % p =
          (heisX p a.val * negMod p (heisY p a.val)) % p :=
        mod_mul_mod_right p _ _
      have h1 : (heisZ p a.val + (negMod p (heisZ p a.val) + heisX p a.val * heisY p a.val) % p +
          heisX p a.val * (negMod p (heisY p a.val) % p)) % p =
          ((heisZ p a.val + negMod p (heisZ p a.val)) +
          heisX p a.val * (heisY p a.val + negMod p (heisY p a.val))) % p := by
        rw [Nat.add_mod, h1a, h1b, ← Nat.add_mod]
        congr 1; grind
      rw [h1, Nat.add_mod, add_negMod hp0, Nat.mul_mod, add_negMod hp0]
      simp
    rw [hx, hy, hz]; simp

/-- Every Heisenberg group `Heis_3(Z/pZ)` (`p ≥ 2`) is **class-2 nilpotent** (`[G, G] ≤ Z(G)`)! -/
theorem heisGroup_isClass2 (p : Nat) (hp : 2 ≤ p) : IsClass2 (heisGroup p hp) := by
  have hp0 : 0 < p := by omega
  intro a b g
  have hXY : heisX p (comm (heisGroup p hp) a b).val = 0 ∧
             heisY p (comm (heisGroup p hp) a b).val = 0 := by
    unfold comm heisGroup
    dsimp only
    rw [heisX_pack hp0, heisY_pack hp0, heisX_pack hp0, heisY_pack hp0,
        heisX_pack hp0, heisY_pack hp0, heisX_pack hp0, heisY_pack hp0,
        heisX_pack hp0, heisY_pack hp0]
    constructor
    · have h1a : (negMod p (heisX p a.val) % p + negMod p (heisX p b.val) % p) % p =
          (negMod p (heisX p a.val) + negMod p (heisX p b.val)) % p := by
        rw [mod_add_mod_left, mod_add_mod_right]
      have h : ((negMod p (heisX p a.val) % p + negMod p (heisX p b.val) % p) % p +
          (heisX p a.val + heisX p b.val) % p) % p =
          ((negMod p (heisX p a.val) + heisX p a.val) +
           (negMod p (heisX p b.val) + heisX p b.val)) % p := by
        rw [h1a, mod_add_mod_left, mod_add_mod_right]
        congr 1; grind
      rw [h, Nat.add_mod, negMod_add hp0, negMod_add hp0]; simp
    · have h1a : (negMod p (heisY p a.val) % p + negMod p (heisY p b.val) % p) % p =
          (negMod p (heisY p a.val) + negMod p (heisY p b.val)) % p := by
        rw [mod_add_mod_left, mod_add_mod_right]
      have h : ((negMod p (heisY p a.val) % p + negMod p (heisY p b.val) % p) % p +
          (heisY p a.val + heisY p b.val) % p) % p =
          ((negMod p (heisY p a.val) + heisY p a.val) +
           (negMod p (heisY p b.val) + heisY p b.val)) % p := by
        rw [h1a, mod_add_mod_left, mod_add_mod_right]
        congr 1; grind
      rw [h, Nat.add_mod, negMod_add hp0, negMod_add hp0]; simp
  obtain ⟨hcx, hcy⟩ := hXY
  generalize hc : comm (heisGroup p hp) a b = c at hcx hcy ⊢
  apply Fin.ext
  unfold heisGroup
  dsimp only
  rw [hcx, hcy]
  simp only [Nat.add_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_comm]

/-- Every Heisenberg group `Heis_3(Z/pZ)` (`p ≥ 2`) is **genuinely non-abelian**! -/
theorem heisGroup_nonabelian (p : Nat) (hp : 2 ≤ p) :
    ∃ a b : Fin (p * p * p), (heisGroup p hp).op a b ≠ (heisGroup p hp).op b a := by
  have hp0 : 0 < p := by omega
  let a : Fin (p * p * p) := ⟨heisPack p 1 0 0, heisPack_lt hp0 1 0 0⟩
  let b : Fin (p * p * p) := ⟨heisPack p 0 1 0, heisPack_lt hp0 0 1 0⟩
  refine ⟨a, b, ?_⟩
  intro heq
  have hval := congrArg (fun x : Fin (p * p * p) => heisZ p x.val) heq
  dsimp only [heisGroup, a, b] at hval
  rw [heisZ_pack, heisZ_pack,
      heisX_pack hp0, heisY_pack hp0, heisZ_pack,
      heisX_pack hp0, heisY_pack hp0, heisZ_pack] at hval
  have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h0m : 0 % p = 0 := Nat.zero_mod p
  rw [h1m, h0m] at hval
  simp only [Nat.zero_add, Nat.mul_one, Nat.zero_mul, Nat.mod_eq_of_lt (by omega : 1 < p),
    Nat.zero_mod] at hval
  exact Nat.one_ne_zero hval

/-- Canonical abelian subgroup `H_heis = {(0, y, z) : y, z ∈ Z/pZ} ≅ (Z/pZ)^2` of `Heis_3(Z/pZ)`. -/
def heisAbelianSub (p : Nat) (idx : Fin (p * p * p)) : Bool :=
  decide (heisX p idx.val = 0)

theorem heisAbelianSub_isSubgroup (p : Nat) (hp : 2 ≤ p) :
    IsSubgroup (heisGroup p hp) (heisAbelianSub p) := by
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [heisAbelianSub, heisGroup, heisX]
  · intro a b ha hb
    simp only [heisAbelianSub, decide_eq_true_eq] at ha hb ⊢
    dsimp only [heisGroup]
    rw [heisX_pack hp0, ha, hb]; simp
  · intro a ha
    simp only [heisAbelianSub, decide_eq_true_eq] at ha ⊢
    dsimp only [heisGroup]
    rw [heisX_pack hp0, ha]; simp [negMod]

theorem heisAbelianSub_isAbelian (p : Nat) (hp : 2 ≤ p) :
    ∀ a b, heisAbelianSub p a = true → heisAbelianSub p b = true →
      (heisGroup p hp).op a b = (heisGroup p hp).op b a := by
  intro a b ha hb
  simp only [heisAbelianSub, decide_eq_true_eq] at ha hb
  apply Fin.ext
  dsimp only [heisGroup]
  rw [ha, hb]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.add_comm]

/-- Clean exact cardinality `|H_heis| = p * p` via `List.val` injection! -/
theorem heisAbelianSub_card_exact (p : Nat) (hp : 2 ≤ p) :
    FinGroup.cardFin (heisAbelianSub p) = p * p := by
  have hp0 : 0 < p := by omega
  have hp2 : 0 < p * p := Nat.mul_pos hp0 hp0
  have hlt3 : p * p ≤ p * p * p := by
    have := Nat.mul_le_mul_left (p * p) (by omega : 1 ≤ p)
    simpa using this
  unfold FinGroup.cardFin
  let L := ((FinGroup.allFin (p * p * p)).filter (heisAbelianSub p)).map Fin.val
  have hLlen : L.length = ((FinGroup.allFin (p * p * p)).filter (heisAbelianSub p)).length :=
    List.length_map _
  have hLnd : L.Nodup :=
    nodup_map_of_inj_on _ Fin.val ((FinGroup.nodup_allFin _).filter _) (fun a _ b _ h => Fin.ext h)
  have hiff : ∀ n : Nat, n ∈ L ↔ n ∈ List.range (p * p) := by
    intro n
    simp only [L, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hx0⟩, rfl⟩
      have hxdiv : x.val / (p * p) = 0 := by simpa [heisAbelianSub, heisX] using hx0
      by_cases h : x.val < p * p
      · exact h
      · exfalso
        have h1 : 1 ≤ x.val / (p * p) := (Nat.le_div_iff_mul_le hp2).mpr (by rw [Nat.one_mul]; omega)
        omega
    · intro hlt
      refine ⟨⟨n, Nat.lt_of_lt_of_le hlt hlt3⟩, ⟨FinGroup.mem_allFin _, ?_⟩, rfl⟩
      simp [heisAbelianSub, heisX, Nat.div_eq_of_lt hlt]
  have heq := length_nodup_eq_of_mem_iff L (List.range (p * p)) hLnd List.nodup_range hiff
  rw [hLlen, List.length_range] at heq
  exact heq

/-- **Theorem 3.3 (Unconditional Sabatini Transfer on ALL Finite Heisenberg Groups `Heis_3(Z/pZ)`):**
    For EVERY `p ≥ 2` (in particular EVERY prime `p`), EVERY `k ≥ 1`, and EVERY `k`-AP-free subset
    `S ⊆ Heis_3(Z/pZ)`:
    If every `k`-AP-free subset of the abelian subgroup `H_heis ≅ (Z/pZ)^2` has size `≤ R`,
    then **`|S| ≤ p * R`** (`r_k(Heis_3(F_p)) ≤ p * r_k(F_p^2)`)! -/
theorem sabatini_heisenberg_all_moduli_transfer (p : Nat) (hp : 2 ≤ p) (k R : Nat)
    (hbound : ∀ B : Fin (p * p * p) → Bool,
      IsProgFreeIn (heisGroup p hp) (heisAbelianSub p) k B → FinGroup.cardFin B ≤ R)
    (S : Fin (p * p * p) → Bool) (hS : IsProgFree (heisGroup p hp) k S) :
    FinGroup.cardFin S ≤ p * R := by
  have htr := nonabelian_subgroup_coset_transfer (heisGroup p hp) (heisAbelianSub p)
    (heisAbelianSub_isSubgroup p hp) k R hbound S hS
  rw [heisAbelianSub_card_exact p hp] at htr
  have hmul : (p * p) * FinGroup.cardFin S ≤ (p * p) * (p * R) := by
    have hrew : p * p * p * R = (p * p) * (p * R) := by grind
    omega
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))

/-! ## Section 5: ALL Dihedral Groups `D_{2m}` (`∀ m ≥ 1`) & Exact `S_3` `eq`-vs-`prog` Separation -/

/-- **Dihedral Group `D_{2m}`** on `Fin (2 * m)` for EVERY `m ≥ 1`:
    - `0 ≤ idx < m` encodes rotation `r^idx`,
    - `m ≤ idx < 2 * m` encodes reflection `s * r^{idx - m}` (`r^a * s = s * r^{-a}`).
    Law:
    - `(r, 0) * (r', 0) = ((r + r') % m, 0)`
    - `(r, 0) * (r', 1) = ((r' + negMod m r) % m, 1)`  (`r^a * (s * r^b) = s * r^{b - a}`)
    - `(r, 1) * (r', 0) = ((r + r') % m, 1)`           (`(s * r^a) * r^b = s * r^{a + b}`)
    - `(r, 1) * (r', 1) = ((r' + negMod m r) % m, 0)`  (`(s * r^a) * (s * r^b) = r^{b - a}`)! -/
def dihOp (m : Nat) (a b : Nat) : Nat :=
  let ra := a % m
  let rb := b % m
  let fa := a / m
  let fb := b / m
  if fb == 0 then
    (if fa == 0 then 0 else m) + (ra + rb) % m
  else
    (if fa == 0 then m else 0) + (rb + negMod m ra) % m

def dihInv (m : Nat) (a : Nat) : Nat :=
  if a / m == 0 then negMod m (a % m) else a

theorem dihOp_lt {m : Nat} (hm : 0 < m) (a b : Nat) : dihOp m a b < 2 * m := by
  unfold dihOp
  dsimp only
  have h1 : (a % m + b % m) % m < m := Nat.mod_lt _ hm
  have h2 : (b % m + negMod m (a % m)) % m < m := Nat.mod_lt _ hm
  cases (b / m == 0) <;> cases (a / m == 0) <;>
    simp only [eq_self, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem dihInv_lt {m : Nat} (hm : 0 < m) {a : Nat} (ha : a < 2 * m) : dihInv m a < 2 * m := by
  unfold dihInv
  cases (a / m == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
  · simp only [eq_self, ↓reduceIte]; have : negMod m (a % m) < m := Nat.mod_lt _ hm; omega

theorem dih_negMod_mod (m x : Nat) : negMod m (x % m) = negMod m x := by
  unfold negMod; rw [Nat.mod_mod]

theorem dih_negMod_negMod {m : Nat} (hm : 0 < m) (x : Nat) :
    negMod m (negMod m x) = x % m := by
  unfold negMod
  by_cases hx : x % m = 0
  · simp [hx]
  · have hlt : x % m < m := Nat.mod_lt x hm
    have h1 : (m - x % m) % m = m - x % m := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_mod, h1]
    have h2 : m - (m - x % m) = x % m := by omega
    rw [h2, Nat.mod_eq_of_lt hlt]

theorem dih_negMod_add_distrib {m : Nat} (hm : 0 < m) (x y : Nat) :
    negMod m (x + y) = (negMod m x + negMod m y) % m := by
  have hsum : ((x + y) + (negMod m x + negMod m y)) % m = 0 := by
    have h1 : (x + y) + (negMod m x + negMod m y) = (x + negMod m x) + (y + negMod m y) := by grind
    rw [h1, Nat.add_mod, add_negMod hm, add_negMod hm]; simp
  have hsum2 : ((x + y) + negMod m (x + y)) % m = 0 := add_negMod hm (x + y)
  have hlt1 : negMod m (x + y) < m := Nat.mod_lt _ hm
  have hlt2 : (negMod m x + negMod m y) % m < m := Nat.mod_lt _ hm
  have hA : ((x + y) % m + negMod m (x + y)) % m = 0 := by
    rw [mod_add_mod_left]; exact hsum2
  have hB : ((x + y) % m + (negMod m x + negMod m y) % m) % m = 0 := by
    rw [mod_add_mod_left, mod_add_mod_right]; exact hsum
  have hxy : (x + y) % m < m := Nat.mod_lt _ hm
  by_cases hz : (x + y) % m = 0
  · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hA
    rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hlt2] at hB
    omega
  · have huniq : ∀ z, z < m → ((x + y) % m + z) % m = 0 → (x + y) % m + z = m := by
      intro z hzlt hmod
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hq1 : q = 1 := by
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          cases q' with
          | zero => rfl
          | succ q'' =>
            have hge : m * 2 ≤ m * (q'' + 1 + 1) := Nat.mul_le_mul_left m (by omega)
            omega
      subst hq1; omega
    have hA' := huniq _ hlt1 hA
    have hB' := huniq _ hlt2 hB
    omega

/-- Helper: any `x < 2 * m` (`m ≥ 1`) satisfies `x / m = 0 ∨ x / m = 1`. -/
theorem div_lt_two_of_lt_two_mul {m x : Nat} (hx : x < 2 * m) : x / m = 0 ∨ x / m = 1 := by
  have hlt : x / m < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
  generalize x / m = q at hlt ⊢
  omega

/-- Dihedral group `D_{2m}` as a `FinGroup (2 * m)` for EVERY `m ≥ 1`! -/
def dihedralGroup (m : Nat) (hm : 1 ≤ m) : FinGroup (2 * m) where
  op a b := ⟨dihOp m a.val b.val, dihOp_lt (by omega) a.val b.val⟩
  one := ⟨0, by omega⟩
  inv a := ⟨dihInv m a.val, dihInv_lt (by omega) a.isLt⟩
  mul_assoc a b c := by
    have hm0 : 0 < m := by omega
    apply Fin.ext
    dsimp only
    unfold dihOp
    have ha_div := div_lt_two_of_lt_two_mul a.isLt
    have hb_div := div_lt_two_of_lt_two_mul b.isLt
    have hc_div := div_lt_two_of_lt_two_mul c.isLt
    have hmod_m_add : ∀ x, (m + x % m) % m = x % m := fun x => by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
    have hdiv_m_add : ∀ x, (m + x % m) / m = 1 := fun x => by
      have h1 : m + x % m = x % m + 1 * m := by omega
      rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt (Nat.mod_lt x hm0), Nat.zero_add]
    have hdiv_0_add : ∀ x, (x % m) / m = 0 := fun x => Nat.div_eq_of_lt (Nat.mod_lt x hm0)
    have h10 : (1 == 0) = false := by decide
    rcases ha_div with ha | ha <;> rcases hb_div with hb | hb <;> rcases hc_div with hc | hc <;>
      simp only [ha, hb, hc, beq_self_eq_true, h10, Bool.false_eq_true, Nat.zero_add, ↓reduceIte,
        hmod_m_add, hdiv_m_add, hdiv_0_add, Nat.mod_mod]
    · -- (0, 0, 0)
      rw [mod_add_mod_left m (a.val % m + b.val % m), mod_add_mod_right m (a.val % m), Nat.add_assoc]
    · -- (0, 0, 1)
      rw [dih_negMod_mod, dih_negMod_add_distrib hm0,
          mod_add_mod_right m (c.val % m), mod_add_mod_left m (c.val % m + negMod m (b.val % m))]
      exact congrArg (fun x => m + x % m) (by omega)
    · -- (0, 1, 0)
      rw [mod_add_mod_left m (b.val % m + negMod m (a.val % m)),
          mod_add_mod_left m (b.val % m + c.val % m)]
      exact congrArg (fun x => m + x % m) (by omega)
    · -- (0, 1, 1)
      rw [dih_negMod_mod, dih_negMod_add_distrib hm0, dih_negMod_negMod hm0, Nat.mod_mod,
          mod_add_mod_right m (c.val % m), mod_add_mod_right m (a.val % m)]
      exact congrArg (· % m) (by omega)
    · -- (1, 0, 0)
      congr 1
      rw [mod_add_mod_left m (a.val % m + b.val % m), mod_add_mod_right m (a.val % m), Nat.add_assoc]
    · -- (1, 0, 1)
      rw [dih_negMod_mod, dih_negMod_add_distrib hm0,
          mod_add_mod_right m (c.val % m), mod_add_mod_left m (c.val % m + negMod m (b.val % m))]
      exact congrArg (· % m) (by omega)
    · -- (1, 1, 0)
      rw [mod_add_mod_left m (b.val % m + negMod m (a.val % m)),
          mod_add_mod_left m (b.val % m + c.val % m)]
      exact congrArg (· % m) (by omega)
    · -- (1, 1, 1)
      congr 1
      rw [dih_negMod_mod, dih_negMod_add_distrib hm0, dih_negMod_negMod hm0, Nat.mod_mod,
          mod_add_mod_right m (c.val % m), mod_add_mod_right m (a.val % m)]
      exact congrArg (· % m) (by omega)
  one_mul a := by
    have hm0 : 0 < m := by omega
    apply Fin.ext
    dsimp only
    unfold dihOp
    have h0m : 0 % m = 0 := Nat.zero_mod m
    have h0d : 0 / m = 0 := Nat.zero_div m
    have hneg0 : negMod m 0 = 0 := by simp [negMod]
    have hdivmod : m * (a.val / m) + a.val % m = a.val := Nat.div_add_mod a.val m
    rcases div_lt_two_of_lt_two_mul a.isLt with ha0 | ha1
    · rw [ha0, Nat.mul_zero, Nat.zero_add] at hdivmod
      simp only [h0m, h0d, ha0, beq_self_eq_true, ↓reduceIte, Nat.zero_add, hdivmod]
    · rw [ha1, Nat.mul_one] at hdivmod
      simp only [h0m, h0d, ha1, (by decide : (1 == 0) = false), Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, hneg0, Nat.add_zero, Nat.mod_mod, hdivmod]
  mul_one a := by
    have hm0 : 0 < m := by omega
    apply Fin.ext
    dsimp only
    unfold dihOp
    have h0m : 0 % m = 0 := Nat.zero_mod m
    have h0d : 0 / m = 0 := Nat.zero_div m
    have hdivmod : m * (a.val / m) + a.val % m = a.val := Nat.div_add_mod a.val m
    rcases div_lt_two_of_lt_two_mul a.isLt with ha0 | ha1
    · rw [ha0, Nat.mul_zero, Nat.zero_add] at hdivmod
      simp only [h0m, h0d, ha0, beq_self_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, hdivmod]
    · rw [ha1, Nat.mul_one] at hdivmod
      simp only [h0m, h0d, ha1, (by decide : (1 == 0) = false), Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, Nat.add_zero, Nat.mod_mod, hdivmod]
  inv_mul a := by
    have hm0 : 0 < m := by omega
    apply Fin.ext
    dsimp only
    unfold dihOp dihInv
    rcases div_lt_two_of_lt_two_mul a.isLt with ha0 | ha1
    · have hnd : negMod m (a.val % m) / m = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ hm0)
      have hnm : negMod m (a.val % m) % m = negMod m (a.val % m) := Nat.mod_eq_of_lt (Nat.mod_lt _ hm0)
      simp only [ha0, beq_self_eq_true, ↓reduceIte, hnd, hnm, Nat.zero_add]
      exact negMod_add hm0 (a.val % m)
    · simp only [ha1, (by decide : (1 == 0) = false), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact add_negMod hm0 (a.val % m)
  mul_inv a := by
    have hm0 : 0 < m := by omega
    apply Fin.ext
    dsimp only
    unfold dihOp dihInv
    rcases div_lt_two_of_lt_two_mul a.isLt with ha0 | ha1
    · have hnd : negMod m (a.val % m) / m = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ hm0)
      have hnm : negMod m (a.val % m) % m = negMod m (a.val % m) := Nat.mod_eq_of_lt (Nat.mod_lt _ hm0)
      simp only [ha0, beq_self_eq_true, ↓reduceIte, hnd, hnm, Nat.zero_add]
      exact add_negMod hm0 (a.val % m)
    · simp only [ha1, (by decide : (1 == 0) = false), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact add_negMod hm0 (a.val % m)

/-- Abelian cyclic rotation subgroup `C_m = {0, 1, ..., m - 1}` of `D_{2m}`. -/
def dihRotSub (m : Nat) (x : Fin (2 * m)) : Bool := decide (x.val < m)

theorem dihRotSub_isSubgroup (m : Nat) (hm : 1 ≤ m) :
    IsSubgroup (dihedralGroup m hm) (dihRotSub m) := by
  have hm0 : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact decide_eq_true hm0
  · intro a b ha hb
    simp only [dihRotSub, decide_eq_true_eq] at ha hb ⊢
    dsimp only [dihedralGroup]
    unfold dihOp
    have had : a.val / m = 0 := Nat.div_eq_of_lt ha
    have hbd : b.val / m = 0 := Nat.div_eq_of_lt hb
    simp only [had, hbd, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
    exact Nat.mod_lt _ hm0
  · intro a ha
    simp only [dihRotSub, decide_eq_true_eq] at ha ⊢
    dsimp only [dihedralGroup]
    unfold dihInv
    have had : a.val / m = 0 := Nat.div_eq_of_lt ha
    simp only [had, beq_self_eq_true, ↓reduceIte]
    exact Nat.mod_lt _ hm0

theorem dihRotSub_card (m : Nat) :
    FinGroup.cardFin (dihRotSub m) = m := by
  unfold FinGroup.cardFin
  let L := ((FinGroup.allFin (2 * m)).filter (dihRotSub m)).map Fin.val
  have hLlen : L.length = ((FinGroup.allFin (2 * m)).filter (dihRotSub m)).length := List.length_map _
  have hLnd : L.Nodup :=
    nodup_map_of_inj_on _ Fin.val ((FinGroup.nodup_allFin _).filter _) (fun a _ b _ h => Fin.ext h)
  have hiff : ∀ n : Nat, n ∈ L ↔ n ∈ List.range m := by
    intro n
    simp only [L, List.mem_map, List.mem_filter, dihRotSub, decide_eq_true_eq, List.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hlt; exact ⟨⟨n, by omega⟩, ⟨FinGroup.mem_allFin _, hlt⟩, rfl⟩
  have heq := length_nodup_eq_of_mem_iff L (List.range m) hLnd List.nodup_range hiff
  rw [hLlen, List.length_range] at heq
  exact heq

/-- **Theorem 3.4 (Unconditional Sabatini Transfer on ALL Dihedral Groups `D_{2m}`):**
    For EVERY `m ≥ 1`, EVERY `k ≥ 1`, and EVERY `k`-AP-free subset `S ⊆ D_{2m}`:
    If every `k`-AP-free subset of the cyclic subgroup `C_m ≅ Z/mZ` has size `≤ R`,
    then **`|S| ≤ 2 * R`** (`r_k(D_{2m}) ≤ 2 * r_k(Z/mZ)`)! -/
theorem sabatini_dihedral_all_m_transfer (m : Nat) (hm : 1 ≤ m) (k R : Nat)
    (hbound : ∀ B : Fin (2 * m) → Bool,
      IsProgFreeIn (dihedralGroup m hm) (dihRotSub m) k B → FinGroup.cardFin B ≤ R)
    (S : Fin (2 * m) → Bool) (hS : IsProgFree (dihedralGroup m hm) k S) :
    FinGroup.cardFin S ≤ 2 * R := by
  have htr := nonabelian_subgroup_coset_transfer (dihedralGroup m hm) (dihRotSub m)
    (dihRotSub_isSubgroup m hm) k R hbound S hS
  rw [dihRotSub_card m] at htr
  have hmul : m * FinGroup.cardFin S ≤ m * (2 * R) := by
    have hrew : 2 * m * R = m * (2 * R) := by grind
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ## Section 6: Exact Pure-Kernel `S_3 = D_6` `eq`-vs-`prog` Left-Coset Separation -/

/-- Number of nontrivial `eq` 3-APs (`x * y = z^2, x ≠ y`) inside subset `S ⊆ G`. -/
def eq3APCount {N : Nat} (G : FinGroup N) (S : Fin N → Bool) : Nat :=
  let elts := (FinGroup.allFin N).filter S
  sumNat elts (fun x =>
    sumNat elts (fun y =>
      if x != y && elts.any (fun z => G.op x y == G.op z z) then 1 else 0))

/-- Number of nontrivial distinct `prog` 3-APs (`(x, x*d, x*d^2)`, `d ≠ 1 ∧ d^2 ≠ 1`) inside `S ⊆ G`. -/
def prog3APCount {N : Nat} (G : FinGroup N) (S : Fin N → Bool) : Nat :=
  let elts := (FinGroup.allFin N).filter S
  sumNat elts (fun x =>
    sumNat (FinGroup.allFin N) (fun d =>
      if d != G.one && G.op d d != G.one &&
         S (G.op x d) && S (G.op x (G.op d d)) then 1 else 0))

/-- Left coset `s * A_3 = {3, 4, 5}` in `S_3 = D_6` (the 3 order-2 reflections/transpositions). -/
def s3ReflectionCoset (x : Fin 6) : Bool := decide (3 ≤ x.val)

/-- **Theorem 3.5 (Exact Pure-Kernel `S_3` `eq` vs `prog` Left-Coset Obstruction):**
    In `S_3 ≅ D_6` with subgroup `H = A_3 = {0, 1, 2}` and left coset `gH = {3, 4, 5}`:
    1. `H` has `6` `eq` 3-APs AND `6` `prog` 3-APs;
    2. Every `eq`-3-AP-free subset of `H` has size `≤ 2` (`r_3^eq(H) = 2`);
    3. The left coset `gH` has **ZERO** `eq` 3-APs (`|gH| = 3 > 2 = r_3^eq(H)` — refuting
       left-coset invariance for `eq` 3-APs!), while STILL containing **`6`** `prog` 3-APs
       (confirming left-coset invariance for `prog` 3-APs)! -/
theorem nonabelian_eq_vs_prog_left_coset_S3 :
    let G := dihedralGroup 3 (by decide)
    let H := dihRotSub 3
    let gH := s3ReflectionCoset
    eq3APCount G H = 6 ∧
    prog3APCount G H = 6 ∧
    eq3APCount G gH = 0 ∧
    prog3APCount G gH = 6 ∧
    FinGroup.cardFin H = 3 ∧
    FinGroup.cardFin gH = 3 ∧
    (∀ mask : Fin 8,
      let B : Fin 6 → Bool := fun x =>
        if x.val < 3 then ((mask.val >>> x.val) &&& 1) == 1 else false
      eq3APCount G B = 0 → FinGroup.cardFin B ≤ 2) := by
  decide

end FrontierSplit
