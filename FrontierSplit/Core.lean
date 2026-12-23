/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Zero-Mathlib Lean 4.36.0 core algebraic, combinatorial, summation, product,
and exact-integer Cauchy–Schwarz / Jensen / modular-arithmetic library (`Core.lean`).
-/

namespace FrontierSplit

/-! ## Section 1: Exact `Nat` and `Int` Finite List Sums & Products -/

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

def prodNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x * acc) 1

@[simp] theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl
@[simp] theorem sumNat_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumNat (a :: t) f = f a + sumNat t f := rfl

@[simp] theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl
@[simp] theorem sumInt_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    sumInt (a :: t) f = f a + sumInt t f := rfl

@[simp] theorem prodNat_nil {α : Type} (f : α → Nat) : prodNat [] f = 1 := rfl
@[simp] theorem prodNat_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    prodNat (a :: t) f = f a * prodNat t f := rfl

theorem sumNat_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumNat (l1 ++ l2) f = sumNat l1 f + sumNat l2 f := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_assoc]

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, Int.add_assoc]

theorem prodNat_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    prodNat (l1 ++ l2) f = prodNat l1 f * prodNat l2 f := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_assoc]

theorem sumNat_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumInt_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem prodNat_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : prodNat l f = prodNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodNat_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem prodNat_le_prodNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : prodNat l f ≤ prodNat l g := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons a t ih =>
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sumNat_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat l (fun x => c * f x) = c * sumNat l f := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat l (fun x => f x * c) = sumNat l f * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_mul]

theorem sumInt_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Int.add_mul]

theorem prodNat_mul {α : Type} (l : List α) (f g : α → Nat) :
    prodNat l (fun x => f x * g x) = prodNat l f * prodNat l g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [prodNat_cons, ih]
    grind

theorem prodNat_pow {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    prodNat l (fun x => f x ^ k) = (prodNat l f) ^ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_pow]

theorem prodNat_const_pow {α : Type} (l : List α) (c : Nat) (w : α → Nat) :
    prodNat l (fun x => c ^ w x) = c ^ sumNat l w := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.pow_add]

theorem prodNat_pos {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, 0 < f x) :
    0 < prodNat l f := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a t ih =>
    exact Nat.mul_pos (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem sumNat_zero {α : Type} (l : List α) : sumNat l (fun _ => 0) = 0 := by
  rw [sumNat_const, Nat.mul_zero]

theorem sumInt_zero {α : Type} (l : List α) : sumInt l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [sumInt_cons, ih, Int.add_zero]

theorem prodNat_one {α : Type} (l : List α) : prodNat l (fun _ => 1) = 1 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [prodNat_cons, ih, Nat.mul_one]

theorem sumNat_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumNat l1 (fun x => sumNat l2 (fun y => f x y)) =
    sumNat l2 (fun y => sumNat l1 (fun x => f x y)) := by
  induction l1 with
  | nil => simp only [sumNat_nil, sumNat_zero]
  | cons a t ih => simp only [sumNat_cons, ih, sumNat_add]

theorem sumInt_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumInt l1 (fun x => sumInt l2 (fun y => f x y)) =
    sumInt l2 (fun y => sumInt l1 (fun x => f x y)) := by
  induction l1 with
  | nil => simp only [sumInt_nil, sumInt_zero]
  | cons a t ih => simp only [sumInt_cons, ih, sumInt_add]

theorem prodNat_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    prodNat l1 (fun x => prodNat l2 (fun y => f x y)) =
    prodNat l2 (fun y => prodNat l1 (fun x => f x y)) := by
  induction l1 with
  | nil => simp only [prodNat_nil, prodNat_one]
  | cons a t ih => simp only [prodNat_cons, ih, prodNat_mul]

theorem sumNat_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumNat (l.map g) f = sumNat l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem prodNat_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    prodNat (l.map g) f = prodNat l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem sumNat_filter_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumNat (l.filter p) f + sumNat (l.filter (fun x => !p x)) f = sumNat l f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, sumNat_cons]
    cases p a <;> simp <;> omega

theorem sumNat_filter_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumNat (l.filter p) f = sumNat l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, sumNat_cons]
    cases p a <;> simp [ih]

theorem length_filter_eq_sumNat {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumNat l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, sumNat_cons]
    cases p a <;> simp [ih] <;> omega

theorem single_le_sumNat {α : Type} {l : List α} {x : α} (hx : x ∈ l) (f : α → Nat) :
    f x ≤ sumNat l f := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact Nat.le_add_right _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem sumNat_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    sumNat l f = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [sumNat_cons, Nat.add_eq_zero_iff, ih]
    constructor
    · intro ⟨ha, ht⟩ x hx
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact ha
      | inr h => exact ht x h
    · intro h
      exact ⟨h a (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem a hx)⟩

theorem sumInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    (sumNat l f : Int) = sumInt l (fun x => (f x : Int)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem sumInt_le_sumInt {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [sumInt_cons]; omega

theorem natAbs_sumInt_le {α : Type} (l : List α) (f : α → Int) :
    Int.natAbs (sumInt l f) ≤ sumNat l (fun x => Int.natAbs (f x)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumInt_cons, sumNat_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-! ## Section 2: Bijection Reindexing on Lists & `List.range N` -/

theorem sumNat_nodup_perm_eq {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Nat) :
    sumNat l1 f = sumNat l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b s =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h1
    have ha2 : a ∈ l2 := (hmem a).mp (List.mem_cons_self ..)
    have hsplit : sumNat l2 f = f a + sumNat (l2.erase a) f := by
      clear ih h1 hmem hnd
      induction l2 with
      | nil => cases ha2
      | cons b s ih2 =>
        have hnd2 := List.nodup_cons.mp h2
        simp only [sumNat_cons, List.erase_cons]
        by_cases hba : b == a
        · have heq : b = a := eq_of_beq hba
          subst heq; simp
        · have hne : b ≠ a := fun h => hba (by simp [h])
          have ha_s : a ∈ s := by
            cases List.mem_cons.mp ha2 with
            | inl h => exact absurd h.symm hne
            | inr h => exact h
          simp [hba, ih2 hnd2.2 ha_s]; omega
    rw [sumNat_cons, hsplit]
    have hnd_er : (l2.erase a).Nodup := h2.erase a
    have hmem_er : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      rw [h2.mem_erase_iff]
      constructor
      · intro hxt
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hxt)
        exact ⟨hne, (hmem x).mp (List.mem_cons_of_mem a hxt)⟩
      · intro ⟨hne, hxl2⟩
        cases List.mem_cons.mp ((hmem x).mpr hxl2) with
        | inl h => exact absurd h hne
        | inr h => exact h
    rw [ih (l2.erase a) hnd.2 hnd_er hmem_er]

theorem sumInt_nodup_perm_eq {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Int) :
    sumInt l1 f = sumInt l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b s =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h1
    have ha2 : a ∈ l2 := (hmem a).mp (List.mem_cons_self ..)
    have hsplit : sumInt l2 f = f a + sumInt (l2.erase a) f := by
      clear ih h1 hmem hnd
      induction l2 with
      | nil => cases ha2
      | cons b s ih2 =>
        have hnd2 := List.nodup_cons.mp h2
        simp only [sumInt_cons, List.erase_cons]
        by_cases hba : b == a
        · have heq : b = a := eq_of_beq hba
          subst heq; simp
        · have hne : b ≠ a := fun h => hba (by simp [h])
          have ha_s : a ∈ s := by
            cases List.mem_cons.mp ha2 with
            | inl h => exact absurd h.symm hne
            | inr h => exact h
          simp [hba, ih2 hnd2.2 ha_s]; omega
    rw [sumInt_cons, hsplit]
    have hnd_er : (l2.erase a).Nodup := h2.erase a
    have hmem_er : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      rw [h2.mem_erase_iff]
      constructor
      · intro hxt
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hxt)
        exact ⟨hne, (hmem x).mp (List.mem_cons_of_mem a hxt)⟩
      · intro ⟨hne, hxl2⟩
        cases List.mem_cons.mp ((hmem x).mpr hxl2) with
        | inl h => exact absurd h hne
        | inr h => exact h
    rw [ih (l2.erase a) hnd.2 hnd_er hmem_er]

theorem prodNat_nodup_perm_eq {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Nat) :
    prodNat l1 f = prodNat l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b s =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h1
    have ha2 : a ∈ l2 := (hmem a).mp (List.mem_cons_self ..)
    have hsplit : prodNat l2 f = f a * prodNat (l2.erase a) f := by
      clear ih h1 hmem hnd
      induction l2 with
      | nil => cases ha2
      | cons b s ih2 =>
        have hnd2 := List.nodup_cons.mp h2
        simp only [prodNat_cons, List.erase_cons]
        by_cases hba : b == a
        · have heq : b = a := eq_of_beq hba
          subst heq; simp
        · have hne : b ≠ a := fun h => hba (by simp [h])
          have ha_s : a ∈ s := by
            cases List.mem_cons.mp ha2 with
            | inl h => exact absurd h.symm hne
            | inr h => exact h
          simp [hba, ih2 hnd2.2 ha_s]
          exact Nat.mul_left_comm _ _ _
    rw [prodNat_cons, hsplit]
    have hnd_er : (l2.erase a).Nodup := h2.erase a
    have hmem_er : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      rw [h2.mem_erase_iff]
      constructor
      · intro hxt
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hxt)
        exact ⟨hne, (hmem x).mp (List.mem_cons_of_mem a hxt)⟩
      · intro ⟨hne, hxl2⟩
        cases List.mem_cons.mp ((hmem x).mpr hxl2) with
        | inl h => exact absurd h hne
        | inr h => exact h
    rw [ih (l2.erase a) hnd.2 hnd_er hmem_er]

theorem length_nodup_le_of_subset {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h1
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hlen_er : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hxt
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hxt)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hxt))
    have hle := ih (l2.erase a) hnd.2 hsub_t
    simp only [List.length_cons]
    omega

theorem length_nodup_eq_of_mem_iff {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length :=
  Nat.le_antisymm
    (length_nodup_le_of_subset l1 l2 h1 (fun x hx => (hmem x).mp hx))
    (length_nodup_le_of_subset l2 l1 h2 (fun x hx => (hmem x).mpr hx))

theorem nodup_map_of_inj_on {α β : Type} (l : List α) (π : α → β)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, π x = π y → x = y) : (l.map π).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd'.2 (fun x hx y hy heq => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) heq)⟩
    intro hmem
    obtain ⟨b, hbt, hpb⟩ := List.mem_map.mp hmem
    have hba : b = a := hinj b (List.mem_cons_of_mem a hbt) a (List.mem_cons_self ..) hpb
    exact hnd'.1 (hba ▸ hbt)

theorem sumNat_bij_range {N : Nat} (π : Nat → Nat)
    (himg : ∀ x < N, π x < N)
    (hinj : ∀ x < N, ∀ y < N, π x = π y → x = y)
    (hsurj : ∀ y < N, ∃ x < N, π x = y) (f : Nat → Nat) :
    sumNat (List.range N) (fun x => f (π x)) = sumNat (List.range N) f := by
  rw [← sumNat_map]
  apply sumNat_nodup_perm_eq
  · exact nodup_map_of_inj_on (List.range N) π List.nodup_range
      (fun x hx y hy heq => hinj x (List.mem_range.mp hx) y (List.mem_range.mp hy) heq)
  · exact List.nodup_range
  · intro y
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact himg x hx
    · intro hy; obtain ⟨x, hx, hpx⟩ := hsurj y hy; exact ⟨x, hx, hpx⟩

theorem sumInt_bij_range {N : Nat} (π : Nat → Nat)
    (himg : ∀ x < N, π x < N)
    (hinj : ∀ x < N, ∀ y < N, π x = π y → x = y)
    (hsurj : ∀ y < N, ∃ x < N, π x = y) (f : Nat → Int) :
    sumInt (List.range N) (fun x => f (π x)) = sumInt (List.range N) f := by
  rw [← sumInt_map]
  apply sumInt_nodup_perm_eq
  · exact nodup_map_of_inj_on (List.range N) π List.nodup_range
      (fun x hx y hy heq => hinj x (List.mem_range.mp hx) y (List.mem_range.mp hy) heq)
  · exact List.nodup_range
  · intro y
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact himg x hx
    · intro hy; obtain ⟨x, hx, hpx⟩ := hsurj y hy; exact ⟨x, hx, hpx⟩

theorem sumNat_range_shift {N : Nat} (hN : 0 < N) (s : Nat) (f : Nat → Nat) :
    sumNat (List.range N) (fun x => f ((x + s) % N)) = sumNat (List.range N) f := by
  apply sumNat_bij_range (fun x => (x + s) % N)
  · intro x _; exact Nat.mod_lt _ hN
  · intro x hx y hy heq
    have h1 : ((x + s) % N + (N - s % N)) % N = x := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs := Nat.mod_lt s hN
      have hd : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
      have hsum : x + s + (N - s % N) = x + N * (s / N + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have h2 : ((y + s) % N + (N - s % N)) % N = y := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs := Nat.mod_lt s hN
      have hd : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
      have hsum : y + s + (N - s % N) = y + N * (s / N + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    rw [← h1, ← h2, heq]
  · intro y hy
    refine ⟨(y + (N - s % N)) % N, Nat.mod_lt _ hN, ?_⟩
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hs := Nat.mod_lt s hN
    have hd : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
    have hsum : y + (N - s % N) + s = y + N * (s / N + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem sumInt_range_shift {N : Nat} (hN : 0 < N) (s : Nat) (f : Nat → Int) :
    sumInt (List.range N) (fun x => f ((x + s) % N)) = sumInt (List.range N) f := by
  apply sumInt_bij_range (fun x => (x + s) % N)
  · intro x _; exact Nat.mod_lt _ hN
  · intro x hx y hy heq
    have h1 : ((x + s) % N + (N - s % N)) % N = x := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs := Nat.mod_lt s hN
      have hd : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
      have hsum : x + s + (N - s % N) = x + N * (s / N + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have h2 : ((y + s) % N + (N - s % N)) % N = y := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs := Nat.mod_lt s hN
      have hd : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
      have hsum : y + s + (N - s % N) = y + N * (s / N + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    rw [← h1, ← h2, heq]
  · intro y hy
    refine ⟨(y + (N - s % N)) % N, Nat.mod_lt _ hN, ?_⟩
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hs := Nat.mod_lt s hN
    have hd : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
    have hsum : y + (N - s % N) + s = y + N * (s / N + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-! ## Section 3: Exact Integer Cauchy–Schwarz & Weighted Jensen -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Int.mul_nonneg hnx hnx

theorem cauchy_schwarz_int {α : Type} (l : List α) (f g : α → Int) :
    (sumInt l (fun x => f x * g x)) ^ 2 ≤
    sumInt l (fun x => f x ^ 2) * sumInt l (fun x => g x ^ 2) := by
  have hlagrange :
      2 * (sumInt l (fun x => f x ^ 2) * sumInt l (fun x => g x ^ 2) -
           (sumInt l (fun x => f x * g x)) ^ 2) =
      sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) := by
    have hexp : ∀ x : α,
        sumInt l (fun y => (f x * g y - f y * g x) ^ 2) =
        f x ^ 2 * sumInt l (fun y => g y ^ 2) +
        g x ^ 2 * sumInt l (fun y => f y ^ 2) -
        2 * (f x * g x) * sumInt l (fun y => f y * g y) := by
      intro x
      have hpt : ∀ y : α,
          (f x * g y - f y * g x) ^ 2 =
          (f x ^ 2 * g y ^ 2 + g x ^ 2 * f y ^ 2) - 2 * (f x * g x) * (f y * g y) := by
        intro y; grind
      rw [sumInt_congr l _ _ (fun y _ => hpt y)]
      rw [sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr l _ _ (fun x _ => hexp x)]
    rw [sumInt_sub, sumInt_add, sumInt_mul_right, sumInt_mul_right, sumInt_mul_right]
    rw [sumInt_mul_left 2]
    grind
  have hnonneg : 0 ≤ sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) := by
    rw [← sumInt_zero l]
    apply sumInt_le_sumInt; intro x _
    rw [← sumInt_zero l]
    apply sumInt_le_sumInt; intro y _
    exact int_sq_nonneg (f x * g y - f y * g x)
  omega

theorem cauchy_schwarz_nat {α : Type} (l : List α) (f g : α → Nat) :
    (sumNat l (fun x => f x * g x)) ^ 2 ≤
    sumNat l (fun x => f x ^ 2) * sumNat l (fun x => g x ^ 2) := by
  have h := cauchy_schwarz_int l (fun x => (f x : Int)) (fun x => (g x : Int))
  have h1 : (sumNat l (fun x => f x * g x) : Int) = sumInt l (fun x => (f x : Int) * (g x : Int)) := by
    rw [sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  have h2 : (sumNat l (fun x => f x ^ 2) : Int) = sumInt l (fun x => (f x : Int) ^ 2) := by
    rw [sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  have h3 : (sumNat l (fun x => g x ^ 2) : Int) = sumInt l (fun x => (g x : Int) ^ 2) := by
    rw [sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  rw [← h1, ← h2, ← h3] at h
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_pow, Int.natCast_mul] using h)

theorem sumNat_sq_le_length_mul {α : Type} (l : List α) (f : α → Nat) :
    (sumNat l f) ^ 2 ≤ l.length * sumNat l (fun x => f x ^ 2) := by
  have h := cauchy_schwarz_nat l (fun _ => 1) f
  have h1 : sumNat l (fun x => 1 * f x) = sumNat l f :=
    sumNat_congr l _ _ (fun x _ => Nat.one_mul (f x))
  have h2 : sumNat l (fun _ => 1 ^ 2) = l.length := by
    rw [sumNat_const, Nat.mul_one]
  rw [h1, h2] at h
  exact h

/-- Elementary primality predicate on `Nat` (choice-free decidable!). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d * d ≤ p → p % d ≠ 0

theorem prime_dvd_mul_iff {p a b : Nat} (hp : IsPrime p) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b := by
  have hp2 : 2 ≤ p := hp.1
  constructor
  · intro hd
    by_cases ha : p ∣ a
    · exact Or.inl ha
    · right
      have hcop : Nat.gcd p a = 1 := by
        have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
        have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        have hgpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by omega : 0 < p)
        by_cases h1 : Nat.gcd p a = 1
        · exact h1
        · by_cases hgp : Nat.gcd p a = p
          · rw [hgp] at hga; exact absurd hga ha
          · exfalso
            let g := Nat.gcd p a
            have hg2 : 2 ≤ g := by omega
            have hglt : g < p := by
              have hle : g ≤ p := Nat.le_of_dvd (by omega) hgd
              omega
            obtain ⟨q, hq⟩ := hgd
            have hq2 : 2 ≤ q := by
              by_cases hq0 : q = 0
              · rw [hq0, Nat.mul_zero] at hq; omega
              · by_cases hq1 : q = 1
                · rw [hq1, Nat.mul_one] at hq; exact absurd hq.symm hgp
                · omega
            by_cases hsq : g * g ≤ p
            · exact hp.2 g hg2 hsq (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
            · have hqsq : q * q ≤ p := by
                have hgt : p < g * g := Nat.lt_of_not_le hsq
                have hqg : q < g := by
                  apply Decidable.byContradiction
                  intro hnot
                  have hle : g ≤ q := Nat.le_of_not_lt hnot
                  have hmul : g * g ≤ g * q := Nat.mul_le_mul_left g hle
                  rw [← hq] at hmul; omega
                calc q * q ≤ g * q := Nat.mul_le_mul_right q (Nat.le_of_lt hqg)
                  _ = p := hq.symm
              exact hp.2 q hq2 hqsq (Nat.mod_eq_zero_of_dvd ⟨g, by rw [Nat.mul_comm]; exact hq⟩)
      exact (Nat.Coprime.dvd_of_dvd_mul_left hcop hd)
  · rintro (ha | hb)
    · exact Nat.dvd_trans ha (Nat.dvd_mul_right a b)
    · exact Nat.dvd_trans hb (Nat.dvd_mul_left b a)

/-- Constructive modular inverse on `ℤ/Nℤ` whenever `Nat.gcd a N = 1` and `1 ≤ N`. -/
def findModInv (a N : Nat) : Nat :=
  (List.range N).find? (fun x => (a * x) % N == 1 % N) |>.getD 0

theorem mod_mul_inj_of_gcd_one {a N x y : Nat} (hcop : Nat.gcd a N = 1)
    (hx : x < N) (hy : y < N) (heq : (a * x) % N = (a * y) % N) : x = y := by
  by_cases hxy : x ≤ y
  · have hdvd : N ∣ a * (y - x) := by
      have hsub : a * y - a * x = a * (y - x) := (Nat.mul_sub_left_distrib a y x).symm
      rw [← hsub]
      have h1 := Nat.div_add_mod (a * y) N
      have h2 := Nat.div_add_mod (a * x) N
      have hle : a * x ≤ a * y := Nat.mul_le_mul_left a hxy
      refine ⟨a * y / N - a * x / N, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hcop' : Nat.Coprime N a := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
    have hnyx : N ∣ y - x := hcop'.dvd_of_dvd_mul_left hdvd
    by_cases h0 : y - x = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hnyx
      omega
  · have hdvd : N ∣ a * (x - y) := by
      have hsub : a * x - a * y = a * (x - y) := (Nat.mul_sub_left_distrib a x y).symm
      rw [← hsub]
      have h1 := Nat.div_add_mod (a * x) N
      have h2 := Nat.div_add_mod (a * y) N
      have hle : a * y ≤ a * x := Nat.mul_le_mul_left a (by omega)
      refine ⟨a * x / N - a * y / N, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hcop' : Nat.Coprime N a := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
    have hnxy : N ∣ x - y := hcop'.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hnxy
    omega

theorem mod_mul_surj_of_gcd_one {a N : Nat} (hN : 0 < N) (hcop : Nat.gcd a N = 1) :
    ∀ y < N, ∃ x < N, (a * x) % N = y := by
  intro y hy
  let img := (List.range N).map (fun x => (a * x) % N)
  have hnd : img.Nodup :=
    nodup_map_of_inj_on (List.range N) (fun x => (a * x) % N) List.nodup_range
      (fun x1 hx1 x2 hx2 heq => mod_mul_inj_of_gcd_one hcop (List.mem_range.mp hx1) (List.mem_range.mp hx2) heq)
  have hsub : ∀ z ∈ img, z ∈ List.range N := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (Nat.mod_lt _ hN)
  have hmem_y : y ∈ img := by
    apply Decidable.byContradiction
    intro hnot
    have hsub' : ∀ z ∈ img, z ∈ (List.range N).erase y := by
      intro z hz
      have hne : z ≠ y := fun h => hnot (h ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z hz)
    have hle := length_nodup_le_of_subset img ((List.range N).erase y) hnd hsub'
    rw [List.length_map, List.length_range, List.length_erase_of_mem (List.mem_range.mpr hy),
        List.length_range] at hle
    omega
  obtain ⟨x, hx, hax⟩ := List.mem_map.mp hmem_y
  exact ⟨x, List.mem_range.mp hx, hax⟩

theorem sumNat_range_mul_coprime {a N : Nat} (hN : 0 < N) (hcop : Nat.gcd a N = 1)
    (f : Nat → Nat) :
    sumNat (List.range N) (fun x => f ((a * x) % N)) = sumNat (List.range N) f :=
  sumNat_bij_range (fun x => (a * x) % N)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ hx _ hy heq => mod_mul_inj_of_gcd_one hcop hx hy heq)
    (mod_mul_surj_of_gcd_one hN hcop) f

theorem sumInt_range_mul_coprime {a N : Nat} (hN : 0 < N) (hcop : Nat.gcd a N = 1)
    (f : Nat → Int) :
    sumInt (List.range N) (fun x => f ((a * x) % N)) = sumInt (List.range N) f :=
  sumInt_bij_range (fun x => (a * x) % N)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ hx _ hy heq => mod_mul_inj_of_gcd_one hcop hx hy heq)
    (mod_mul_surj_of_gcd_one hN hcop) f

end FrontierSplit
