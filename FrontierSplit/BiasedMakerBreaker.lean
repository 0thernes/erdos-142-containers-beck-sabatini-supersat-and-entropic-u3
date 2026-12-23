/-
  FrontierSplit/BiasedMakerBreaker.lean
  Pillar 2 (M25 Split): Exact Biased (1 : q) Maker-Breaker Positional Games,
  Cleared-Integer Beck (1 : q) Breaker & Maker Potential Criteria (recovering
  Erdos-Selfridge 1973 at q = 1), Exact All-(n, k) k-AP Hypergraph Cardinality
  & Pair-Degree Bounds, and Unconditional All-(n, k) Biased k-AP Thresholds.

  Zero Mathlib, zero floats, zero `sorry`, zero `native_decide`, zero custom axioms.
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/
import FrontierSplit.Core

namespace FrontierSplit

/-! ## Section 1: Exact Biased (1 : q) Maker-Breaker Game Semantics -/

/-- Maker has claimed every vertex of some winning edge `e ∈ H`. -/
def MakerHasWon (H : List (List Nat)) (M : List Nat) : Prop :=
  ∃ e ∈ H, ∀ x ∈ e, x ∈ M

/-- Decidable check for `MakerHasWon`. -/
def makerHasWonB (H : List (List Nat)) (M : List Nat) : Bool :=
  H.any (fun e => e.all (fun x => decide (x ∈ M)))

theorem makerHasWonB_eq_true_iff (H : List (List Nat)) (M : List Nat) :
    makerHasWonB H M = true ↔ MakerHasWon H M := by
  unfold makerHasWonB MakerHasWon
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- Inductive semantics for **Maker winning** the biased `(1 : q)` game from state `(rem, avail, M)`:
    - `rem = 0`: Maker's turn (claims `1` vertex `x ∈ avail`, adding `x` to `M` and handing Breaker `q` moves).
    - `rem = r + 1`: Breaker's turn (`r + 1` moves remaining; Breaker removes any `y ∈ avail` without adding to `M`).
    Maker wins immediately whenever `MakerHasWon H M` holds. -/
inductive MakerWinsBiased (q : Nat) (H : List (List Nat)) : Nat → List Nat → List Nat → Prop
  | won {rem : Nat} {avail M : List Nat} :
      MakerHasWon H M → MakerWinsBiased q H rem avail M
  | makerMove {avail M : List Nat} (x : Nat) :
      x ∈ avail →
      MakerWinsBiased q H q (avail.erase x) (x :: M) →
      MakerWinsBiased q H 0 avail M
  | breakerTurn {r : Nat} {avail M : List Nat} :
      avail ≠ [] →
      (∀ y ∈ avail, MakerWinsBiased q H r (avail.erase y) M) →
      MakerWinsBiased q H (r + 1) avail M

/-- Inductive semantics for **Breaker winning** the biased `(1 : q)` game from state `(rem, avail, M)`.
    Breaker wins when `avail = []` and `¬ MakerHasWon H M`, or by keeping Maker from winning on all replies. -/
inductive BreakerWinsBiased (q : Nat) (H : List (List Nat)) : Nat → List Nat → List Nat → Prop
  | empty {rem : Nat} {M : List Nat} :
      ¬ MakerHasWon H M → BreakerWinsBiased q H rem [] M
  | makerTurn {avail M : List Nat} :
      ¬ MakerHasWon H M →
      (∀ x ∈ avail, BreakerWinsBiased q H q (avail.erase x) (x :: M)) →
      BreakerWinsBiased q H 0 avail M
  | breakerMove {r : Nat} {avail M : List Nat} (y : Nat) :
      ¬ MakerHasWon H M →
      y ∈ avail →
      BreakerWinsBiased q H r (avail.erase y) M →
      BreakerWinsBiased q H (r + 1) avail M

/-- **Theorem 2.0 (Zero-Axiom Biased Game Exclusivity):**
    Maker and Breaker can NEVER both have winning strategies from any `(rem, avail, M)` state. -/
theorem biased_game_exclusive (q : Nat) (H : List (List Nat)) :
    ∀ {rem : Nat} {avail M : List Nat},
      MakerWinsBiased q H rem avail M → ¬ BreakerWinsBiased q H rem avail M := by
  intro rem avail M hM
  induction hM with
  | won hwin =>
    intro hB
    cases hB with
    | empty hn => exact hn hwin
    | makerTurn hn _ => exact hn hwin
    | breakerMove _ hn _ _ => exact hn hwin
  | makerMove x hx _ ih =>
    intro hB
    cases hB with
    | empty _ => exact List.not_mem_nil hx
    | makerTurn _ hAll => exact ih (hAll x hx)
  | breakerTurn hne _ ih =>
    intro hB
    cases hB with
    | empty _ => exact hne rfl
    | breakerMove y _ hy hB' => exact ih y hy hB'

/-- Monotonicity of Maker winning when adding extra edges to the hypergraph `H`. -/
theorem makerWinsBiased_mono_H {q : Nat} {H1 H2 : List (List Nat)}
    (hsub : ∀ e ∈ H1, e ∈ H2) {rem : Nat} {avail M : List Nat}
    (hW : MakerWinsBiased q H1 rem avail M) : MakerWinsBiased q H2 rem avail M := by
  induction hW with
  | won hwin =>
    obtain ⟨e, he, hM⟩ := hwin
    exact MakerWinsBiased.won ⟨e, hsub e he, hM⟩
  | makerMove x hx _ ih => exact MakerWinsBiased.makerMove x hx ih
  | breakerTurn hne _ ih => exact MakerWinsBiased.breakerTurn hne (fun y hy => ih y hy)

/-! ## Section 2: Cleared-Integer Beck Potential Engine -/

/-- Edge `e` is still **live** (untouched by Breaker): every vertex of `e` is either in `M` or still in `avail`. -/
def isLiveEdge (avail M e : List Nat) : Bool :=
  e.all (fun x => decide (x ∈ M) || decide (x ∈ avail))

theorem isLiveEdge_eq_true_iff (avail M e : List Nat) :
    isLiveEdge avail M e = true ↔ ∀ x ∈ e, x ∈ M ∨ x ∈ avail := by
  unfold isLiveEdge
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- Number of unclaimed vertices of `e` still on the board `avail`. -/
def unclaimedCount (avail e : List Nat) : Nat :=
  (e.filter (fun x => decide (x ∈ avail))).length

/-- Cleared-integer Beck potential of a single edge `e` with bias base `q + 1` and ceiling `K`:
    - `(q + 1)^{K - unclaimedCount avail e}` if `e` is live,
    - `0` if `e` is dead (blocked by Breaker). -/
def edgePot (q K : Nat) (avail M e : List Nat) : Nat :=
  if isLiveEdge avail M e then (q + 1) ^ (K - unclaimedCount avail e) else 0

/-- Total cleared-integer Beck potential of hypergraph `H`. -/
def totalPot (q K : Nat) (H : List (List Nat)) (avail M : List Nat) : Nat :=
  sumNat H (fun e => edgePot q K avail M e)

/-- Vertex weight `W(avail, M, v)`: sum of potentials of all edges `e ∈ H` containing `v`. -/
def vtxWeight (q K : Nat) (H : List (List Nat)) (avail M : List Nat) (v : Nat) : Nat :=
  sumNat H (fun e => if v ∈ e then edgePot q K avail M e else 0)

theorem mem_erase_of_nodup {A : List Nat} (hA : A.Nodup) {x u : Nat} :
    u ∈ A.erase x ↔ u ∈ A ∧ u ≠ x := by
  induction A with
  | nil => simp
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hA
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hu
        exact ⟨Or.inr hu, fun h => hnd.1 (h ▸ hu)⟩
      · rintro ⟨rfl | hu, hne⟩
        · exact absurd rfl hne
        · exact hu
    · have hneB : (a == x) = false := beq_false_of_ne hax
      simp only [List.erase_cons, hneB, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hu, hne⟩)
        · exact ⟨Or.inl rfl, hax⟩
        · exact ⟨Or.inr hu, hne⟩
      · rintro ⟨rfl | hu, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hu, hne⟩

theorem unclaimedCount_le_length (avail e : List Nat) :
    unclaimedCount avail e ≤ e.length :=
  List.length_filter_le _ _

theorem unclaimedCount_erase_not_mem {avail e : List Nat} (hA : avail.Nodup) {x : Nat}
    (hx : x ∉ e) :
    unclaimedCount (avail.erase x) e = unclaimedCount avail e := by
  unfold unclaimedCount
  congr 1
  apply List.filter_congr
  intro u hu
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  simp only [decide_eq_decide, mem_erase_of_nodup hA]
  exact ⟨fun h => h.1, fun h => ⟨h, hux⟩⟩

theorem unclaimedCount_erase_mem {avail e : List Nat} (hA : avail.Nodup) (he : e.Nodup) {x : Nat}
    (hxA : x ∈ avail) (hxe : x ∈ e) :
    unclaimedCount (avail.erase x) e + 1 = unclaimedCount avail e := by
  unfold unclaimedCount
  induction e with
  | nil => cases hxe
  | cons a t ih =>
    have hnd := List.nodup_cons.mp he
    simp only [List.filter_cons]
    cases List.mem_cons.mp hxe with
    | inl hax =>
      subst hax
      have hnot : x ∉ avail.erase x := by
        rw [mem_erase_of_nodup hA]; exact fun h => h.2 rfl
      have hcongr : t.filter (fun u => decide (u ∈ avail.erase x)) =
          t.filter (fun u => decide (u ∈ avail)) := by
        apply List.filter_congr
        intro u hu
        have hux : u ≠ x := fun h => hnd.1 (h ▸ hu)
        simp only [decide_eq_decide, mem_erase_of_nodup hA]
        exact ⟨fun h => h.1, fun h => ⟨h, hux⟩⟩
      simp only [hnot, hxA, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, hcongr]
    | inr hxt =>
      have hih := ih hnd.2 hxt
      have hne : a ≠ x := fun h => hnd.1 (h ▸ hxt)
      have hiff : a ∈ avail.erase x ↔ a ∈ avail := by
        rw [mem_erase_of_nodup hA]; exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩
      by_cases ha : a ∈ avail
      · have ha' : a ∈ avail.erase x := hiff.mpr ha
        simp only [ha, ha', decide_true, ↓reduceIte, List.length_cons]
        omega
      · have ha' : a ∉ avail.erase x := fun h => ha (hiff.mp h)
        simp only [ha, ha', decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hih

theorem isLiveEdge_maker_move {avail M e : List Nat} (hA : avail.Nodup) {x : Nat}
    (hxA : x ∈ avail) :
    isLiveEdge (avail.erase x) (x :: M) e = isLiveEdge avail M e := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLiveEdge_eq_true_iff, List.mem_cons, mem_erase_of_nodup hA]
  constructor
  · intro h u hu
    rcases h u hu with (rfl | huM) | ⟨huA, _⟩
    · exact Or.inr hxA
    · exact Or.inl huM
    · exact Or.inr huA
  · intro h u hu
    rcases h u hu with huM | huA
    · exact Or.inl (Or.inr huM)
    · by_cases hux : u = x
      · exact Or.inl (Or.inl hux)
      · exact Or.inr ⟨huA, hux⟩

theorem isLiveEdge_breaker_move_not_mem {avail M e : List Nat} (hA : avail.Nodup) {y : Nat}
    (hye : y ∉ e) :
    isLiveEdge (avail.erase y) M e = isLiveEdge avail M e := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLiveEdge_eq_true_iff, mem_erase_of_nodup hA]
  constructor
  · intro h u hu
    rcases h u hu with huM | ⟨huA, _⟩
    · exact Or.inl huM
    · exact Or.inr huA
  · intro h u hu
    rcases h u hu with huM | huA
    · exact Or.inl huM
    · exact Or.inr ⟨huA, fun heq => hye (heq ▸ hu)⟩

theorem isLiveEdge_breaker_move_mem {avail M e : List Nat} (hA : avail.Nodup)
    (hdisj : ∀ z ∈ avail, z ∉ M) {y : Nat} (hyA : y ∈ avail) (hye : y ∈ e) :
    isLiveEdge (avail.erase y) M e = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [isLiveEdge_eq_true_iff] at h
  rcases h y hye with hyM | hyA'
  · exact hdisj y hyA hyM
  · exact (mem_erase_of_nodup hA).mp hyA' |>.2 rfl

/-- Exact edge potential change on a Maker move `x ∈ avail`. -/
theorem edgePot_maker_move (q K : Nat) {avail M e : List Nat}
    (hA : avail.Nodup) (he : e.Nodup) (hle : e.length ≤ K) {x : Nat} (hxA : x ∈ avail) :
    edgePot q K (avail.erase x) (x :: M) e =
      edgePot q K avail M e + if x ∈ e then q * edgePot q K avail M e else 0 := by
  unfold edgePot
  rw [isLiveEdge_maker_move hA hxA]
  by_cases hlive : isLiveEdge avail M e = true
  · simp only [hlive, ↓reduceIte]
    by_cases hxe : x ∈ e
    · simp only [hxe, ↓reduceIte]
      have hdrop := unclaimedCount_erase_mem hA he hxA hxe
      have hule : unclaimedCount avail e ≤ K := Nat.le_trans (unclaimedCount_le_length avail e) hle
      have hpos : 1 ≤ unclaimedCount avail e := by omega
      have hexp : K - unclaimedCount (avail.erase x) e = (K - unclaimedCount avail e) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      have hring : (q + 1) ^ (K - unclaimedCount avail e) * (q + 1) =
          (q + 1) ^ (K - unclaimedCount avail e) + q * (q + 1) ^ (K - unclaimedCount avail e) := by
        grind
      exact hring
    · simp only [hxe, ↓reduceIte, Nat.add_zero]
      rw [unclaimedCount_erase_not_mem hA hxe]
  · have hlf : isLiveEdge avail M e = false := Bool.eq_false_iff.mpr hlive
    simp only [hlf, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, ite_self, Nat.add_zero]

/-- **Exact Maker-Move Potential Law:**
    `Φ(avail \ {x}, x :: M) = Φ(avail, M) + q * W(avail, M, x)`. -/
theorem totalPot_maker_move (q K : Nat) (H : List (List Nat)) {avail M : List Nat}
    (hA : avail.Nodup) (hH : ∀ e ∈ H, e.Nodup ∧ e.length ≤ K) {x : Nat} (hxA : x ∈ avail) :
    totalPot q K H (avail.erase x) (x :: M) =
      totalPot q K H avail M + q * vtxWeight q K H avail M x := by
  unfold totalPot vtxWeight
  rw [← sumNat_mul_left]
  rw [← sumNat_add]
  apply sumNat_congr
  intro e he
  have ⟨hnd, hle⟩ := hH e he
  rw [edgePot_maker_move q K hA hnd hle hxA]
  by_cases hxe : x ∈ e <;> simp [hxe]

/-- Exact edge potential change on a Breaker move `y ∈ avail`. -/
theorem edgePot_breaker_move (q K : Nat) {avail M e : List Nat}
    (hA : avail.Nodup) (hdisj : ∀ z ∈ avail, z ∉ M) {y : Nat} (hyA : y ∈ avail) :
    edgePot q K (avail.erase y) M e + (if y ∈ e then edgePot q K avail M e else 0) =
      edgePot q K avail M e := by
  unfold edgePot
  by_cases hye : y ∈ e
  · simp only [hye, ↓reduceIte]
    rw [isLiveEdge_breaker_move_mem hA hdisj hyA hye]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · simp only [hye, ↓reduceIte, Nat.add_zero]
    rw [isLiveEdge_breaker_move_not_mem hA hye, unclaimedCount_erase_not_mem hA hye]

/-- **Exact Breaker-Move Potential Law:**
    `Φ(avail \ {y}, M) + W(avail, M, y) = Φ(avail, M)`. -/
theorem totalPot_breaker_move (q K : Nat) (H : List (List Nat)) {avail M : List Nat}
    (hA : avail.Nodup) (hdisj : ∀ z ∈ avail, z ∉ M) {y : Nat} (hyA : y ∈ avail) :
    totalPot q K H (avail.erase y) M + vtxWeight q K H avail M y =
      totalPot q K H avail M := by
  unfold totalPot vtxWeight
  rw [← sumNat_add]
  apply sumNat_congr
  intro e _
  exact edgePot_breaker_move q K hA hdisj hyA

/-- Monotonicity of single-edge potential under a Breaker move. -/
theorem edgePot_breaker_move_le (q K : Nat) {avail M e : List Nat}
    (hA : avail.Nodup) (hdisj : ∀ z ∈ avail, z ∉ M) {y : Nat} (hyA : y ∈ avail) :
    edgePot q K (avail.erase y) M e ≤ edgePot q K avail M e := by
  have h := edgePot_breaker_move q K hA hdisj hyA (e := e)
  omega

/-- Monotonicity of vertex weight under a Breaker move: `W(avail \ {y}, M, z) ≤ W(avail, M, z)`. -/
theorem vtxWeight_breaker_move_le (q K : Nat) (H : List (List Nat)) {avail M : List Nat}
    (hA : avail.Nodup) (hdisj : ∀ z ∈ avail, z ∉ M) {y : Nat} (hyA : y ∈ avail) (z : Nat) :
    vtxWeight q K H (avail.erase y) M z ≤ vtxWeight q K H avail M z := by
  unfold vtxWeight
  apply sumNat_le_sumNat
  intro e _
  by_cases hze : z ∈ e
  · simp only [hze, ↓reduceIte]
    exact edgePot_breaker_move_le q K hA hdisj hyA
  · simp only [hze, ↓reduceIte, Nat.le_refl]

/-- Any vertex weight is at most the total potential. -/
theorem vtxWeight_le_totalPot (q K : Nat) (H : List (List Nat)) (avail M : List Nat) (v : Nat) :
    vtxWeight q K H avail M v ≤ totalPot q K H avail M := by
  unfold vtxWeight totalPot
  apply sumNat_le_sumNat
  intro e _
  by_cases hve : v ∈ e <;> simp [hve]

/-- **Safety Lock:** If `totalPot q K H avail M < (q + 1) ^ K`, then `¬ MakerHasWon H M`! -/
theorem not_makerHasWon_of_totalPot_lt (q K : Nat) (H : List (List Nat)) {avail M : List Nat}
    (hdisj : ∀ z ∈ avail, z ∉ M)
    (hlt : totalPot q K H avail M < (q + 1) ^ K) :
    ¬ MakerHasWon H M := by
  rintro ⟨e, heH, heM⟩
  have hlive : isLiveEdge avail M e = true :=
    (isLiveEdge_eq_true_iff avail M e).mpr (fun x hx => Or.inl (heM x hx))
  have hu0 : unclaimedCount avail e = 0 := by
    unfold unclaimedCount
    have hnil : ∀ (e' : List Nat), (∀ x ∈ e', x ∈ M) → e'.filter (fun x => decide (x ∈ avail)) = [] := by
      intro e'
      induction e' with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hM
        have haM : a ∈ M := hM a (List.mem_cons_self ..)
        have haNotA : a ∉ avail := fun h => hdisj a h haM
        simp only [List.filter_cons, haNotA, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    rw [hnil e heM]; rfl
  have hge : (q + 1) ^ K ≤ totalPot q K H avail M := by
    have hmem : edgePot q K avail M e ≤ totalPot q K H avail M := by
      unfold totalPot
      clear hlt
      induction H with
      | nil => cases heH
      | cons a t ih =>
        simp only [sumNat]
        cases List.mem_cons.mp heH with
        | inl h => subst h; exact Nat.le_add_right _ _
        | inr h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    unfold edgePot at hmem
    rw [hlive, hu0, Nat.sub_zero] at hmem
    simpa using hmem
  omega

/-- Pick a maximum-score element from a nonempty list `avail`. -/
def pickMaxScore (score : Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a :: t =>
    match pickMaxScore score t with
    | none => some a
    | some b => if score a ≥ score b then some a else some b

theorem pickMaxScore_spec (score : Nat → Nat) :
    ∀ {A : List Nat} {v : Nat}, pickMaxScore score A = some v →
      v ∈ A ∧ ∀ u ∈ A, score u ≤ score v := by
  intro A
  induction A with
  | nil => intro v h; simp [pickMaxScore] at h
  | cons a t ih =>
    intro v h
    simp only [pickMaxScore] at h
    cases ht : pickMaxScore score t with
    | none =>
      rw [ht] at h
      have hv : v = a := Option.some.inj h.symm
      subst hv
      have ht0 : t = [] := by
        cases t with
        | nil => rfl
        | cons b s =>
          simp only [pickMaxScore] at ht
          cases hps : pickMaxScore score s with
          | none => rw [hps] at ht; cases ht
          | some c =>
            rw [hps] at ht
            by_cases hcmp : score b ≥ score c <;> simp [hcmp] at ht
      subst ht0
      exact ⟨List.mem_cons_self .., fun u hu => by simp at hu; subst hu; exact Nat.le_refl _⟩
    | some b =>
      rw [ht] at h
      have ⟨hb, hbMax⟩ := ih ht
      by_cases hcmp : score a ≥ score b
      · simp only [hcmp, ↓reduceIte] at h
        have hv : v = a := Option.some.inj h.symm
        subst hv
        refine ⟨List.mem_cons_self .., fun u hu => ?_⟩
        cases List.mem_cons.mp hu with
        | inl heq => subst heq; exact Nat.le_refl _
        | inr hut => exact Nat.le_trans (hbMax u hut) hcmp
      · simp only [hcmp, ↓reduceIte] at h
        have hv : v = b := Option.some.inj h.symm
        subst hv
        refine ⟨List.mem_cons_of_mem a hb, fun u hu => ?_⟩
        cases List.mem_cons.mp hu with
        | inl heq => subst heq; omega
        | inr hut => exact hbMax u hut

theorem pickMaxScore_some_of_ne_nil (score : Nat → Nat) {A : List Nat} (hne : A ≠ []) :
    ∃ v, pickMaxScore score A = some v := by
  cases A with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [pickMaxScore]
    cases pickMaxScore score t with
    | none => exact ⟨a, rfl⟩
    | some b =>
      by_cases h : score a ≥ score b
      · exact ⟨a, by simp [h]⟩
      · exact ⟨b, by simp [h]⟩

/-! ## Section 3: Beck's Biased (1 : q) Breaker Potential Criterion & Erdos-Selfridge (1973) -/

/-- Clean self-contained greedy Breaker burst lemma tracking `sub : avail' ⊆ avail` and
    `mono : ∀ x, W(avail', M, x) ≤ W(avail, M, x)` directly in the continuation! -/
theorem breaker_greedy_burst_exact (q K : Nat) (H : List (List Nat)) :
    ∀ (r : Nat) (avail M : List Nat),
      avail.Nodup → (∀ z ∈ avail, z ∉ M) →
      totalPot q K H avail M < (q + 1) ^ K →
      (∀ (avail' : List Nat),
        avail'.Nodup →
        (∀ z ∈ avail', z ∈ avail) →
        (∀ z ∈ avail', z ∉ M) →
        avail'.length + r = avail.length →
        totalPot q K H avail' M < (q + 1) ^ K →
        (∀ x, vtxWeight q K H avail' M x ≤ vtxWeight q K H avail M x) →
        (∀ x ∈ avail', totalPot q K H avail' M + r * vtxWeight q K H avail' M x ≤
          totalPot q K H avail M) →
        BreakerWinsBiased q H 0 avail' M) →
      BreakerWinsBiased q H r avail M := by
  intro r
  induction r with
  | zero =>
    intro avail M hA hdisj hlt hcont
    exact hcont avail hA (fun _ h => h) hdisj (by omega) hlt
      (fun _ => Nat.le_refl _) (fun _ _ => by simp)
  | succ r ih =>
    intro avail M hA hdisj hlt hcont
    have hnotWin : ¬ MakerHasWon H M := not_makerHasWon_of_totalPot_lt q K H hdisj hlt
    by_cases hemp : avail = []
    · subst hemp
      exact BreakerWinsBiased.empty hnotWin
    · obtain ⟨y, hpy⟩ := pickMaxScore_some_of_ne_nil (vtxWeight q K H avail M) hemp
      obtain ⟨hyA, hyMax⟩ := pickMaxScore_spec (vtxWeight q K H avail M) hpy
      apply BreakerWinsBiased.breakerMove y hnotWin hyA
      have hA' : (avail.erase y).Nodup := hA.erase y
      have hsub1 : ∀ z ∈ avail.erase y, z ∈ avail := fun z hz => ((mem_erase_of_nodup hA).mp hz).1
      have hdisj' : ∀ z ∈ avail.erase y, z ∉ M := fun z hz => hdisj z (hsub1 z hz)
      have hdrop := totalPot_breaker_move q K H hA hdisj hyA
      have hlt' : totalPot q K H (avail.erase y) M < (q + 1) ^ K := by omega
      have hlen1 : (avail.erase y).length + 1 = avail.length := by
        have h := List.length_erase_of_mem hyA
        have hpos : 0 < avail.length := List.length_pos_of_mem hyA
        omega
      have hmono1 : ∀ x, vtxWeight q K H (avail.erase y) M x ≤ vtxWeight q K H avail M x :=
        fun x => vtxWeight_breaker_move_le q K H hA hdisj hyA x
      apply ih (avail.erase y) M hA' hdisj' hlt'
      intro avail'' hA'' hsub2 hdisj'' hlen2 hlt'' hmono2 hpot2
      apply hcont avail'' hA'' (fun z hz => hsub1 z (hsub2 z hz)) hdisj'' (by omega) hlt''
        (fun x => Nat.le_trans (hmono2 x) (hmono1 x))
      intro x hx
      have hxA : x ∈ avail := hsub1 x (hsub2 x hx)
      have hWx_le_Wy : vtxWeight q K H avail'' M x ≤ vtxWeight q K H avail M y :=
        Nat.le_trans (Nat.le_trans (hmono2 x) (hmono1 x)) (hyMax x hxA)
      have hrec := hpot2 x hx
      have hstep : (r + 1) * vtxWeight q K H avail'' M x =
          r * vtxWeight q K H avail'' M x + vtxWeight q K H avail'' M x := by
        rw [Nat.succ_mul]
      omega

/-- **Theorem 2.1a (Beck's Biased `(1 : q)` Breaker-First Potential Criterion):**
    Starting on Breaker's turn (`rem = q`), if `totalPot q K H avail M < (q + 1) ^ K`,
    then Breaker has a constructive greedy winning strategy! -/
theorem beck_biased_breaker_first_win (q K : Nat) (H : List (List Nat))
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length ≤ K) :
    ∀ (n : Nat) (avail M : List Nat),
      avail.length ≤ n → avail.Nodup → (∀ z ∈ avail, z ∉ M) →
      totalPot q K H avail M < (q + 1) ^ K →
      BreakerWinsBiased q H q avail M := by
  intro n
  induction n with
  | zero =>
    intro avail M hlen _ hdisj hlt
    have h0 : avail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    exact BreakerWinsBiased.empty (not_makerHasWon_of_totalPot_lt q K H hdisj hlt)
  | succ k ih =>
    intro avail M hlen hA hdisj hlt
    apply breaker_greedy_burst_exact q K H q avail M hA hdisj hlt
    intro avail' hA' _ hdisj' hlen' hlt' _ hpot'
    have hnotWin' : ¬ MakerHasWon H M := not_makerHasWon_of_totalPot_lt q K H hdisj' hlt'
    apply BreakerWinsBiased.makerTurn hnotWin'
    intro x hxA'
    have hA'' : (avail'.erase x).Nodup := hA'.erase x
    have hlen_er : (avail'.erase x).length + 1 = avail'.length := by
      have h := List.length_erase_of_mem hxA'
      have hpos : 0 < avail'.length := List.length_pos_of_mem hxA'
      omega
    have hdisj'' : ∀ z ∈ avail'.erase x, z ∉ (x :: M) := by
      intro z hz hzM
      have ⟨hzA', hzx⟩ := (mem_erase_of_nodup hA').mp hz
      cases List.mem_cons.mp hzM with
      | inl heq => exact hzx heq
      | inr hzM' => exact hdisj' z hzA' hzM'
    have hgain := totalPot_maker_move q K H (M := M) hA' hH hxA'
    have hbound := hpot' x hxA'
    have hlt'' : totalPot q K H (avail'.erase x) (x :: M) < (q + 1) ^ K := by omega
    exact ih (avail'.erase x) (x :: M) (by omega) hA'' hdisj'' hlt''

/-- Initial potential on an empty `M = []` when every edge `e ∈ H` lies in `V`:
    `totalPot q K H V [] = ∑_{e ∈ H} (q + 1)^{K - e.length}`! -/
theorem totalPot_init (q K : Nat) (H : List (List Nat)) (V : List Nat)
    (hV : ∀ e ∈ H, ∀ x ∈ e, x ∈ V) :
    totalPot q K H V [] = sumNat H (fun e => (q + 1) ^ (K - e.length)) := by
  unfold totalPot
  apply sumNat_congr
  intro e he
  unfold edgePot
  have hlive : isLiveEdge V [] e = true :=
    (isLiveEdge_eq_true_iff V [] e).mpr (fun x hx => Or.inr (hV e he x hx))
  have hu : unclaimedCount V e = e.length := by
    unfold unclaimedCount
    have hfilt : e.filter (fun x => decide (x ∈ V)) = e := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [hV e he x hx]
    rw [hfilt]
  simp [hlive, hu]

/-- **Theorem 2.1b (Beck's Biased `(1 : q)` Maker-First Potential Criterion):**
    For ANY finite hypergraph `H` on `V` (`V.Nodup`, every `e ∈ H` is `Nodup`, `e ⊆ V`, `e.length ≤ K`),
    if `(q + 1) * ∑_{e ∈ H} (q + 1)^{K - |e|} < (q + 1)^K`, then **Breaker wins the Maker-first `(1 : q)` game**! -/
theorem beck_biased_breaker_potential_win (q K : Nat) (H : List (List Nat)) (V : List Nat)
    (hVnd : V.Nodup)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length ≤ K ∧ ∀ x ∈ e, x ∈ V)
    (hpot : (q + 1) * sumNat H (fun e => (q + 1) ^ (K - e.length)) < (q + 1) ^ K) :
    BreakerWinsBiased q H 0 V [] := by
  have hinit := totalPot_init q K H V (fun e he => (hH e he).2.2)
  have hlt0 : totalPot q K H V [] < (q + 1) ^ K := by
    have h1 : 1 ≤ q + 1 := Nat.succ_pos q
    have hle : sumNat H (fun e => (q + 1) ^ (K - e.length)) ≤
        (q + 1) * sumNat H (fun e => (q + 1) ^ (K - e.length)) :=
      Nat.le_mul_of_pos_left _ h1
    omega
  have hnot0 : ¬ MakerHasWon H [] :=
    not_makerHasWon_of_totalPot_lt q K H (fun _ _ => List.not_mem_nil) hlt0
  apply BreakerWinsBiased.makerTurn hnot0
  intro x hxV
  have hgain := totalPot_maker_move q K H (M := []) hVnd (fun e he => ⟨(hH e he).1, (hH e he).2.1⟩) hxV
  have hWle := vtxWeight_le_totalPot q K H V [] x
  have hlt1 : totalPot q K H (V.erase x) [x] < (q + 1) ^ K := by
    have hmul : totalPot q K H V [] + q * totalPot q K H V [] =
        (q + 1) * totalPot q K H V [] := by grind
    have hqle : q * vtxWeight q K H V [] x ≤ q * totalPot q K H V [] :=
      Nat.mul_le_mul_left q hWle
    rw [hinit] at hmul hqle
    omega
  have hdisj1 : ∀ z ∈ V.erase x, z ∉ [x] := by
    intro z hz hzx
    have ⟨_, hne⟩ := (mem_erase_of_nodup hVnd).mp hz
    simp at hzx
    exact hne hzx
  exact beck_biased_breaker_first_win q K H (fun e he => ⟨(hH e he).1, (hH e he).2.1⟩)
    (V.erase x).length (V.erase x) [x] (Nat.le_refl _) (hVnd.erase x) hdisj1 hlt1

/-- **Corollary 2.1c (Uniform `k`-Hypergraph Beck `(1 : q)` Breaker Criterion):**
    For any `k`-uniform hypergraph `H` (`k ≥ 1`) with `|H| < (q + 1)^{k - 1}`,
    Breaker wins the Maker-first `(1 : q)` game! -/
theorem beck_uniform_biased_breaker_win (q k : Nat) (hk : 1 ≤ k)
    (H : List (List Nat)) (V : List Nat) (hVnd : V.Nodup)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ V)
    (hcard : H.length < (q + 1) ^ (k - 1)) :
    BreakerWinsBiased q H 0 V [] := by
  apply beck_biased_breaker_potential_win q k H V hVnd
    (fun e he => ⟨(hH e he).1, Nat.le_of_eq (hH e he).2.1, (hH e he).2.2⟩)
  have hsum : sumNat H (fun e => (q + 1) ^ (k - e.length)) = H.length := by
    calc sumNat H (fun e => (q + 1) ^ (k - e.length))
        = sumNat H (fun _ => 1) := sumNat_congr H _ _ (fun e he => by
            rw [(hH e he).2.1, Nat.sub_self, Nat.pow_zero])
      _ = H.length * 1 := sumNat_const H 1
      _ = H.length := Nat.mul_one _
  rw [hsum]
  have hpow : (q + 1) ^ k = (q + 1) * (q + 1) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_left hcard (Nat.succ_pos q)

/-- **Corollary 2.1d (Erdos–Selfridge 1973 Theorem, exact `q = 1` specialization):**
    For any `k`-uniform hypergraph `H` (`k ≥ 1`) with `|H| < 2^{k - 1}`,
    Breaker wins the unbiased `(1 : 1)` Maker-first positional game! -/
theorem erdos_selfridge_1973_uniform (k : Nat) (hk : 1 ≤ k)
    (H : List (List Nat)) (V : List Nat) (hVnd : V.Nodup)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ V)
    (hcard : H.length < 2 ^ (k - 1)) :
    BreakerWinsBiased 1 H 0 V [] :=
  beck_uniform_biased_breaker_win 1 k hk H V hVnd hH hcard

/-! ## Section 4: Beck's Biased (1 : q) Maker Potential Criterion with Pair-Degree `Δ2` -/

/-- Pair-degree of two vertices `x, y` in hypergraph `H`. -/
def pairDeg (H : List (List Nat)) (x y : Nat) : Nat :=
  (H.filter (fun e => decide (x ∈ e) && decide (y ∈ e))).length

/-- When every live edge has `u ≥ 2`, Maker's move `x ∈ avail` increases `W(·, ·, y)` (for `y ≠ x`)
    by at most `q * Δ2 * (q + 1)^{K - 2}`! -/
theorem vtxWeight_maker_move_le_pairDeg (q K Δ2 : Nat) (hK : 2 ≤ K) (H : List (List Nat))
    {avail M : List Nat} (hA : avail.Nodup)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length ≤ K)
    (hΔ2 : ∀ u v, u ≠ v → pairDeg H u v ≤ Δ2)
    (hu2 : ∀ e ∈ H, isLiveEdge avail M e = true → 2 ≤ unclaimedCount avail e)
    {x y : Nat} (hxA : x ∈ avail) (hxy : x ≠ y) :
    vtxWeight q K H (avail.erase x) (x :: M) y ≤
      vtxWeight q K H avail M y + q * Δ2 * (q + 1) ^ (K - 2) := by
  unfold vtxWeight
  have hpoint : ∀ e ∈ H,
      (if y ∈ e then edgePot q K (avail.erase x) (x :: M) e else 0) ≤
      (if y ∈ e then edgePot q K avail M e else 0) +
      (if decide (x ∈ e) && decide (y ∈ e) then q * (q + 1) ^ (K - 2) else 0) := by
    intro e he
    by_cases hye : y ∈ e
    · simp only [hye, ↓reduceIte, decide_true, Bool.and_true]
      rw [edgePot_maker_move q K hA (hH e he).1 (hH e he).2 hxA]
      by_cases hxe : x ∈ e
      · simp only [hxe, ↓reduceIte]
        have hpot_le : edgePot q K avail M e ≤ (q + 1) ^ (K - 2) := by
          unfold edgePot
          by_cases hl : isLiveEdge avail M e = true
          · simp only [hl, ↓reduceIte]
            have h2 := hu2 e he hl
            exact Nat.pow_le_pow_right (Nat.succ_pos q) (by omega)
          · have hlf : isLiveEdge avail M e = false := Bool.eq_false_iff.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte]
            exact Nat.zero_le _
        have hmul := Nat.mul_le_mul_left q hpot_le
        simp only [decide_true, ↓reduceIte]
        omega
      · simp only [hxe, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero, Nat.le_refl]
    · simp only [hye, ↓reduceIte, decide_false, Bool.and_false, Bool.false_eq_true, Nat.add_zero, Nat.le_refl]
  have hsum1 := sumNat_le_sumNat H _ _ hpoint
  rw [sumNat_add] at hsum1
  have hsum2 : sumNat H (fun e => if (decide (x ∈ e) && decide (y ∈ e)) = true then q * (q + 1) ^ (K - 2) else 0) =
      pairDeg H x y * (q * (q + 1) ^ (K - 2)) := by
    unfold pairDeg
    clear hsum1 hpoint hH hΔ2 hu2
    induction H with
    | nil => simp [sumNat]
    | cons a t ih =>
      simp only [sumNat_cons, List.filter_cons]
      cases (decide (x ∈ a) && decide (y ∈ a))
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
      · simp only [eq_self, ↓reduceIte, List.length_cons, Nat.succ_mul, ih]
        omega
  have hΔ := hΔ2 x y hxy
  have hmul : pairDeg H x y * (q * (q + 1) ^ (K - 2)) ≤ q * Δ2 * (q + 1) ^ (K - 2) := by
    have h1 := Nat.mul_le_mul_right (q * (q + 1) ^ (K - 2)) hΔ
    have h2 : Δ2 * (q * (q + 1) ^ (K - 2)) = q * Δ2 * (q + 1) ^ (K - 2) := by grind
    omega
  rw [hsum2] at hsum1
  omega

/-- Helper: if `totalPot q K H [] M > 0`, then `MakerHasWon H M`! -/
theorem makerHasWon_of_totalPot_empty_pos (q K : Nat) (H : List (List Nat)) (M : List Nat)
    (hpos : 0 < totalPot q K H [] M) : MakerHasWon H M := by
  unfold totalPot at hpos
  induction H with
  | nil => simp [sumNat] at hpos
  | cons e t ih =>
    simp only [sumNat_cons] at hpos
    by_cases he : 0 < edgePot q K [] M e
    · unfold edgePot at he
      by_cases hl : isLiveEdge [] M e = true
      · refine ⟨e, List.mem_cons_self .., fun x hx => ?_⟩
        rcases (isLiveEdge_eq_true_iff [] M e).mp hl x hx with hM | hnil
        · exact hM
        · cases hnil
      · have hlf : isLiveEdge [] M e = false := Bool.eq_false_iff.mpr hl
        simp [hlf] at he
    · obtain ⟨e', he', hM'⟩ := ih (by omega)
      exact ⟨e', List.mem_cons_of_mem e he', hM'⟩

/-- Helper: if a live edge `e ∈ H` has `unclaimedCount avail e = 1`, Maker claims its unique
    remaining vertex `x ∈ avail` and wins immediately! -/
theorem maker_wins_of_unclaimed_one (q : Nat) (H : List (List Nat)) {avail M e : List Nat}
    (heH : e ∈ H) (hlive : isLiveEdge avail M e = true) (hu1 : unclaimedCount avail e = 1) :
    MakerWinsBiased q H 0 avail M := by
  unfold unclaimedCount at hu1
  have hcons : ∃ x, e.filter (fun u => decide (u ∈ avail)) = [x] := by
    cases hf : e.filter (fun u => decide (u ∈ avail)) with
    | nil => rw [hf] at hu1; simp at hu1
    | cons x rest =>
      rw [hf] at hu1
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hu1)
      subst hr
      exact ⟨x, rfl⟩
  obtain ⟨x, hxfilt⟩ := hcons
  have hxmem : x ∈ e.filter (fun u => decide (u ∈ avail)) := by rw [hxfilt]; exact List.mem_cons_self ..
  have hxA : x ∈ avail := by simpa using (List.mem_filter.mp hxmem).2
  apply MakerWinsBiased.makerMove x hxA
  apply MakerWinsBiased.won
  refine ⟨e, heH, fun u hu => ?_⟩
  rcases (isLiveEdge_eq_true_iff avail M e).mp hlive u hu with huM | huA
  · exact List.mem_cons_of_mem x huM
  · have hum : u ∈ e.filter (fun w => decide (w ∈ avail)) :=
      List.mem_filter.mpr ⟨hu, by simp [huA]⟩
    rw [hxfilt] at hum
    simp at hum
    subst hum
    exact List.mem_cons_self ..

/-- Helper: across `r` arbitrary Breaker moves from state `(r, avail, M)` where every vertex `z ∈ avail`
    satisfies `W(avail, M, z) ≤ B`, EITHER Breaker empties `avail` with `totalPot + r * B ≥ initPot`,
    OR reaches `(0, avail', M)` with `avail'.length + r = avail.length` and
    `totalPot(avail', M) + r * B ≥ totalPot(avail, M)`! -/
theorem maker_survives_breaker_burst (q K B : Nat) (H : List (List Nat)) :
    ∀ (r : Nat) (avail M : List Nat),
      avail.Nodup → (∀ z ∈ avail, z ∉ M) →
      (∀ z ∈ avail, vtxWeight q K H avail M z ≤ B) →
      r * B < totalPot q K H avail M →
      (∀ (avail' : List Nat),
        avail'.Nodup →
        (∀ z ∈ avail', z ∉ M) →
        avail'.length + r = avail.length →
        totalPot q K H avail M ≤ totalPot q K H avail' M + r * B →
        MakerWinsBiased q H 0 avail' M) →
      MakerWinsBiased q H r avail M := by
  intro r
  induction r with
  | zero =>
    intro avail M hA hdisj _ _ hcont
    exact hcont avail hA hdisj (by omega) (by simp)
  | succ r ih =>
    intro avail M hA hdisj hB hpot hcont
    by_cases hemp : avail = []
    · subst hemp
      exact MakerWinsBiased.won (makerHasWon_of_totalPot_empty_pos q K H M (by omega))
    · apply MakerWinsBiased.breakerTurn hemp
      intro y hyA
      have hA' : (avail.erase y).Nodup := hA.erase y
      have hsub : ∀ z ∈ avail.erase y, z ∈ avail := fun z hz => ((mem_erase_of_nodup hA).mp hz).1
      have hdisj' : ∀ z ∈ avail.erase y, z ∉ M := fun z hz => hdisj z (hsub z hz)
      have hB' : ∀ z ∈ avail.erase y, vtxWeight q K H (avail.erase y) M z ≤ B := fun z hz =>
        Nat.le_trans (vtxWeight_breaker_move_le q K H hA hdisj hyA z) (hB z (hsub z hz))
      have hdrop := totalPot_breaker_move q K H hA hdisj hyA
      have hWy : vtxWeight q K H avail M y ≤ B := hB y hyA
      have hlen1 : (avail.erase y).length + 1 = avail.length := by
        have h := List.length_erase_of_mem hyA
        have hpos : 0 < avail.length := List.length_pos_of_mem hyA
        omega
      have hpot' : r * B < totalPot q K H (avail.erase y) M := by
        have hsucc : (r + 1) * B = r * B + B := Nat.succ_mul r B
        omega
      apply ih (avail.erase y) M hA' hdisj' hB' hpot'
      intro avail'' hA'' hdisj'' hlen'' hgain''
      apply hcont avail'' hA'' hdisj'' (by omega)
      have hsucc : (r + 1) * B = r * B + B := Nat.succ_mul r B
      omega

/-- Exact round-count ceiling `⌈len / (q + 1)⌉ = (len + q) / (q + 1)`. -/
def ceilRounds (len q : Nat) : Nat := (len + q) / (q + 1)

theorem ceilRounds_zero (q : Nat) : ceilRounds 0 q = 0 := by
  unfold ceilRounds
  exact Nat.div_eq_of_lt (by omega)

theorem ceilRounds_step {len q : Nat} (hle : q + 1 ≤ len) :
    ceilRounds (len - (q + 1)) q + 1 = ceilRounds len q := by
  unfold ceilRounds
  have h1 : len - (q + 1) + q + (q + 1) = len + q := by omega
  rw [← h1, Nat.add_div_right _ (Nat.succ_pos q)]

theorem ceilRounds_pos {len q : Nat} (hpos : 0 < len) : 1 ≤ ceilRounds len q := by
  unfold ceilRounds
  have h : 1 * (q + 1) ≤ len + q := by omega
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos q)).mpr h

/-- **Theorem 2.2 (Beck's Biased `(1 : q)` Maker Potential Criterion with Pair-Degree `Δ2`):**
    For EVERY finite hypergraph `H` (`K ≥ 2`, `e.Nodup`, `e.length ≤ K`, max pair-degree `≤ Δ2`),
    if at Maker's turn (`rem = 0`) the cleared-integer potential satisfies
      `totalPot q K H avail M > ceilRounds avail.length q * q^2 * Δ2 * (q + 1)^{K - 2}`,
    then **Maker has a constructive greedy winning strategy**! -/
theorem beck_biased_maker_potential_state (q K Δ2 : Nat) (hK : 2 ≤ K) (H : List (List Nat))
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length ≤ K)
    (hΔ2 : ∀ u v, u ≠ v → pairDeg H u v ≤ Δ2) :
    ∀ (n : Nat) (avail M : List Nat),
      avail.length ≤ n → avail.Nodup → (∀ z ∈ avail, z ∉ M) →
      ceilRounds avail.length q * (q * q * Δ2 * (q + 1) ^ (K - 2)) < totalPot q K H avail M →
      MakerWinsBiased q H 0 avail M := by
  intro n
  induction n with
  | zero =>
    intro avail M hlen _ _ hpot
    have h0 : avail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    exact MakerWinsBiased.won (makerHasWon_of_totalPot_empty_pos q K H M (by omega))
  | succ k ih =>
    intro avail M hlen hA hdisj hpot
    by_cases hwin : MakerHasWon H M
    · exact MakerWinsBiased.won hwin
    · by_cases hemp : avail = []
      · subst hemp
        exact MakerWinsBiased.won (makerHasWon_of_totalPot_empty_pos q K H M (by omega))
      · -- Check if any live edge has `unclaimedCount = 1`; if so, Maker wins on move 1!
        by_cases hu1 : ∃ e ∈ H, isLiveEdge avail M e = true ∧ unclaimedCount avail e ≤ 1
        · obtain ⟨e, heH, hlive, hle1⟩ := hu1
          by_cases hu0 : unclaimedCount avail e = 0
          · -- Already won!
            apply MakerWinsBiased.won
            refine ⟨e, heH, fun x hx => ?_⟩
            rcases (isLiveEdge_eq_true_iff avail M e).mp hlive x hx with hxM | hxA
            · exact hxM
            · exfalso
              have hmem : x ∈ e.filter (fun u => decide (u ∈ avail)) :=
                List.mem_filter.mpr ⟨hx, by simp [hxA]⟩
              have hpos : 0 < unclaimedCount avail e := List.length_pos_of_mem hmem
              omega
          · exact maker_wins_of_unclaimed_one q H heH hlive (by omega)
        · -- Every live edge has `unclaimedCount ≥ 2`!
          have hall2 : ∀ e ∈ H, isLiveEdge avail M e = true → 2 ≤ unclaimedCount avail e := by
            intro e heH hl
            by_cases hge2 : 2 ≤ unclaimedCount avail e
            · exact hge2
            · exfalso; exact hu1 ⟨e, heH, hl, by omega⟩
          -- Maker picks `x ∈ avail` maximizing `vtxWeight q K H avail M`!
          obtain ⟨x, hpx⟩ := pickMaxScore_some_of_ne_nil (vtxWeight q K H avail M) hemp
          obtain ⟨hxA, hxMax⟩ := pickMaxScore_spec (vtxWeight q K H avail M) hpx
          apply MakerWinsBiased.makerMove x hxA
          have hA1 : (avail.erase x).Nodup := hA.erase x
          have hlen1 : (avail.erase x).length + 1 = avail.length := by
            have h := List.length_erase_of_mem hxA
            have hpos : 0 < avail.length := List.length_pos_of_mem hxA
            omega
          have hdisj1 : ∀ z ∈ avail.erase x, z ∉ (x :: M) := by
            intro z hz hzM
            have ⟨hzA, hzx⟩ := (mem_erase_of_nodup hA).mp hz
            cases List.mem_cons.mp hzM with
            | inl heq => exact hzx heq
            | inr hzM' => exact hdisj z hzA hzM'
          have hgain := totalPot_maker_move q K H (M := M) hA hH hxA
          let Wx := vtxWeight q K H avail M x
          let B := Wx + q * Δ2 * (q + 1) ^ (K - 2)
          have hBbound : ∀ y ∈ avail.erase x, vtxWeight q K H (avail.erase x) (x :: M) y ≤ B := by
            intro y hy
            have ⟨hyA, hyx⟩ := (mem_erase_of_nodup hA).mp hy
            have h1 := vtxWeight_maker_move_le_pairDeg q K Δ2 hK H hA hH hΔ2 hall2 hxA (Ne.symm hyx)
            have h2 := hxMax y hyA
            dsimp only [B, Wx]
            omega
          have hRpos : 1 ≤ ceilRounds avail.length q :=
            ceilRounds_pos (List.length_pos_of_mem hxA)
          have hstep_cost : q * B = q * Wx + q * q * Δ2 * (q + 1) ^ (K - 2) := by
            dsimp only [B]
            grind
          have h1step : q * q * Δ2 * (q + 1) ^ (K - 2) ≤
              ceilRounds avail.length q * (q * q * Δ2 * (q + 1) ^ (K - 2)) :=
            Nat.le_mul_of_pos_left _ hRpos
          have hqB_lt : q * B < totalPot q K H (avail.erase x) (x :: M) := by
            dsimp only [Wx] at hstep_cost
            omega
          apply maker_survives_breaker_burst q K B H q (avail.erase x) (x :: M) hA1 hdisj1 hBbound hqB_lt
          intro avail' hA' hdisj' hlen' hsurv
          have hlen_drop : avail'.length + (q + 1) = avail.length := by omega
          have hRstep : ceilRounds avail'.length q + 1 = ceilRounds avail.length q := by
            have heq : avail'.length = avail.length - (q + 1) := by omega
            rw [heq]
            exact ceilRounds_step (by omega)
          have hpot' : ceilRounds avail'.length q * (q * q * Δ2 * (q + 1) ^ (K - 2)) <
              totalPot q K H avail' (x :: M) := by
            have hmul : ceilRounds avail.length q * (q * q * Δ2 * (q + 1) ^ (K - 2)) =
                ceilRounds avail'.length q * (q * q * Δ2 * (q + 1) ^ (K - 2)) +
                q * q * Δ2 * (q + 1) ^ (K - 2) := by
              rw [← hRstep, Nat.succ_mul]
            dsimp only [Wx] at hstep_cost
            omega
          exact ih avail' (x :: M) (by omega) hA' hdisj' hpot'

/-- **Corollary 2.2b (Uniform `k`-Hypergraph Beck `(1 : q)` Maker Criterion):**
    For any `k`-uniform hypergraph `H` (`k ≥ 2`) on `V` (`V.Nodup`, max pair-degree `≤ Δ2`),
    if `|H| > ceilRounds |V| q * q^2 * Δ2 * (q + 1)^{k - 2}`, then
    **Maker wins the Maker-first `(1 : q)` game**! -/
theorem beck_uniform_biased_maker_win (q k Δ2 : Nat) (hk : 2 ≤ k)
    (H : List (List Nat)) (V : List Nat) (hVnd : V.Nodup)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ V)
    (hΔ2 : ∀ u v, u ≠ v → pairDeg H u v ≤ Δ2)
    (hcard : ceilRounds V.length q * (q * q * Δ2 * (q + 1) ^ (k - 2)) < H.length) :
    MakerWinsBiased q H 0 V [] := by
  apply beck_biased_maker_potential_state q k Δ2 hk H
    (fun e he => ⟨(hH e he).1, Nat.le_of_eq (hH e he).2.1⟩) hΔ2
    V.length V [] (Nat.le_refl _) hVnd (fun _ _ => List.not_mem_nil)
  rw [totalPot_init q k H V (fun e he => (hH e he).2.2)]
  have hsum : sumNat H (fun e => (q + 1) ^ (k - e.length)) = H.length := by
    calc sumNat H (fun e => (q + 1) ^ (k - e.length))
        = sumNat H (fun _ => 1) := sumNat_congr H _ _ (fun e he => by
            rw [(hH e he).2.1, Nat.sub_self, Nat.pow_zero])
      _ = H.length * 1 := sumNat_const H 1
      _ = H.length := Nat.mul_one _
  rw [hsum]
  exact hcard

/-! ## Section 5: Unconditional All-(n, k) k-AP Hypergraph & Biased Threshold Scaling -/

/-- Construct the length-`k` arithmetic progression `[a, a + d, ..., a + (k - 1) * d]`. -/
def mkAP (k a d : Nat) : List Nat :=
  (List.range k).map (fun i => a + i * d)

theorem mkAP_length (k a d : Nat) : (mkAP k a d).length = k := by
  simp [mkAP]

theorem mkAP_nodup (k a d : Nat) (hd : 1 ≤ d) : (mkAP k a d).Nodup := by
  unfold mkAP
  apply nodup_map_of_inj_on (List.range k) (fun i => a + i * d) List.nodup_range
  intro i _ j _ heq
  have hmul : i * d = j * d := by omega
  exact Nat.eq_of_mul_eq_mul_right hd hmul

theorem mkAP_mem_iff (k a d x : Nat) :
    x ∈ mkAP k a d ↔ ∃ i < k, x = a + i * d := by
  unfold mkAP
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, heq.symm⟩, fun ⟨i, hi, heq⟩ => ⟨i, hi, heq.symm⟩⟩

theorem mkAP_inj {k a1 d1 a2 d2 : Nat} (hk : 2 ≤ k) (heq : mkAP k a1 d1 = mkAP k a2 d2) :
    a1 = a2 ∧ d1 = d2 := by
  have h0 : (mkAP k a1 d1)[0]? = (mkAP k a2 d2)[0]? := by rw [heq]
  have h1 : (mkAP k a1 d1)[1]? = (mkAP k a2 d2)[1]? := by rw [heq]
  have ha : a1 = a2 := by
    simp only [mkAP, List.getElem?_map, List.getElem?_range (by omega : 0 < k), Option.map_some,
      Nat.zero_mul, Nat.add_zero] at h0
    exact Option.some.inj h0
  have hd : a1 + d1 = a2 + d2 := by
    simp only [mkAP, List.getElem?_map, List.getElem?_range (by omega : 1 < k), Option.map_some,
      Nat.one_mul] at h1
    exact Option.some.inj h1
  exact ⟨ha, by omega⟩

/-- All nontrivial `k`-APs inside `{0, 1, ..., n - 1}` (`d ≥ 1`, `a + (k - 1) * d < n`). -/
def kapHypergraph (n k : Nat) : List (List Nat) :=
  ((List.range ((n - 1) / (k - 1))).map (fun idx => idx + 1)).flatMap (fun d =>
    (List.range (n - (k - 1) * d)).map (fun a => mkAP k a d))

theorem kapHypergraph_mem_iff {n k : Nat} (hk : 2 ≤ k) (e : List Nat) :
    e ∈ kapHypergraph n k ↔
      ∃ d a, 1 ≤ d ∧ a + (k - 1) * d < n ∧ e = mkAP k a d := by
  unfold kapHypergraph
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, ⟨idx, hidx, rfl⟩, a, ha, rfl⟩
    refine ⟨idx + 1, a, by omega, ?_, rfl⟩
    have hmul : (k - 1) * (idx + 1) ≤ n - 1 := by
      have hle : idx + 1 ≤ (n - 1) / (k - 1) := by omega
      have h2 := Nat.mul_le_mul_left (k - 1) hle
      exact Nat.le_trans h2 (Nat.mul_div_le (n - 1) (k - 1))
    omega
  · rintro ⟨d, a, hd, hlt, rfl⟩
    have hd_le : d ≤ (n - 1) / (k - 1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr
      have hcomm : d * (k - 1) = (k - 1) * d := Nat.mul_comm _ _
      omega
    refine ⟨d, ⟨d - 1, by omega, by omega⟩, a, by omega, rfl⟩

theorem kapHypergraph_spec (n k : Nat) (hk : 2 ≤ k) :
    ∀ e ∈ kapHypergraph n k, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ List.range n := by
  intro e he
  obtain ⟨d, a, hd, hlt, rfl⟩ := (kapHypergraph_mem_iff hk e).mp he
  refine ⟨mkAP_nodup k a d hd, mkAP_length k a d, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (mkAP_mem_iff k a d x).mp hx
  apply List.mem_range.mpr
  have hle : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

theorem kapHypergraph_nodup (n k : Nat) (hk : 2 ≤ k) : (kapHypergraph n k).Nodup := by
  unfold kapHypergraph
  have hDnd : ((List.range ((n - 1) / (k - 1))).map (fun idx => idx + 1)).Nodup := by
    apply nodup_map_of_inj_on _ _ List.nodup_range
    intro i _ j _ h; omega
  -- Prove `flatMap` of pairwise-disjoint `Nodup` lists is `Nodup`
  have hflat : ∀ (ds : List Nat), ds.Nodup →
      (ds.flatMap (fun d => (List.range (n - (k - 1) * d)).map (fun a => mkAP k a d))).Nodup := by
    intro ds hds
    induction ds with
    | nil => exact List.nodup_nil
    | cons d rest ih =>
      have hnd := List.nodup_cons.mp hds
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · apply nodup_map_of_inj_on _ _ List.nodup_range
        intro a1 _ a2 _ heq
        exact (mkAP_inj hk heq).1
      · intro e1 he1 e2 he2 heq
        subst heq
        obtain ⟨a1, _, rfl⟩ := List.mem_map.mp he1
        obtain ⟨d2, hd2, hmem2⟩ := List.mem_flatMap.mp he2
        obtain ⟨a2, _, heq2⟩ := List.mem_map.mp hmem2
        have ⟨_, hdeq⟩ := mkAP_inj hk heq2.symm
        exact hnd.1 (hdeq ▸ hd2)
  exact hflat _ hDnd

/-- Exact closed-form cardinality identity for `kapHypergraph n k`:
    Let `D = (n - 1) / (k - 1)`. Then `2 * |H_{n,k}| + (k - 1) * D * (D + 1) = 2 * D * n`! -/
theorem kapHypergraph_length_exact (n k : Nat) :
    let D := (n - 1) / (k - 1)
    2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1) = 2 * D * n := by
  intro D
  have hDmul : (k - 1) * D ≤ n - 1 := Nat.mul_div_le (n - 1) (k - 1)
  have hlen_flat : ∀ (m : Nat), (k - 1) * m ≤ n →
      2 * (((List.range m).map (fun idx => idx + 1)).flatMap (fun d =>
        (List.range (n - (k - 1) * d)).map (fun a => mkAP k a d))).length +
        (k - 1) * m * (m + 1) = 2 * m * n := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hle
      have hle' : (k - 1) * m ≤ n := by
        have : (k - 1) * m ≤ (k - 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
        omega
      have hih := ih hle'
      rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_map, List.length_range]
      have h1 : 2 * (n - (k - 1) * (m + 1)) + 2 * ((k - 1) * (m + 1)) = 2 * n := by omega
      have h2 : (k - 1) * (m + 1) * (m + 1 + 1) =
          (k - 1) * m * (m + 1) + 2 * ((k - 1) * (m + 1)) := by grind
      have h3 : 2 * (m + 1) * n = 2 * m * n + 2 * n := by grind
      omega
  unfold kapHypergraph
  exact hlen_flat D (by omega)

/-- **Upper bound on `|kapHypergraph n k|`:** `2 * (k - 1) * |H_{n,k}| ≤ n * n` for ALL `n ≥ 0, k ≥ 2`! -/
theorem kapHypergraph_length_le (n k : Nat) :
    2 * (k - 1) * (kapHypergraph n k).length ≤ n * n := by
  have hex := kapHypergraph_length_exact n k
  dsimp only at hex
  let D := (n - 1) / (k - 1)
  have hex' : 2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1) = 2 * D * n := hex
  have hmul : (k - 1) * (2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1)) =
      (k - 1) * (2 * D * n) := congrArg ((k - 1) * ·) hex'
  let x := (k - 1) * D
  have hsq : 2 * x * n ≤ n * n + x * x := by
    by_cases hxn : x ≤ n
    · have h1 : (n - x) * (n - x) + 2 * x * n = n * n + x * x := by
        have hadd : x + (n - x) = n := Nat.add_sub_of_le hxn
        let d := n - x
        have hn : n = x + d := hadd.symm
        rw [hn]; grind
      omega
    · have hnx : n ≤ x := by omega
      have h1 : (x - n) * (x - n) + 2 * x * n = n * n + x * x := by
        have hadd : n + (x - n) = x := Nat.add_sub_of_le hnx
        let d := x - n
        have hx : x = n + d := hadd.symm
        rw [hx]; grind
      omega
  have hxsq : x * x ≤ (k - 1) * ((k - 1) * D * (D + 1)) := by
    dsimp only [x]
    have h1 : D * D ≤ D * (D + 1) := Nat.mul_le_mul_left D (Nat.le_succ D)
    have h2 : (k - 1) * D * ((k - 1) * D) = (k - 1) * (k - 1) * (D * D) := by grind
    have h3 : (k - 1) * ((k - 1) * D * (D + 1)) = (k - 1) * (k - 1) * (D * (D + 1)) := by grind
    rw [h2, h3]
    exact Nat.mul_le_mul_left _ h1
  have hrew1 : (k - 1) * (2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1)) =
      2 * (k - 1) * (kapHypergraph n k).length + (k - 1) * ((k - 1) * D * (D + 1)) := by grind
  have hrew2 : (k - 1) * (2 * D * n) = 2 * x * n := by dsimp only [x]; grind
  omega

/-- **Lower bound on `|kapHypergraph n k|`:** For ALL `n ≥ k ≥ 2`,
    `(n - k) * (n - k) ≤ 2 * (k - 1) * |H_{n,k}|`! -/
theorem kapHypergraph_length_ge (n k : Nat) (hk : 2 ≤ k) (hn : k ≤ n) :
    (n - k) * (n - k) ≤ 2 * (k - 1) * (kapHypergraph n k).length := by
  have hex := kapHypergraph_length_exact n k
  dsimp only at hex
  let D := (n - 1) / (k - 1)
  have hex' : 2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1) = 2 * D * n := hex
  have hmul : (k - 1) * (2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1)) =
      (k - 1) * (2 * D * n) := congrArg ((k - 1) * ·) hex'
  let x := (k - 1) * D
  have hmod : (n - 1) % (k - 1) < k - 1 := Nat.mod_lt (n - 1) (by omega)
  have hdiv : (k - 1) * D + (n - 1) % (k - 1) = n - 1 := Nat.div_add_mod (n - 1) (k - 1)
  have hx_ge : n - k ≤ x := by dsimp only [x]; omega
  have hx_le : x ≤ n - 1 := by dsimp only [x]; omega
  have hrew1 : (k - 1) * (2 * (kapHypergraph n k).length + (k - 1) * D * (D + 1)) =
      2 * (k - 1) * (kapHypergraph n k).length + x * (x + (k - 1)) := by
    dsimp only [x]; grind
  have hrew2 : (k - 1) * (2 * D * n) = 2 * x * n := by dsimp only [x]; grind
  have hfact : x * (2 * n - x - (k - 1)) + x * (x + (k - 1)) = 2 * x * n := by
    rw [← Nat.mul_add]
    have hsum : (2 * n - x - (k - 1)) + (x + (k - 1)) = 2 * n := by omega
    rw [hsum]
    grind
  have hfactor1 : n - k ≤ x := hx_ge
  have hfactor2 : n - k ≤ 2 * n - x - (k - 1) := by omega
  have hprod : (n - k) * (n - k) ≤ x * (2 * n - x - (k - 1)) :=
    Nat.mul_le_mul hfactor1 hfactor2
  omega

/-- **Exact Uniform Pair-Degree Bound for `k`-AP Hypergraph (`kap_pairDeg_le`):**
    For ALL `n, k ≥ 2` and ALL distinct `x ≠ y`, `pairDeg (kapHypergraph n k) x y ≤ k * (k - 1) / 2`
    (independent of `n`!). -/
theorem kap_pairDeg_le (n k : Nat) (hk : 2 ≤ k) (x y : Nat) (hxy : x ≠ y) :
    pairDeg (kapHypergraph n k) x y ≤ k * (k - 1) / 2 := by
  -- WLOG assume `x < y` by symmetry of `pairDeg`
  have hsymm : ∀ u v, pairDeg (kapHypergraph n k) u v = pairDeg (kapHypergraph n k) v u := by
    intro u v
    unfold pairDeg
    congr 1
    apply List.filter_congr
    intro e _
    exact Bool.and_comm _ _
  suffices hlt : ∀ u v, u < v → pairDeg (kapHypergraph n k) u v ≤ k * (k - 1) / 2 by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact hlt x y h
    · rw [hsymm]; exact hlt y x h
  intro u v huv
  unfold pairDeg
  let L := (kapHypergraph n k).filter (fun e => decide (u ∈ e) && decide (v ∈ e))
  have hLnd : L.Nodup := (kapHypergraph_nodup n k hk).filter _
  -- All ordered pairs `(i, j)` with `0 ≤ i < j < k`
  let pairs : List (Nat × Nat) :=
    (List.range k).flatMap (fun i =>
      ((List.range k).filter (fun j => decide (i < j))).map (fun j => (i, j)))
  -- Map each `e ∈ L` to the pair `(i, j)` of indices of `u` and `v` in `e`!
  let idxOf (e : List Nat) (w : Nat) : Nat := e.idxOf w
  let phi : List Nat → Nat × Nat := fun e => (idxOf e u, idxOf e v)
  have hidx_mkAP : ∀ (a d i : Nat), 1 ≤ d → i < k → (mkAP k a d).idxOf (a + i * d) = i := by
    intro a d i hd hi
    have hnd := mkAP_nodup k a d hd
    have hlen := mkAP_length k a d
    have hget : (mkAP k a d)[i]'(by omega) = a + i * d := by
      simp [mkAP]
    rw [← hget]
    -- `List.idxOf_getElem` for `Nodup` list
    have hgen : ∀ (l : List Nat), l.Nodup → ∀ (m : Nat) (hm : m < l.length),
        l.idxOf (l[m]'hm) = m := by
      intro l
      induction l with
      | nil => intro _ m hm; cases hm
      | cons hd tl ih =>
        intro hl m hm
        have hnd' := List.nodup_cons.mp hl
        cases m with
        | zero => simp [List.idxOf_cons_self]
        | succ m' =>
          have hm' : m' < tl.length := by simpa using hm
          have hmem : tl[m']'hm' ∈ tl := List.getElem_mem hm'
          have hne : hd ≠ tl[m']'hm' := fun h => hnd'.1 (h ▸ hmem)
          have hneB : (hd == tl[m']'hm') = false := beq_false_of_ne hne
          simp only [List.getElem_cons_succ, List.idxOf_cons, hneB, Bool.false_eq_true, ↓reduceIte, ih hnd'.2 m' hm']
    exact hgen (mkAP k a d) hnd i (by omega)
  have hphi_mem : ∀ e ∈ L, phi e ∈ pairs := by
    intro e he
    have ⟨heH, hfilt⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
    obtain ⟨d, a, hd, _, rfl⟩ := (kapHypergraph_mem_iff hk e).mp heH
    obtain ⟨i, hi, rfl⟩ := (mkAP_mem_iff k a d u).mp hfilt.1
    obtain ⟨j, hj, rfl⟩ := (mkAP_mem_iff k a d v).mp hfilt.2
    have hij : i < j := by
      by_cases h : i < j
      · exact h
      · exfalso
        have hle : j * d ≤ i * d := Nat.mul_le_mul_right d (by omega)
        omega
    have h1 := hidx_mkAP a d i hd hi
    have h2 := hidx_mkAP a d j hd hj
    simp only [phi, idxOf, h1, h2, pairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    exact ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
  have hphi_inj : ∀ e1 ∈ L, ∀ e2 ∈ L, phi e1 = phi e2 → e1 = e2 := by
    intro e1 h1 e2 h2 hpeq
    have ⟨h1H, h1f⟩ := List.mem_filter.mp h1
    have ⟨h2H, h2f⟩ := List.mem_filter.mp h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1f h2f
    obtain ⟨d1, a1, hd1, _, rfl⟩ := (kapHypergraph_mem_iff hk e1).mp h1H
    obtain ⟨d2, a2, hd2, _, rfl⟩ := (kapHypergraph_mem_iff hk e2).mp h2H
    obtain ⟨i1, hi1, hu1⟩ := (mkAP_mem_iff k a1 d1 u).mp h1f.1
    obtain ⟨j1, hj1, hv1⟩ := (mkAP_mem_iff k a1 d1 v).mp h1f.2
    obtain ⟨i2, hi2, hu2⟩ := (mkAP_mem_iff k a2 d2 u).mp h2f.1
    obtain ⟨j2, hj2, hv2⟩ := (mkAP_mem_iff k a2 d2 v).mp h2f.2
    have h1u : idxOf (mkAP k a1 d1) u = i1 := by rw [hu1]; exact hidx_mkAP a1 d1 i1 hd1 hi1
    have h1v : idxOf (mkAP k a1 d1) v = j1 := by rw [hv1]; exact hidx_mkAP a1 d1 j1 hd1 hj1
    have h2u : idxOf (mkAP k a2 d2) u = i2 := by rw [hu2]; exact hidx_mkAP a2 d2 i2 hd2 hi2
    have h2v : idxOf (mkAP k a2 d2) v = j2 := by rw [hv2]; exact hidx_mkAP a2 d2 j2 hd2 hj2
    simp only [phi, h1u, h1v, h2u, h2v, Prod.mk.injEq] at hpeq
    obtain ⟨rfl, rfl⟩ := hpeq
    have hij : i1 < j1 := by
      by_cases h : i1 < j1
      · exact h
      · exfalso
        have hle : j1 * d1 ≤ i1 * d1 := Nat.mul_le_mul_right d1 (by omega)
        omega
    have hdiff1 : (j1 - i1) * d1 = v - u := by
      have : i1 * d1 + (j1 - i1) * d1 = j1 * d1 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hij)]
      omega
    have hdiff2 : (j1 - i1) * d2 = v - u := by
      have : i1 * d2 + (j1 - i1) * d2 = j1 * d2 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hij)]
      omega
    have hd_eq : d1 = d2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j1 - i1) (by omega)
    subst hd_eq
    have ha_eq : a1 = a2 := by omega
    subst ha_eq
    rfl
  have hmap_nd : (L.map phi).Nodup := nodup_map_of_inj_on L phi hLnd hphi_inj
  have hle_pairs : L.length ≤ pairs.length := by
    have h := length_nodup_le_of_subset (L.map phi) pairs hmap_nd (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact hphi_mem e he)
    simpa [List.length_map] using h
  -- Compute exact `pairs.length = k * (k - 1) / 2`!
  have hpairs_len : 2 * pairs.length = k * (k - 1) := by
    have hfilt_gt : ∀ (m i : Nat), ((List.range m).filter (fun j => decide (i < j))).length = m - (i + 1) := by
      intro m i
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil]
        by_cases h : i < m
        · simp [h]; omega
        · simp [h]; omega
    have hsum_pairs : ∀ (m : Nat),
        2 * ((List.range m).flatMap (fun i =>
          ((List.range m).filter (fun j => decide (i < j))).map (fun j => (i, j)))).length =
        m * (m - 1) := by
      intro m
      have hinner : ∀ (r : Nat), r ≤ m →
          2 * ((List.range r).flatMap (fun i =>
            ((List.range m).filter (fun j => decide (i < j))).map (fun j => (i, j)))).length +
          r * (r + 1) = 2 * r * m := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hle
          have hih := ih (by omega)
          rw [List.range_succ, List.flatMap_append, List.length_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
            hfilt_gt m r]
          have h1 : 2 * (m - (r + 1)) + 2 * (r + 1) = 2 * m := by omega
          have h2 : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by grind
          have h3 : 2 * (r + 1) * m = 2 * r * m + 2 * m := by grind
          omega
      have hfull := hinner m (Nat.le_refl m)
      have halg : 2 * m * m = m * (m - 1) + m * (m + 1) := by
        cases m with
        | zero => rfl
        | succ m' => simp only [Nat.add_sub_cancel]; grind
      omega
    exact hsum_pairs k
  exact Nat.le_trans hle_pairs (by omega)

/-- **Theorem 2.3 (Unconditional All-`(n, k)` Biased `k`-AP Breaker Threshold):**
    For EVERY `n ≥ 1`, `k ≥ 3`, and bias `q ≥ 1`:
    If `n * n < 2 * (k - 1) * (q + 1) ^ (k - 1)` (i.e. `q ≳ (n^2 / (2(k-1)))^{1/(k-1)}`),
    then **Breaker wins the Maker-first `(1 : q)` `k`-AP positional game on `[0, n)`**! -/
theorem kap_biased_breaker_win_all_nk (n k q : Nat) (hk : 3 ≤ k)
    (hbias : n * n < 2 * (k - 1) * (q + 1) ^ (k - 1)) :
    BreakerWinsBiased q (kapHypergraph n k) 0 (List.range n) [] := by
  apply beck_uniform_biased_breaker_win q k (by omega) (kapHypergraph n k) (List.range n)
    List.nodup_range (kapHypergraph_spec n k (by omega))
  have hle := kapHypergraph_length_le n k
  have hpos : 0 < 2 * (k - 1) := by omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hle hbias)

/-- **Theorem 2.4 (Unconditional All-`(n, k)` Biased `k`-AP Maker Threshold):**
    For EVERY `n ≥ k ≥ 3` and bias `q ≥ 1`:
    If `2 * (k - 1) * ceilRounds n q * (q * q * (k * (k - 1) / 2) * (q + 1) ^ (k - 2)) < (n - k) * (n - k)`
    (which scales as `q = Ω_k(n^{1/(k-1)})`, matching Beck 1981/82 and Cao–Clemen–English–Li 2021!),
    then **Maker wins the Maker-first `(1 : q)` `k`-AP positional game on `[0, n)`**! -/
theorem kap_biased_maker_win_all_nk (n k q : Nat) (hk : 3 ≤ k) (hn : k ≤ n)
    (hbias : 2 * (k - 1) * (ceilRounds n q * (q * q * (k * (k - 1) / 2) * (q + 1) ^ (k - 2))) <
      (n - k) * (n - k)) :
    MakerWinsBiased q (kapHypergraph n k) 0 (List.range n) [] := by
  apply beck_uniform_biased_maker_win q k (k * (k - 1) / 2) (by omega)
    (kapHypergraph n k) (List.range n) List.nodup_range
    (kapHypergraph_spec n k (by omega))
    (fun u v huv => kap_pairDeg_le n k (by omega) u v huv)
  simp only [List.length_range]
  have hge := kapHypergraph_length_ge n k (by omega) hn
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hbias hge)

/-! ## Section 6: Exact Pure-Kernel Biased 3-AP Phase-Transition Witness on `[0, 5)` -/

/-- **Theorem 2.5 (Exact Biased 3-AP Threshold `b*(AP3(5)) = 2`):**
    On `[0, 5)` (`4` nontrivial 3-APs: `[0,1,2], [1,2,3], [2,3,4], [0,2,4]`):
    1. At bias `q = 1`: **Maker wins** the Maker-first `(1 : 1)` 3-AP game (by claiming `2` first,
       forking the two disjoint pairs `{1, 3}` and `{0, 4}`!).
    2. At bias `q = 2`: **Breaker wins** the Maker-first `(1 : 2)` 3-AP game (`4 < 9 = 3^2`,
       immediately certified by `kap_biased_breaker_win_all_nk`!). -/
theorem kap_biased_3ap_exact_transition_n5 :
    MakerWinsBiased 1 (kapHypergraph 5 3) 0 (List.range 5) [] ∧
    BreakerWinsBiased 2 (kapHypergraph 5 3) 0 (List.range 5) [] := by
  constructor
  · -- Maker plays `2`, then for any Breaker reply `y ∈ [0, 1, 3, 4]`, claims the surviving fork!
    have h2mem : 2 ∈ List.range 5 := by decide
    apply MakerWinsBiased.makerMove 2 h2mem
    have hne : (List.range 5).erase 2 ≠ [] := by decide
    apply MakerWinsBiased.breakerTurn hne
    intro y hy
    have hcases : y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 := by
      have hlist : (List.range 5).erase 2 = [0, 1, 3, 4] := by decide
      rw [hlist] at hy
      simpa using hy
    have h123 : [1, 2, 3] ∈ kapHypergraph 5 3 := by decide
    have h024 : [0, 2, 4] ∈ kapHypergraph 5 3 := by decide
    rcases hcases with rfl | rfl | rfl | rfl
    · -- Breaker took `0`; Maker forks `[1, 2, 3]` by taking `1`, wait: Maker needs 2 more moves!
      -- On `q = 1`: Maker takes `1` (`[0,1,2]` blocked, `[1,2,3]` threatens `3`, `[2,3,4]` live).
      -- Wait: if Breaker takes `0`, Maker takes `3`! Now `{2, 3}` threatens BOTH `1` (`[1,2,3]`) AND `4` (`[2,3,4]`)!
      have h3m : 3 ∈ ((List.range 5).erase 2).erase 0 := by decide
      apply MakerWinsBiased.makerMove 3 h3m
      apply MakerWinsBiased.breakerTurn (by decide)
      intro z hz
      have hlist : (((List.range 5).erase 2).erase 0).erase 3 = [1, 4] := by decide
      rw [hlist] at hz
      have h234 : [2, 3, 4] ∈ kapHypergraph 5 3 := by decide
      rcases (by simpa using hz : z = 1 ∨ z = 4) with rfl | rfl
      · apply MakerWinsBiased.makerMove 4 (by decide)
        exact MakerWinsBiased.won ⟨[2, 3, 4], h234, by decide⟩
      · apply MakerWinsBiased.makerMove 1 (by decide)
        exact MakerWinsBiased.won ⟨[1, 2, 3], h123, by decide⟩
    · -- Breaker took `1`; Maker takes `4` (threatening `0` via `[0,2,4]` AND `3`? No, `{2,4}` only threatens `0`!).
      -- Wait: if Breaker takes `1`, `{2, 0}` threatens `4` (`[0,2,4]`), `{2, 3}` threatens `4` (`[2,3,4]`),
      -- so Maker takes `4`? No, Maker takes `0`? If Maker takes `0`, Breaker takes `4` and blocks both `[0,2,4]` and `[2,3,4]`!
      -- If Maker takes `4`, Maker has `{2, 4}`, which threatens `0` (`[0,2,4]`) AND `3` (`[2,3,4]`)!!
      have h4m : 4 ∈ ((List.range 5).erase 2).erase 1 := by decide
      apply MakerWinsBiased.makerMove 4 h4m
      apply MakerWinsBiased.breakerTurn (by decide)
      intro z hz
      have hlist : (((List.range 5).erase 2).erase 1).erase 4 = [0, 3] := by decide
      rw [hlist] at hz
      have h234 : [2, 3, 4] ∈ kapHypergraph 5 3 := by decide
      rcases (by simpa using hz : z = 0 ∨ z = 3) with rfl | rfl
      · apply MakerWinsBiased.makerMove 3 (by decide)
        exact MakerWinsBiased.won ⟨[2, 3, 4], h234, by decide⟩
      · apply MakerWinsBiased.makerMove 0 (by decide)
        exact MakerWinsBiased.won ⟨[0, 2, 4], h024, by decide⟩
    · -- Breaker took `3`; symmetric to `1`: Maker takes `0`, threatening `1` (`[0,1,2]`) AND `4` (`[0,2,4]`)!
      have h0m : 0 ∈ ((List.range 5).erase 2).erase 3 := by decide
      apply MakerWinsBiased.makerMove 0 h0m
      apply MakerWinsBiased.breakerTurn (by decide)
      intro z hz
      have hlist : (((List.range 5).erase 2).erase 3).erase 0 = [1, 4] := by decide
      rw [hlist] at hz
      have h012 : [0, 1, 2] ∈ kapHypergraph 5 3 := by decide
      rcases (by simpa using hz : z = 1 ∨ z = 4) with rfl | rfl
      · apply MakerWinsBiased.makerMove 4 (by decide)
        exact MakerWinsBiased.won ⟨[0, 2, 4], h024, by decide⟩
      · apply MakerWinsBiased.makerMove 1 (by decide)
        exact MakerWinsBiased.won ⟨[0, 1, 2], h012, by decide⟩
    · -- Breaker took `4`; symmetric to `0`: Maker takes `1`, threatening `0` (`[0,1,2]`) AND `3` (`[1,2,3]`)!
      have h1m : 1 ∈ ((List.range 5).erase 2).erase 4 := by decide
      apply MakerWinsBiased.makerMove 1 h1m
      apply MakerWinsBiased.breakerTurn (by decide)
      intro z hz
      have hlist : (((List.range 5).erase 2).erase 4).erase 1 = [0, 3] := by decide
      rw [hlist] at hz
      have h012 : [0, 1, 2] ∈ kapHypergraph 5 3 := by decide
      rcases (by simpa using hz : z = 0 ∨ z = 3) with rfl | rfl
      · apply MakerWinsBiased.makerMove 3 (by decide)
        exact MakerWinsBiased.won ⟨[1, 2, 3], h123, by decide⟩
      · apply MakerWinsBiased.makerMove 0 (by decide)
        exact MakerWinsBiased.won ⟨[0, 1, 2], h012, by decide⟩
  · -- At `q = 2`: `5 * 5 = 25 < 36 = 2 * 2 * 3^2`, immediate from Theorem 2.3!
    exact kap_biased_breaker_win_all_nk 5 3 2 (by decide) (by decide)

end FrontierSplit
