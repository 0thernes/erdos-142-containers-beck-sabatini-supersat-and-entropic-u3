/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Palomar Challenge Specification (`Challenge.lean`):
15 statement-only `Prop` specifications (3 per pillar across all 5 pillars).
Zero `sorry`, zero `axiom`. `Solution.lean` independently discharges every specification
and `VerifyAxioms.lean` audits `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
-/
import FrontierSplit.Core
import FrontierSplit.HypergraphContainers
import FrontierSplit.BiasedMakerBreaker
import FrontierSplit.SabatiniNonAbelianTransfer
import FrontierSplit.SupersaturationAndOffDiag
import FrontierSplit.EntropicGowersAndKnappCap

namespace Challenge

open FrontierSplit
open FrontierSplit.HypergraphContainers

/-! ### Pillar 1 (`M26` Split): Hypergraph Containers & Yang Deferred Constraints -/

def KleitmanWinstonGraphContainerAndCounting : Prop :=
  (∀ (adj : Nat → Nat → Bool), (∀ u, adj u u = false) →
    ∀ (n d : Nat) (I : Nat → Bool), IsGraphIndep adj I →
      let F := (kwEncode adj d I (List.range n)).1
      let C := (kwEncode adj d I (List.range n)).2
      (∀ x ∈ F, I x = true) ∧ F.Nodup ∧ C.Nodup ∧
      (∀ x < n, I x = true → x ∈ F ∨ x ∈ C) ∧
      (∀ v ∈ C, degIn adj C v < d) ∧
      F.length * (d + 1) + C.length ≤ n ∧
      kwDecode adj d F (List.range n) = C) ∧
  (∀ (indepFam fps : List (List Nat)) (fp cont : List Nat → List Nat),
    indepFam.Nodup → (∀ S ∈ indepFam, fp S ∈ fps) →
    (∀ F ∈ fps, (cont F).Nodup) → (∀ S ∈ indepFam, S.Nodup) →
    (∀ S1 ∈ indepFam, ∀ S2 ∈ indepFam, (∀ x, x ∈ S1 ↔ x ∈ S2) → S1 = S2) →
    (∀ S ∈ indepFam, ∀ x ∈ fp S, x ∈ S) →
    (∀ S ∈ indepFam, ∀ x ∈ S, x ∈ fp S ∨ x ∈ cont (fp S)) →
    indepFam.length ≤ sumNat fps (fun F => 2 ^ (cont F).length))

def BaloghMorrisSamotij3UniformScythe : Prop :=
  ∀ (H : List Edge3), H.Nodup → (∀ e ∈ H, IsValidEdge3 e) →
    ∀ (n d2 Mstop Δ2 Δmin : Nat),
      (∀ u v, codeg3 H u v ≤ Δ2) →
      Δmin * n ≤ 3 * (Mstop + 1) →
      ∀ (I : Nat → Bool), IsH3Indep H I →
        let res := bms3Encode H d2 Mstop I (List.range n)
        let F2 := res.1
        let F3 := res.2.1
        let C := res.2.2.1
        let G := res.2.2.2
        (∀ x ∈ F2, I x = true) ∧ (∀ x ∈ F3, I x = true) ∧
        F2.Nodup ∧ F3.Nodup ∧ C.Nodup ∧
        (∀ x < n, I x = true → x ∈ F2 ∨ x ∈ F3 ∨ x ∈ C) ∧
        (cleanEdges3 H C G).length ≤ Mstop ∧
        (∀ w ∈ C, degG2 G w < d2) ∧
        F2.length * (d2 + 1) + C.length ≤ n ∧
        F3.length * Δmin ≤ n * (d2 + Δ2) ∧
        bms3Decode H d2 Mstop F2 F3 (List.range n) = (C, G)

def YangDeferredConstraintCountingAndZ7StrictGain : Prop :=
  (∀ (indepBoth fps : List (List Nat)) (fp cont : List Nat → List Nat)
      (IsDefIndep : List Nat → Prop) (defBound : List Nat → Nat),
    indepBoth.Nodup → (∀ S ∈ indepBoth, fp S ∈ fps) →
    (∀ S ∈ indepBoth, S.Nodup) →
    (∀ S1 ∈ indepBoth, ∀ S2 ∈ indepBoth, (∀ x, x ∈ S1 ↔ x ∈ S2) → S1 = S2) →
    (∀ S ∈ indepBoth, ∀ x ∈ fp S, x ∈ S) →
    (∀ S ∈ indepBoth, ∀ x ∈ S, x ∈ fp S ∨ x ∈ cont (fp S)) →
    (∀ S ∈ indepBoth, ∀ R : List Nat, (∀ x ∈ R, x ∈ S) → IsDefIndep R) →
    (∀ F ∈ fps, ∀ fam : List (List Nat), fam.Nodup →
      (∀ R ∈ fam, R.Nodup ∧ (∀ x ∈ R, x ∈ cont F) ∧ IsDefIndep R) →
      (∀ R1 ∈ fam, ∀ R2 ∈ fam, (∀ x, x ∈ R1 ↔ x ∈ R2) → R1 = R2) →
      fam.length ≤ defBound (cont F)) →
    indepBoth.length ≤ sumNat fps (fun F => defBound (cont F))) ∧
  (((List.range 128).filter isAp3FreeZ7).length = 43 ∧
   ((List.range 128).filter (fun m => isAp3FreeZ7 m && isC7Indep m)).length = 22 ∧
   22 * 2 < 45 ∧ 43 < 128)

/-! ### Pillar 2 (`M25` Split): Biased `(1:q)` Maker–Breaker & Beck Potential Criteria -/

def BeckBiasedBreakerAndErdosSelfridge : Prop :=
  (∀ (q k : Nat), 1 ≤ k → ∀ (H : List (List Nat)) (V : List Nat), V.Nodup →
    (∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ V) →
    H.length < (q + 1) ^ (k - 1) → BreakerWinsBiased q H 0 V []) ∧
  (∀ (k : Nat), 1 ≤ k → ∀ (H : List (List Nat)) (V : List Nat), V.Nodup →
    (∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ V) →
    H.length < 2 ^ (k - 1) → BreakerWinsBiased 1 H 0 V [])

def BeckBiasedMakerPairDegreeCriterion : Prop :=
  ∀ (q k Δ2 : Nat), 2 ≤ k → ∀ (H : List (List Nat)) (V : List Nat), V.Nodup →
    (∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ V) →
    (∀ u v, u ≠ v → pairDeg H u v ≤ Δ2) →
    ceilRounds V.length q * (q * q * Δ2 * (q + 1) ^ (k - 2)) < H.length →
    MakerWinsBiased q H 0 V []

def KapBiasedThresholdsAllNKAndN5Transition : Prop :=
  (∀ (n k q : Nat), 3 ≤ k → n * n < 2 * (k - 1) * (q + 1) ^ (k - 1) →
    BreakerWinsBiased q (kapHypergraph n k) 0 (List.range n) []) ∧
  (∀ (n k q : Nat), 3 ≤ k → k ≤ n →
    2 * (k - 1) * (ceilRounds n q * (q * q * (k * (k - 1) / 2) * (q + 1) ^ (k - 2))) < (n - k) * (n - k) →
    MakerWinsBiased q (kapHypergraph n k) 0 (List.range n) []) ∧
  (MakerWinsBiased 1 (kapHypergraph 5 3) 0 (List.range 5) [] ∧
   BreakerWinsBiased 2 (kapHypergraph 5 3) 0 (List.range 5) [])

/-! ### Pillar 3 (`M18` Split): Sabatini Class-2 Nilpotent & Non-Abelian Coset Transfer -/

def SabatiniClass2AbelianTransfer : Prop :=
  ∀ {N : Nat} (G : FinGroup N), IsClass2 G →
    ∀ (D A : Fin N → Bool) (gens : List (Fin N)),
      (∀ x y : Fin N, D (comm G x y) = true) →
      SelfCentralizingAbelian G A gens →
      ∀ (k R_A : Nat),
        (∀ B : Fin N → Bool, IsProgFreeIn G A k B → FinGroup.cardFin B ≤ R_A) →
        ∀ (S : Fin N → Bool), IsProgFree G k S →
          N ≤ FinGroup.cardFin A * (FinGroup.cardFin D) ^ gens.length ∧
          FinGroup.cardFin A * FinGroup.cardFin S ≤ N * R_A

def SabatiniHeisenbergAndDihedralAllModuli : Prop :=
  (∀ (p : Nat) (hp : 2 ≤ p) (k R : Nat),
    (∀ B : Fin (p * p * p) → Bool,
      IsProgFreeIn (heisGroup p hp) (heisAbelianSub p) k B → FinGroup.cardFin B ≤ R) →
    ∀ S : Fin (p * p * p) → Bool, IsProgFree (heisGroup p hp) k S →
      FinGroup.cardFin S ≤ p * R) ∧
  (∀ (m : Nat) (hm : 1 ≤ m) (k R : Nat),
    (∀ B : Fin (2 * m) → Bool,
      IsProgFreeIn (dihedralGroup m hm) (dihRotSub m) k B → FinGroup.cardFin B ≤ R) →
    ∀ S : Fin (2 * m) → Bool, IsProgFree (dihedralGroup m hm) k S →
      FinGroup.cardFin S ≤ 2 * R)

def NonAbelianEqVsProgLeftCosetS3 : Prop :=
  let G := dihedralGroup 3 (by decide)
  let H := dihRotSub 3
  let gH := s3ReflectionCoset
  eq3APCount G H = 6 ∧ prog3APCount G H = 6 ∧
  eq3APCount G gH = 0 ∧ prog3APCount G gH = 6 ∧
  FinGroup.cardFin H = 3 ∧ FinGroup.cardFin gH = 3 ∧
  (∀ mask : Fin 8,
    let B : Fin 6 → Bool := fun x =>
      if x.val < 3 then ((mask.val >>> x.val) &&& 1) == 1 else false
    eq3APCount G B = 0 → FinGroup.cardFin B ≤ 2)

/-! ### Pillar 4 (`B16` + `B04` Partials): Supersaturation Shockwave & Asymmetric 4-AP Decoupling -/

def SupersaturationShockwaveAndLinearBound : Prop :=
  (∀ (N k R : Nat), 2 ≤ k →
    (∀ B : Nat → Bool, kapCount N k B = 0 → cardRange N B ≤ R) →
    ∀ (t : Nat) (A : Nat → Bool), kapCount N k A ≤ t → cardRange N A ≤ R + kapCount N k A) ∧
  (checkR3Exact 3 2 0b011 = true ∧ checkEdgeSupersat3 3 2 1 0b111 = true ∧
   checkR3Exact 4 3 0b1011 = true ∧ checkEdgeSupersat3 4 3 2 0b1111 = true ∧
   checkR3Exact 5 4 0b11011 = true ∧ checkEdgeSupersat3 5 4 4 0b11111 = true ∧
   checkR3Exact 6 4 0b011011 = true ∧ checkEdgeSupersat3 6 4 2 0b110111 = true ∧
   checkR3Exact 7 4 0b0011011 = true ∧ checkEdgeSupersat3 7 4 1 0b1100111 = true ∧
   checkR3Exact 8 4 0b00011011 = true ∧ checkEdgeSupersat3 8 4 1 0b01100111 = true ∧
   checkR3Exact 9 5 0b110001011 = true ∧ checkEdgeSupersat3 9 5 2 0b110001111 = true ∧
   checkR3Exact 10 5 0b0110001011 = true ∧ checkEdgeSupersat3 10 5 1 0b1011000111 = true)

def VarnavidesAllKQuadraticAndPopularDifference : Prop :=
  (∀ (N m k D R_m : Nat), 2 ≤ k → k ≤ m → (m - 1) * D < N →
    (∀ B : Nat → Bool, kapCount m k B = 0 → cardRange m B ≤ R_m) →
    ∀ A : Nat → Bool,
      D * m * cardRange N A ≤
        D * N * R_m + m * (m * (m - 1) / 2) * kapCount N k A + m * (m - 1) * D * (D + 1)) ∧
  (∀ (N k : Nat), 2 ≤ k → k ≤ N → ∀ A : Nat → Bool,
    ∃ d, 1 ≤ d ∧ d ≤ (N - 1) / (k - 1) ∧
      kapCount N k A ≤ ((N - 1) / (k - 1)) * kapCountAtStep N k d A)

def Asymmetric4ApU3DecouplingAndOffDiagAvoidance : Prop :=
  (∀ (N : Nat), 0 < N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 →
    ∀ (f0 f1 f2 f3 : Nat → Int),
      (∀ x, f0 x * f0 x ≤ 1) → (∀ x, f1 x * f1 x ≤ 1) → (∀ x, f2 x * f2 x ≤ 1) →
      (T4_asym N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * U3_pow8 N f3) ∧
  (∀ N : Nat, 4 ≤ N →
    let a := N / 4
    let A0 : Nat → Bool := fun x => decide (x < a)
    let A1 : Nat → Bool := fun x => decide (x < a)
    let A2 : Nat → Bool := fun x => decide (2 * a ≤ x ∧ x < N - a)
    let A3 : Nat → Bool := fun _ => true
    (∀ x < N, ∀ d, ¬ (A0 x = true ∧ A1 ((x + d) % N) = true ∧
      A2 ((x + 2 * d) % N) = true ∧ A3 ((x + 3 * d) % N) = true)) ∧
    cardRange N A0 = a ∧ cardRange N A1 = a ∧ cardRange N A2 = N - 3 * a ∧ cardRange N A3 = N ∧
    N ^ 4 ≤ 196 * (cardRange N A0 * cardRange N A1 * cardRange N A2 * cardRange N A3))

/-! ### Pillar 5 (`B21` Partial + Hiep Han `arXiv:2612.35167`): Entropic `U^3/U^4` & Discrete Knapp Cap -/

def ExactZeroLogGibbsCMIAndLoomisWhitney3D : Prop :=
  (∀ {α : Type} (L : List α) (p q : α → Nat), sumNat L p = sumNat L q →
    prodNat L (fun i => q i ^ p i) ≤ prodNat L (fun i => p i ^ p i)) ∧
  (∀ {α β γ : Type} (LX : List α) (LY : List β) (LZ : List γ) (S : α → β → γ → Bool),
    let p (x : α) (y : β) (z : γ) : Nat := if S x y z then 1 else 0
    let pXY (x : α) (y : β) := sumNat LZ (fun z => p x y z)
    let pYZ (y : β) (z : γ) := sumNat LX (fun x => p x y z)
    let pXZ (x : α) (z : γ) := sumNat LY (fun y => p x y z)
    let N := sumNat LX (fun x => sumNat LY (fun y => pXY x y))
    let Mxy := ((LX.flatMap (fun x => LY.map (fun y => (x, y)))).filter (fun u => decide (0 < pXY u.1 u.2))).length
    let Myz := ((LY.flatMap (fun y => LZ.map (fun z => (y, z)))).filter (fun u => decide (0 < pYZ u.1 u.2))).length
    let Mxz := ((LX.flatMap (fun x => LZ.map (fun z => (x, z)))).filter (fun u => decide (0 < pXZ u.1 u.2))).length
    N ^ 2 ≤ Mxy * Myz * Mxz)

def EntropicU3U4PositivityVsLinearSpectralFailure : Prop :=
  (∀ (N : Nat) (A : Nat → Bool),
    let L3 := (List.range N).flatMap (fun h1 =>
      (List.range N).flatMap (fun h2 => (List.range N).map (fun h3 => (h1, h2, h3))))
    let f : Nat × Nat × Nat → Nat := fun h => cube3Fiber N A h.1 h.2.1 h.2.2
    let S3 := sumNat L3 f
    S3 ^ S3 ≤ (N ^ 3) ^ S3 * prodNat L3 (fun h => f h ^ f h)) ∧
  (∀ (N : Nat) (A : Nat → Bool),
    let L4 := (List.range N).flatMap (fun h1 =>
      (List.range N).flatMap (fun h2 =>
        (List.range N).flatMap (fun h3 => (List.range N).map (fun h4 => (h1, h2, h3, h4)))))
    let f : Nat × Nat × Nat × Nat → Nat := fun h => cube4Fiber N A h.1 h.2.1 h.2.2.1 h.2.2.2
    let S4 := sumNat L4 f
    S4 ^ S4 ≤ (N ^ 4) ^ S4 * prodNat L4 (fun h => f h ^ f h)) ∧
  (sumInt (List.range 11) legendre11 = 0 ∧
   T4_asym 11 legendre11 legendre11 legendre11 legendre11 = -40 ∧
   T4_asym 11 signedQR11 signedQR11 signedQR11 signedQR11 = -39)

def KnappParaboloidExactEnergyAndAP3AllOddPrimes : Prop :=
  (∀ p : Nat, (vec4List p).length = p ^ 4) ∧
  (∀ p : Nat, IsPrime p → 3 ≤ p → knappEnergy p + p ^ 7 = p ^ 11 + p ^ 8) ∧
  (∀ p : Nat, IsPrime p → 3 ≤ p →
    isotropic4Count p + p = p ^ 3 + p ^ 2 ∧
    knappAP3Count p + p ^ 5 = p ^ 7 + p ^ 6) ∧
  (isotropic4Count 3 = 33 ∧ isotropic4Count 5 = 145)

end Challenge
