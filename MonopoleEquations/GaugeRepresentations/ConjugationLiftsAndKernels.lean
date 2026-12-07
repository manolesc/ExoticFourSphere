import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

def swapFirstSecondFactor : QuaternionInnerProductSpace (Fin 4) →L[ℝ] QuaternionInnerProductSpace (Fin 4) := QuaternionInnerProductSpace.rightMatrixAction fun m n =>
  (1 / 2 : ℝ) • ((if m = n then 1 else 0) + ∑ j, quaternionCoords (imaginaryUnits j * quaternionBasis n) m • imaginaryUnits j)

def swapFactorsOneThree : QuaternionInnerProductSpace (Fin 4) →L[ℝ] QuaternionInnerProductSpace (Fin 4) := QuaternionInnerProductSpace.rightMatrixAction fun m n =>
  (1 / 2 : ℝ) • ((if m = n then 1 else 0) - ∑ j, quaternionCoords (quaternionBasis n * imaginaryUnits j) m • imaginaryUnits j)

def TrifundamentalSwapMomentMaps : Prop := ∀ A : QuaternionInnerProductSpace (Fin 4), trifundamentalMomentFirst (fun m => swapFirstSecondFactor A m) = trifundamentalMomentSecond (fun m => A m) ∧
  trifundamentalMomentSecond (fun m => swapFirstSecondFactor A m) = trifundamentalMomentFirst (fun m => A m) ∧ trifundamentalMomentThird (fun m => swapFirstSecondFactor A m) = trifundamentalMomentThird (fun m => A m) ∧
  normSqSum (fun m => swapFirstSecondFactor A m) = normSqSum (fun m => A m)

def TrifundamentalMomentNormSqSum : Prop := ∀ A : Fin 4 → ℍ, matrixEntriesSqSum (trifundamentalMomentFirst A) + matrixEntriesSqSum (trifundamentalMomentSecond A) + matrixEntriesSqSum (trifundamentalMomentThird A) = 3 * normSqSum A ^ 2

def TrifundamentalMomentThirdZeroDichotomy : Prop := ∀ A : Fin 4 → ℍ, trifundamentalMomentThird A = 0 → trifundamentalMomentFirst A = 0 ∨ trifundamentalMomentSecond A = 0

def TrifundamentalRankOneOfMomentZero : Prop := ∀ A : Fin 4 → ℍ, trifundamentalMomentSecond A = 0 → trifundamentalMomentThird A = 0 →
  ∃ (φ : ℍ) (e : Fin 4 → ℝ), ∑ m, e m ^ 2 = 1 ∧ (∀ m, A m = e m • φ) ∧ trifundamentalMomentFirst A = quaternionMomentMatrix φ ∧ normSqSum A = ‖φ‖ ^ 2

def ConjImMatrixSurjective : Prop := ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O * O.transpose = 1 → O.det = 1 →
  ∃ g : ℍ, ‖g‖ = 1 ∧ ∀ k l, conjImMatrix g k l = O k l

def ConjImMatrixKernelSign : Prop := ∀ g : ℍ, ‖g‖ = 1 → (Matrix.of (conjImMatrix g) * (Matrix.of (conjImMatrix g)).transpose = 1 ∧
  (Matrix.of (conjImMatrix g)).det = 1 ∧ ((∀ k l, conjImMatrix g k l = if k = l then 1 else 0) ↔ g = 1 ∨ g = -1))

def IsSign (e : ℝ) : Prop := e = 1 ∨ e = -1

def centralElement (e : Fin r → ℝ) (z : Fin s → ℂ) : GaugeAmbientAlgebra r s := (fun a => (e a : ℍ), z)

def BifundamentalRepKernel : Prop := ∀ g ∈ unitary (GaugeAmbientAlgebra 2 1), bifundamentalRep.groupAction g = 1 ↔
  ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![e₁]

def BifundamentalDoubletFirstRepKernel : Prop := ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g = 1 ↔
  ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![e₁, e₁]

def BifundamentalDoubletSecondRepKernel : Prop := ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletSecondRep.groupAction g = 1 ↔
  ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![e₁, e₂]

def BifundamentalTrifundamentalRepKernel : Prop := ∀ g ∈ unitary (GaugeAmbientAlgebra 3 1), bifundamentalTrifundamentalRep.groupAction g = 1 ↔
  ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂, e₁ * e₂] ![e₁]

def CentralStabilizerActsTriviallyOnBlocks : Prop :=
  (∀ e z v, (∀ a, IsSign (e a)) → bifundamentalRep.groupAction (centralElement e z) v = v → v ≠ 0 → z 0 = e 0) ∧
  (∀ e z v, (∀ a, IsSign (e a)) → bifundamentalDoubletFirstRep.groupAction (centralElement e z) v = v →
    ((∃ i, v (.inl i) ≠ 0) → z 0 = e 0) ∧ ((∃ b, v (.inr b) ≠ 0) → z 1 = e 0)) ∧
  (∀ e z v, (∀ a, IsSign (e a)) → bifundamentalDoubletSecondRep.groupAction (centralElement e z) v = v →
    ((∃ i, v (.inl i) ≠ 0) → z 0 = e 0) ∧ ((∃ b, v (.inr b) ≠ 0) → z 1 = e 1)) ∧
  (∀ e z v, (∀ a, IsSign (e a)) → bifundamentalTrifundamentalRep.groupAction (centralElement e z) v = v →
    ((∃ i, v (.inl i) ≠ 0) → z 0 = e 0) ∧ ((∃ m, v (.inr m) ≠ 0) → e 2 = e 0 * e 1))

def InfinitesimalCentralStabilizerVanishesOnBlocks : Prop :=
  (∀ ξ v, (∀ p, ξ (.inl p) = 0) → bifundamentalRep.infinitesimalAction ξ v = 0 → v ≠ 0 → ξ = 0) ∧
  (∀ ξ v, (∀ p, ξ (.inl p) = 0) → bifundamentalDoubletFirstRep.infinitesimalAction ξ v = 0 →
    ((∃ i, v (.inl i) ≠ 0) → ξ (.inr 0) = 0) ∧ ((∃ b, v (.inr b) ≠ 0) → ξ (.inr 1) = 0)) ∧
  (∀ ξ v, (∀ p, ξ (.inl p) = 0) → bifundamentalDoubletSecondRep.infinitesimalAction ξ v = 0 →
    ((∃ i, v (.inl i) ≠ 0) → ξ (.inr 0) = 0) ∧ ((∃ b, v (.inr b) ≠ 0) → ξ (.inr 1) = 0)) ∧
  (∀ ξ v, (∀ p, ξ (.inl p) = 0) → bifundamentalTrifundamentalRep.infinitesimalAction ξ v = 0 → (∃ i, v (.inl i) ≠ 0) → ξ = 0)

def MomentMapVanishingOnStrata : Prop :=
  (∀ v k j, (∀ i, v (.inl i) = 0) → bifundamentalDoubletFirstRep.momentMap v k (.inl (1, j)) = 0 ∧ bifundamentalDoubletFirstRep.momentMap v k (.inr 0) = 0) ∧
  (∀ v k j, (∀ i, v (.inl i) = 0) → bifundamentalDoubletSecondRep.momentMap v k (.inl (0, j)) = 0 ∧ bifundamentalDoubletSecondRep.momentMap v k (.inr 0) = 0) ∧
  (∀ v k j, (∀ m, v (.inr m) = 0) → bifundamentalTrifundamentalRep.momentMap v k (.inl (2, j)) = 0) ∧
  (∀ v k, (∀ i, v (.inl i) = 0) → bifundamentalTrifundamentalRep.momentMap v k (.inr 0) = 0)

def GaugeAmbientAlgebra.conjFactor (b : Fin s) (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s := (g.1, fun c => if c = b then star (g.2 c) else g.2 c)

def InfinitesimalGaugeAlgebra.conjFactorDifferential (b : Fin s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  InfinitesimalGaugeAlgebra.couplingScale (Sum.elim (fun _ => 1) fun c => if c = b then -1 else 1)

structure QuaternionicRepresentation.IsConjFactorLift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (b : Fin s) (c : V →L[ℝ] V) : Prop where
  mul_self_eq_one : c * c = 1
  inner_apply_comm : ∀ v w, ⟪c v, w⟫ = ⟪v, c w⟫
  commute_quaternionMul : ∀ a, c * P.quaternionMul a = P.quaternionMul a * c
  mul_groupAction_eq : ∀ g, c * P.groupAction g = P.groupAction (GaugeAmbientAlgebra.conjFactor b g) * c
  mul_infinitesimalAction_eq : ∀ ξ, c * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) * c
  polarizedMomentMap_map_map : ∀ a v w, P.polarizedMomentMap a (c v) (c w) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (P.polarizedMomentMap a v w)

def bifundamentalConjSign (i j : BifundamentalIndex) : ℍ := if i = j then (if i.1 = 0 then 1 else -1) else 0

def bifundamentalConj : QuaternionInnerProductSpace BifundamentalIndex →L[ℝ] QuaternionInnerProductSpace BifundamentalIndex := QuaternionInnerProductSpace.rightMatrixAction bifundamentalConjSign

def bifundamentalSumConj {κ : Type} [Fintype κ] [DecidableEq κ] : QuaternionInnerProductSpace (BifundamentalIndex ⊕ κ) →L[ℝ] QuaternionInnerProductSpace (BifundamentalIndex ⊕ κ) :=
  QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal bifundamentalConjSign fun a b => if a = b then 1 else 0)

def ConjFactorIsAutomorphism : Prop := ∀ (r s : ℕ) (b : Fin s), (∀ g h : GaugeAmbientAlgebra r s, GaugeAmbientAlgebra.conjFactor b (g * h) = GaugeAmbientAlgebra.conjFactor b g * GaugeAmbientAlgebra.conjFactor b h) ∧
  (∀ g : GaugeAmbientAlgebra r s, GaugeAmbientAlgebra.conjFactor b (star g) = star (GaugeAmbientAlgebra.conjFactor b g) ∧ GaugeAmbientAlgebra.conjFactor b (GaugeAmbientAlgebra.conjFactor b g) = g ∧
    (g ∈ unitary (GaugeAmbientAlgebra r s) → GaugeAmbientAlgebra.conjFactor b g ∈ unitary (GaugeAmbientAlgebra r s))) ∧ GaugeAmbientAlgebra.conjFactor b (1 : GaugeAmbientAlgebra r s) = 1 ∧
  (∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = GaugeAmbientAlgebra.conjFactor b (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) ∧ InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = ξ) ∧
  (∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) (InfinitesimalGaugeAlgebra.conjFactorDifferential b η) ∧
    ⟪InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ, InfinitesimalGaugeAlgebra.conjFactorDifferential b η⟫ = ⟪ξ, η⟫) ∧
  (∀ (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s), InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.conjFactor b g) (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ)) ∧
  ContDiff ℝ ∞ (GaugeAmbientAlgebra.conjFactor b : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s)

def RepsHaveConjFactorLift : Prop := bifundamentalRep.IsConjFactorLift 0 bifundamentalConj ∧ bifundamentalDoubletFirstRep.IsConjFactorLift 0 bifundamentalSumConj ∧ bifundamentalDoubletSecondRep.IsConjFactorLift 0 bifundamentalSumConj ∧ bifundamentalTrifundamentalRep.IsConjFactorLift 0 bifundamentalSumConj

def doubletCouplings (t₀ t' : ℝ) : GaugeFactor 2 2 → ℝ := Sum.elim ![1, 1 / 2] ![t₀, t']

def bifundamentalCouplings (t₀ : ℝ) : GaugeFactor 2 1 → ℝ := Sum.elim ![1, 1 / 2] ![t₀]

def doubletFirstDefect (t₀ t' : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : ℝ :=
  doubletFirstSumOfSquares (fun i => v (.inl i)) (fun b => v (.inr b)) + (t₀ - 1) * vectorEntriesSqSum (bifundamentalMomentCircle fun i => v (.inl i))
    + (t' - 2) * vectorEntriesSqSum (doubletMomentCircle fun b => v (.inr b))

def DoubletFirstMomentNormSqDecomp : Prop := ∀ t₀ t' v, bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v = ‖v‖ ^ 4 / 3 + doubletFirstDefect t₀ t' v ∧
  (1 ≤ t₀ → 2 ≤ t' → 0 ≤ doubletFirstDefect t₀ t' v)

def WeightedMomentMapNormSqLowerBounds : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ →
  (2 ≤ t' → ∀ v, 1 / 3 * ‖v‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v) ∧
  (∀ v, 1 * ‖v‖ ^ 4 ≤ bifundamentalRep.weightedMomentMapNormSq (bifundamentalCouplings t₀) v) ∧
  (1 ≤ t' → ∀ v, 1 / 9 * ‖v‖ ^ 4 + (t' - 1) * vectorEntriesSqSum (doubletMomentCircle fun b => v (.inr b)) ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v)

def DoubletMomentCircleSqSumFormula : Prop := ∀ x : Fin 2 → ℍ, vectorEntriesSqSum (doubletMomentCircle x) = 4 * (‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 - ⟪x 0, x 1⟫ ^ 2)

def QuaternionicRepresentation.quaternionicOrbitMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (v : V) :
    (Fin 4 → InfinitesimalGaugeAlgebra r s) →L[ℝ] V :=
  ∑ m : Fin 4, P.quaternionMul (quaternionBasis m) ∘L P.infinitesimalAction.flip v ∘L ContinuousLinearMap.proj m

def firstRepBasePoint (σ : ℝ) : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim
  (fun i => (![![1, 0, 0], ![0, σ / √2, σ / √2]] i.1 i.2 : ℝ) • imaginaryUnits i.2) ![1, 0])

def FirstRepBasePointMomentProperties : Prop := ∀ σ, IsSign σ → ‖firstRepBasePoint σ‖ ^ 2 = 3 ∧
  (∀ t₀ t' k, InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k) =
    if k = 0 then InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0)) else 0) ∧
  (∀ t₀ t', doubletFirstDefect t₀ t' (firstRepBasePoint σ) = 0) ∧ bifundamentalSumConj (firstRepBasePoint σ) = firstRepBasePoint (-σ) ∧
  ∀ p : ℍ, ‖p‖ = 1 → p.imJ = 0 → p.imK = 0 → bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) (firstRepBasePoint σ)) = firstRepBasePoint σ

def FirstRepBasePointStabilizerTrivial : Prop := ∀ σ, IsSign σ → ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2),
  bifundamentalDoubletFirstRep.groupAction g (firstRepBasePoint σ) = firstRepBasePoint σ → bifundamentalDoubletFirstRep.groupAction g = 1

def FirstRepBasePointOrbitMapBijective : Prop := ∀ σ, IsSign σ → Function.Bijective (bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ))

end MonopoleEquations
