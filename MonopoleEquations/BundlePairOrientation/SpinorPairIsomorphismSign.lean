import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.SpinorPairIsomorphism

section
variable {R : Type*} [Ring R]

theorem mul_add_one_sub_mul_mul_add_one_sub_of_idempotent {p X Y : R} (hp : p * p = p) (_hX : Commute p X) (hY : Commute p Y) :
    (X * p + (1 - p)) * (Y * p + (1 - p)) = X * Y * p + (1 - p) := by
  have e1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have e2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have e3 : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, e1, sub_zero]
  have hY' : (1 - p) * Y = Y * (1 - p) := ((Commute.one_left Y).sub_left hY).eq
  calc (X * p + (1 - p)) * (Y * p + (1 - p))
      = X * (p * Y) * p + X * (p * (1 - p)) + ((1 - p) * Y) * p + (1 - p) * (1 - p) := by noncomm_ring
    _ = X * Y * (p * p) + X * (p * (1 - p)) + Y * ((1 - p) * p) + (1 - p) * (1 - p) := by
        rw [hY.eq, hY']; noncomm_ring
    _ = X * Y * p + (1 - p) := by rw [hp, e1, e2, e3]; noncomm_ring

theorem mul_add_one_sub_mul_add_one_sub_eq_self_of_add_eq_one {p q A : R} (hpq : p + q = 1) (hp : p * p = p) (hA : Commute p A) :
    (A * p + (1 - p)) * (A * q + (1 - q)) = A := by
  obtain rfl : q = 1 - p := eq_sub_of_add_eq' hpq
  have e1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have e2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have e3 : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, e1, sub_zero]
  have hA' : (1 - p) * A = A * (1 - p) := ((Commute.one_left A).sub_left hA).eq
  calc (A * p + (1 - p)) * (A * (1 - p) + (1 - (1 - p)))
      = A * (p * A) * (1 - p) + A * (p * p) + ((1 - p) * A) * (1 - p) + (1 - p) * p := by noncomm_ring
    _ = A * A * (p * (1 - p)) + A * (p * p) + A * ((1 - p) * (1 - p)) + (1 - p) * p := by
        rw [hA.eq, hA']; noncomm_ring
    _ = A := by rw [hp, e1, e2, e3]; noncomm_ring
end

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def IsSpinorPairIsoSignOne (M : CompatibleMetric B) (k : ℕ) (L : 𝒜.LocalFamily (V →L[ℝ] V)) : Prop := B.spinorPair.IsIso B.spinorPair L L ∧ M.spinorSign k L = 1

theorem isSpinorPairIsoSignOne_congr {M : CompatibleMetric B} {k : ℕ} {L L₁ : 𝒜.LocalFamily (V →L[ℝ] V)} (h : IsSpinorPairIsoSignOne M k L)
    (e : ∀ a x, L a x = L₁ a x) : IsSpinorPairIsoSignOne M k L₁ := by
  have : L = L₁ := funext fun a => funext fun x => e a x
  subst this; exact h

theorem spinorPair_isAnticommutingSymbol [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : B.spinorPair.IsAnticommutingSymbol M.frameGeometry :=
  ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).1

theorem isSpinorPairIsoSignOne_mul [Fact OrientationSignHomomorphism] [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) {M : CompatibleMetric B} {k : ℕ}
    {L L₁ : 𝒜.LocalFamily (V →L[ℝ] V)} (h : IsSpinorPairIsoSignOne M k L) (h₁ : IsSpinorPairIsoSignOne M k L₁) :
    IsSpinorPairIsoSignOne M k (fun a x => L a x * L₁ a x) := by
  obtain ⟨-, -, H⟩ := (Fact.out : OrientationSignHomomorphism) X 𝒜 M.frameGeometry V V B.spinorPair (spinorPair_isAnticommutingSymbol hP M) k
  obtain ⟨-, -, H3⟩ := H L L h.1
  obtain ⟨hi, hs⟩ := H3 L₁ L₁ h₁.1
  refine ⟨hi, ?_⟩
  change B.spinorPair.orientationSignOfFamilies M.frameGeometry k _ _ = 1
  rw [hs]
  have e1 : B.spinorPair.orientationSignOfFamilies M.frameGeometry k L L = 1 := h.2
  have e2 : B.spinorPair.orientationSignOfFamilies M.frameGeometry k L₁ L₁ = 1 := h₁.2
  rw [e1, e2, mul_one]

theorem isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock [Fact ComplexBlockSignEqOne] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (k : ℕ) {b : Fin s} {π : V →L[ℝ] V}
    (hb : P.IsUnitChargeBlock b π) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (g a x) * π + (1 - π)) :=
  (Fact.out : ComplexBlockSignEqOne) X 𝒜 r s V P B M hP k b π g hb hg

theorem isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection [Fact DoubletBlockSignEqOne] [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (k : ℕ) {i j : Fin r}
    (hij : i ≠ j) {π : V →L[ℝ] V} (hd : P.IsDoubletProjection j π) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (GaugeAmbientAlgebra.mulSingle i ((g a x).1 i)) * π + (1 - π)) :=
  (Fact.out : DoubletBlockSignEqOne) X 𝒜 r s V P B M hP k i j π (fun a x => (g a x).1 i) hij hd
    ((((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).2.2.2.2.2.1 g hg).2.2.2 i)

theorem isSpinorPairIsoSignOne_groupAction_of_isUnitChargeBlock [Fact ComplexBlockSignEqOne] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (k : ℕ) {b : Fin s} {π : V →L[ℝ] V}
    (hb : P.IsUnitChargeBlock b π) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (h1 : π = 1) :
    IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (g a x)) := by
  subst h1
  exact isSpinorPairIsoSignOne_congr (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hP M k hb hg) fun a x => by simp

end MonopoleEquations.SpinorPairIsomorphism
