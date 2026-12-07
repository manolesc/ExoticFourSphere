import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.FibreAlgebraMul
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem rapidEquivariantSubmodule_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W}
    (u v : rapidEquivariantSubmodule σ) (h : ∀ z ∈ originComplement, u.1 z = v.1 z) : u = v := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst hz; rw [u.2.2.1, v.2.2.1]
  · exact h z hz

theorem ofGaugeAlgebra_one : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (1 : GaugeAmbientAlgebra 2 2) = 0 :=
  InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective (by rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, star_one, sub_self, smul_zero, map_zero])

theorem equationSpace_ext {y y' : EquationSpace} (h1 : ∀ k, y.fst k = y'.fst k) (h2 : y.snd = y'.snd) : y = y' :=
  WithLp.ofLp_injective _ (Prod.ext (PiLp.ext h1) h2)

structure MkProjectionLaws : Prop where
  proj_mk : ∀ g a p m, (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : ModelFibreAlgebra).positivePart = p ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m
  mk_eta : ∀ w : ModelFibreAlgebra, FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w

section
variable (H : MkProjectionLaws)
include H

theorem gaugePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := (H.proj_mk _ _ _ _).1
theorem adjointPart_mul (w w' : ModelFibreAlgebra) : (w.mul w').adjointPart = w.adjointPart * w'.adjointPart := (H.proj_mk _ _ _ _).2.1
theorem positivePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').positivePart = w.positivePart * w'.positivePart := (H.proj_mk _ _ _ _).2.2.1
theorem negativePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').negativePart = w.negativePart * w'.negativePart := (H.proj_mk _ _ _ _).2.2.2
theorem gaugePart_fibreOne : (fibreOne : ModelFibreAlgebra).gaugePart = 1 := (H.proj_mk 1 1 1 1).1
theorem adjointPart_fibreOne : (fibreOne : ModelFibreAlgebra).adjointPart = 1 := (H.proj_mk 1 1 1 1).2.1
theorem positivePart_fibreOne : (fibreOne : ModelFibreAlgebra).positivePart = 1 := (H.proj_mk 1 1 1 1).2.2.1
theorem negativePart_fibreOne : (fibreOne : ModelFibreAlgebra).negativePart = 1 := (H.proj_mk 1 1 1 1).2.2.2

theorem fibreAlgebra_mul_assoc (w w' w'' : ModelFibreAlgebra) : (w.mul w').mul w'' = w.mul (w'.mul w'') := by
  show FibreAlgebra.mk _ _ _ _ = FibreAlgebra.mk _ _ _ _
  rw [gaugePart_mul H, gaugePart_mul H, adjointPart_mul H, adjointPart_mul H, positivePart_mul H, positivePart_mul H, negativePart_mul H, negativePart_mul H,
    mul_assoc, mul_assoc, mul_assoc, mul_assoc]

theorem fibreOne_mul (w : ModelFibreAlgebra) : (fibreOne : ModelFibreAlgebra).mul w = w := by
  show FibreAlgebra.mk _ _ _ _ = _
  rw [gaugePart_fibreOne H, adjointPart_fibreOne H, positivePart_fibreOne H, negativePart_fibreOne H, one_mul, one_mul, one_mul, one_mul, H.mk_eta]

theorem mul_fibreOne (w : ModelFibreAlgebra) : w.mul (fibreOne : ModelFibreAlgebra) = w := by
  show FibreAlgebra.mk _ _ _ _ = _
  rw [gaugePart_fibreOne H, adjointPart_fibreOne H, positivePart_fibreOne H, negativePart_fibreOne H, mul_one, mul_one, mul_one, mul_one, H.mk_eta]

variable (hρ : ∀ (w : ModelFibreAlgebra) (u : FieldSpace), w.actOnConfig u = mkField (fun i => w.adjointPart (u.fst i)) (w.positivePart u.snd))
  (hmk : ∀ a φ i, (mkField a φ).fst i = a i ∧ (mkField a φ).snd = φ)
  (hmk2 : ∀ u : FieldSpace, mkField (fun i => u.fst i) u.snd = u)
  (hρY : ∀ (w : ModelFibreAlgebra) (y : EquationSpace), (∀ k, (w.actOnEquation y).fst k = w.adjointPart (y.fst k)) ∧ (w.actOnEquation y).snd = w.negativePart y.snd)

include hρ hmk2 in
theorem actOnConfig_fibreOne (u : FieldSpace) : (fibreOne : ModelFibreAlgebra).actOnConfig u = u := by
  rw [hρ, adjointPart_fibreOne H, positivePart_fibreOne H]
  simp only [ContinuousLinearMap.one_apply]
  exact hmk2 u

include hρ hmk in
theorem actOnConfig_mul (w w' : ModelFibreAlgebra) (u : FieldSpace) : (w.mul w').actOnConfig u = w.actOnConfig (w'.actOnConfig u) := by
  rw [hρ, hρ, hρ w', adjointPart_mul H, positivePart_mul H]
  have h1 : ∀ a φ i, (mkField a φ).fst i = a i := fun a φ i => (hmk a φ i).1
  have h2 : ∀ a φ, (mkField a φ).snd = φ := fun a φ => (hmk a φ 0).2
  simp only [h1, h2, ContinuousLinearMap.mul_apply]

include hρY in
theorem actOnEquation_one (y : EquationSpace) : (fibreOne : ModelFibreAlgebra).actOnEquation y = y :=
  equationSpace_ext (fun k => by rw [(hρY _ _).1, adjointPart_fibreOne H]; rfl) (by rw [(hρY _ _).2, negativePart_fibreOne H]; rfl)

include hρY in
theorem actOnEquation_mul (w w' : ModelFibreAlgebra) (y : EquationSpace) : (w.mul w').actOnEquation y = w.actOnEquation (w'.actOnEquation y) :=
  equationSpace_ext (fun k => by rw [(hρY _ _).1, (hρY _ _).1, (hρY _ _).1, adjointPart_mul H]; rfl)
    (by rw [(hρY _ _).2, (hρY _ _).2, (hρY _ _).2, negativePart_mul H]; rfl)

end
end MonopoleEquations.FibreAlgebraMul
