import MonopoleEquations.ExponentialDecay.AdjointCovariantDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace AdjointMatterCovariantDeriv
open PlanarFieldEquations

theorem imaginaryUnits_one_mul_zero : imaginaryUnits 1 * imaginaryUnits 0 = -imaginaryUnits 2 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_one_mul_two : imaginaryUnits 1 * imaginaryUnits 2 = imaginaryUnits 0 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_two_mul_zero : imaginaryUnits 2 * imaginaryUnits 0 = imaginaryUnits 1 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by ext <;> simp [imaginaryUnits]

section
variable (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (H : bifundamentalDoubletFirstRep.BracketIdentities)
include hV

theorem imaginaryUnitAction_imaginaryUnitAction (i j : Fin 3) (x : MatterSpace) : imaginaryUnitAction i (imaginaryUnitAction j x) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits i * imaginaryUnits j) x := by
  rw [hV.quaternionMul_mul]; rfl
theorem inner_imaginaryUnitAction_left (k : Fin 3) (x y : MatterSpace) : ⟪imaginaryUnitAction k x, y⟫ = -⟪x, imaginaryUnitAction k y⟫ := hV.inner_quaternionMul_imaginaryUnits_eq_neg k x y
theorem inner_imaginaryUnitAction_right (k : Fin 3) (x y : MatterSpace) : ⟪x, imaginaryUnitAction k y⟫ = -⟪imaginaryUnitAction k x, y⟫ := by
  rw [inner_imaginaryUnitAction_left hV]; ring
theorem inner_imaginaryUnitAction_imaginaryUnitAction (k : Fin 3) (x y : MatterSpace) : ⟪imaginaryUnitAction k x, imaginaryUnitAction k y⟫ = ⟪x, y⟫ := by
  rw [imaginaryUnitAction, hV.inner_quaternionMul_quaternionMul, norm_imaginaryUnits]; simp
theorem imaginaryUnitAction_one_zero_apply (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 0 x) = -imaginaryUnitAction 2 x := by rw [imaginaryUnitAction_imaginaryUnitAction hV, imaginaryUnits_one_mul_zero, map_neg]; rfl
theorem imaginaryUnitAction_two_zero_apply (x : MatterSpace) : imaginaryUnitAction 2 (imaginaryUnitAction 0 x) = imaginaryUnitAction 1 x := by rw [imaginaryUnitAction_imaginaryUnitAction hV, imaginaryUnits_two_mul_zero]; rfl
theorem imaginaryUnitAction_one_two_apply (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 2 x) = imaginaryUnitAction 0 x := by rw [imaginaryUnitAction_imaginaryUnitAction hV, imaginaryUnits_one_mul_two]; rfl
theorem imaginaryUnitAction_one_one_apply (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 x) = -x := by rw [imaginaryUnitAction_imaginaryUnitAction hV, imaginaryUnits_one_mul_self, map_neg, hV.quaternionMul_one]; rfl
theorem inner_imaginaryUnitAction_self_eq_zero (k : Fin 3) (x : MatterSpace) : ⟪x, imaginaryUnitAction k x⟫ = 0 := by
  have := inner_imaginaryUnitAction_left hV k x x
  rw [real_inner_comm] at this; linarith
theorem inner_imaginaryUnitAction_zero_two_self (x : MatterSpace) : ⟪imaginaryUnitAction 0 x, imaginaryUnitAction 2 x⟫ = 0 := by
  rw [inner_imaginaryUnitAction_right hV 2, imaginaryUnitAction_two_zero_apply hV, real_inner_comm, inner_imaginaryUnitAction_self_eq_zero hV]; ring

include H
theorem gaugeAction_imaginaryUnitAction_comm (ξ : GaugeAlgebra) (k : Fin 3) (x : MatterSpace) : infinitesimalRepresentation ξ (imaginaryUnitAction k x) = imaginaryUnitAction k (infinitesimalRepresentation ξ x) := by
  exact congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L x) (H.infinitesimalAction_commute_quaternionMul ξ (imaginaryUnits k))
theorem gaugeAction_bracket_apply (ξ η : GaugeAlgebra) (x : MatterSpace) : infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket ξ η) x = infinitesimalRepresentation ξ (infinitesimalRepresentation η x) - infinitesimalRepresentation η (infinitesimalRepresentation ξ x) := by
  rw [H.infinitesimalAction_bracket]; rfl
theorem inner_gaugeAction_left (ξ : GaugeAlgebra) (x y : MatterSpace) : ⟪infinitesimalRepresentation ξ x, y⟫ = -⟪x, infinitesimalRepresentation ξ y⟫ := H.inner_infinitesimalAction_eq_neg ξ x y
theorem inner_imaginaryUnitAction_gaugeAction_symm (k : Fin 3) (ξ : GaugeAlgebra) (v w : MatterSpace) : ⟪imaginaryUnitAction k (infinitesimalRepresentation ξ v), w⟫ = ⟪imaginaryUnitAction k (infinitesimalRepresentation ξ w), v⟫ := by
  rw [inner_imaginaryUnitAction_left hV, inner_gaugeAction_left hV H, gaugeAction_imaginaryUnitAction_comm hV H, real_inner_comm]; ring
end

def scaledMomentMapBilinear (t : GaugeFactor 2 2 → ℝ) (k : Fin 3) : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra :=
  (ContinuousLinearMap.compL ℝ MatterSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale t)).comp (bifundamentalDoubletFirstRep.polarizedMomentMap k)
theorem scaledPolarizedMomentMap_apply (t : GaugeFactor 2 2 → ℝ) (k : Fin 3) (v w : MatterSpace) : scaledMomentMapBilinear t k v w = scaledPolarizedMomentMap t v w k := rfl

theorem couplingWeightedInner_covariantDeriv_momentMap (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (H : bifundamentalDoubletFirstRep.BracketIdentities) {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, t f ≠ 0) {z : ℂ}
    (u : ℂ) (A : ℂ → GaugeAlgebra) {g : ℂ → ℝ} {Φ : ℂ → MatterSpace} (hg : DifferentiableAt ℝ g z)
    (hΦ : DifferentiableAt ℝ Φ z) (k : Fin 3) (ξ : GaugeAlgebra) :
    couplingWeightedInner t ξ (adjointCovariantDeriv u A (fun x => g x • scaledPolarizedMomentMap t (Φ x) (Φ x) k) z) =
      fderiv ℝ g z u * ⟪imaginaryUnitAction k (infinitesimalRepresentation ξ (Φ z)), Φ z⟫ + 2 * g z * ⟪imaginaryUnitAction k (infinitesimalRepresentation ξ (Φ z)), matterCovariantDeriv u A Φ z⟫ := by
  have hT : DifferentiableAt ℝ (fun x => scaledPolarizedMomentMap t (Φ x) (Φ x) k) z :=
    ((scaledMomentMapBilinear t k).differentiableAt.comp z hΦ).clm_apply hΦ
  have hd : fderiv ℝ (fun x => scaledPolarizedMomentMap t (Φ x) (Φ x) k) z u =
      scaledPolarizedMomentMap t (fderiv ℝ Φ z u) (Φ z) k + scaledPolarizedMomentMap t (Φ z) (fderiv ℝ Φ z u) k :=
    fderiv_bilinear_apply (scaledMomentMapBilinear t k) hΦ hΦ u
  have hb : couplingWeightedInner t ξ (InfinitesimalGaugeAlgebra.bracket (A z) (scaledPolarizedMomentMap t (Φ z) (Φ z) k)) = 2 * ⟪imaginaryUnitAction k (infinitesimalRepresentation ξ (Φ z)), infinitesimalRepresentation (A z) (Φ z)⟫ := by
    rw [couplingWeightedInner_comm, couplingWeightedInner_bracket_left, couplingWeightedInner_comm, couplingWeightedInner_scaledPolarizedMomentMap ht, gaugeAction_bracket_apply hV H, map_sub, inner_sub_left,
      ← gaugeAction_imaginaryUnitAction_comm hV H, inner_gaugeAction_left hV H, inner_imaginaryUnitAction_gaugeAction_symm hV H k ξ (infinitesimalRepresentation (A z) (Φ z))]
    ring
  simp only [adjointCovariantDeriv, matterCovariantDeriv]
  rw [fderiv_smul_apply hg hT, hd, map_smul, couplingWeightedInner_add_right, couplingWeightedInner_add_right, couplingWeightedInner_smul_right, couplingWeightedInner_smul_right,
    couplingWeightedInner_smul_right, couplingWeightedInner_add_right, hb, couplingWeightedInner_scaledPolarizedMomentMap ht, couplingWeightedInner_scaledPolarizedMomentMap ht, couplingWeightedInner_scaledPolarizedMomentMap ht,
    inner_imaginaryUnitAction_gaugeAction_symm hV H k ξ (fderiv ℝ Φ z u), inner_add_right]
  ring
