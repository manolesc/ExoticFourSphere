import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem doubletCouplings_ne_zero {t₀ t' : ℝ} (h₀ : 0 < t₀) (h' : 0 < t') (f : GaugeFactor 2 2) : doubletCouplings t₀ t' f ≠ 0 := by
  rcases f with f | f <;> fin_cases f <;> simp [doubletCouplings] <;> linarith

theorem couplingWeightedInner_couplingScale (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, t f ≠ 0) (ξ η : GaugeAlgebra) :
    couplingWeightedInner t ξ (InfinitesimalGaugeAlgebra.couplingScale t η) = ⟪ξ, η⟫ := by
  simp only [couplingWeightedInner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have := ht α.factor
  simp [InfinitesimalGaugeAlgebra.couplingScale]
  field_simp

theorem quaternionMul_eq_re_smul_add_sum_imCoords (p : ℍ) : bifundamentalDoubletFirstRep.quaternionMul p = p.re • (1 : MatterSpace →L[ℝ] MatterSpace) + ∑ a, imCoords p a • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) := by
  have hp : p = p.re • (1 : ℍ) + ∑ a, imCoords p a • imaginaryUnits a := by
    ext <;> simp only [Fin.sum_univ_three, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
      simp [imCoords, imaginaryUnits, quaternionMk]
  conv_lhs => rw [hp]
  simp [map_sum, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem re_quaternionBasis_mul_star (j i : Fin 4) : (quaternionBasis j * star (quaternionBasis i)).re = if j = i then 1 else 0 := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  fin_cases j <;> fin_cases i <;> simp [quaternionBasis, quaternionMk]

theorem adjointSymbol_symbol_apply (j i : Fin 4) (w : MatterSpace) :
    bifundamentalDoubletFirstRep.adjointSymbol j (bifundamentalDoubletFirstRep.symbol i w) = (quaternionBasis j * star (quaternionBasis i)).re • w + ∑ a, imCoords (quaternionBasis j * star (quaternionBasis i)) a • imaginaryUnitAction a w := by
  have : bifundamentalDoubletFirstRep.adjointSymbol j (bifundamentalDoubletFirstRep.symbol i w) = bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis j * star (quaternionBasis i)) w := by
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl
  rw [this, quaternionMul_eq_re_smul_add_sum_imCoords]
  simp [imaginaryUnitAction]

theorem sum_codiffSelfDualSymbol_fst (B : CotangentTensor (CotangentTensor GaugeAlgebra)) : (∑ j, codiffSelfDualSymbol GaugeAlgebra j (B j)).fst = -∑ j, B j j := by
  have h : ∀ x : OrthogonalSum GaugeAlgebra (SelfDualTensor GaugeAlgebra), x.fst = orthogonalSumFst GaugeAlgebra (SelfDualTensor GaugeAlgebra) x := fun _ => rfl
  rw [h, map_sum, ← Finset.sum_neg_distrib]
  rfl

theorem sum_codiffSelfDualSymbol_snd (B : CotangentTensor (CotangentTensor GaugeAlgebra)) (a : Fin 3) :
    (∑ j, codiffSelfDualSymbol GaugeAlgebra j (B j)).snd a = -∑ j, ∑ i, imCoords (quaternionBasis j * star (quaternionBasis i)) a • B j i := by
  have h : ∀ x : OrthogonalSum GaugeAlgebra (SelfDualTensor GaugeAlgebra), x.snd a = piLpProj GaugeAlgebra a (orthogonalSumSnd GaugeAlgebra (SelfDualTensor GaugeAlgebra) x) := fun _ => rfl
  rw [h, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [codiffSelfDualSymbol, orthogonalSumProd, orthogonalSumSnd]

theorem inner_gaugeAction (ξ : GaugeAlgebra) (Φ φ : MatterSpace) : ⟪φ, infinitesimalRepresentation ξ Φ⟫ = ⟪ξ, bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ⟫ := by
  rw [DeformationComplexExpansion.inner_infinitesimalActionDual, real_inner_comm]

theorem inner_imaginaryUnitAction_gaugeAction (a : Fin 3) (ξ : GaugeAlgebra) (Φ φ : MatterSpace) : ⟪φ, imaginaryUnitAction a (infinitesimalRepresentation ξ Φ)⟫ = ⟪ξ, bifundamentalDoubletFirstRep.polarizedMomentMap a Φ φ⟫ := by
  rw [show ⟪ξ, bifundamentalDoubletFirstRep.polarizedMomentMap a Φ φ⟫ = ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a Φ φ, ξ⟫ from real_inner_comm _ _, QuaternionicRepresentation.inner_polarizedMomentMap,
    real_inner_comm]; rfl

theorem inner_sum_adjointSymbol_symbol_gaugeAction (B : CotangentTensor (CotangentTensor GaugeAlgebra)) (Φ φ : MatterSpace) :
    ⟪φ, ∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (B j i) Φ))⟫ =
      -(⟪(∑ j, codiffSelfDualSymbol GaugeAlgebra j (B j)).fst, bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ⟫ +
        ∑ a, ⟪(∑ j, codiffSelfDualSymbol GaugeAlgebra j (B j)).snd a, bifundamentalDoubletFirstRep.polarizedMomentMap a Φ φ⟫) := by
  rw [sum_codiffSelfDualSymbol_fst]
  simp only [sum_codiffSelfDualSymbol_snd, map_sum, adjointSymbol_symbol_apply, re_quaternionBasis_mul_star, inner_sum, inner_add_right, inner_smul_right, inner_gaugeAction,
    inner_imaginaryUnitAction_gaugeAction, inner_neg_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_add_distrib, neg_neg, neg_add_rev]
  simp only [Finset.sum_neg_distrib, neg_neg]
  rw [add_comm]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem deformationWeightedInner_deformationMassPart (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, t f ≠ 0) (w : DeformationTarget) (Φ : MatterSpace) (v : FieldSpace) :
    2 * deformationWeightedInner t w (deformationMassPart t Φ v) = -4 * (⟪w.fst.fst, bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd⟫ +
      ∑ a, ⟪w.fst.snd a, bifundamentalDoubletFirstRep.polarizedMomentMap a Φ v.snd⟫) + 4 * ⟪w.snd, ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) Φ)⟫ := by
  have h1 : (deformationMassPart t Φ v).fst.fst = InfinitesimalGaugeAlgebra.couplingScale t ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd) := by
    rw [map_smul]; rfl
  have h2 : ∀ a, (deformationMassPart t Φ v).fst.snd a = InfinitesimalGaugeAlgebra.couplingScale t ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.polarizedMomentMap a Φ v.snd) := by
    intro a; rw [map_smul]; rfl
  have h3 : (deformationMassPart t Φ v).snd = ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) Φ) := rfl
  simp only [deformationWeightedInner, h1, h2, h3, couplingWeightedInner_couplingScale t ht, inner_smul_right, ← Finset.mul_sum]
  ring

def symbolNormErrorConst : ℝ := ∑ j : Fin 4, ∑ i : Fin 4, ‖bifundamentalDoubletFirstRep.adjointSymbol j‖ * ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖infinitesimalRepresentation‖

theorem symbolNormError_le (v : FieldSpace) (n : CotangentTensor MatterSpace) :
    |⟪v.snd, ∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) (n j)))⟫| ≤ symbolNormErrorConst * ‖n‖ * ‖v‖ ^ 2 := by
  have hs : ‖v.snd‖ ≤ ‖v‖ := WithLp.norm_snd_le (x := v)
  have hf : ∀ i, ‖v.fst i‖ ≤ ‖v‖ := fun i => (PiLp.norm_apply_le _ i).trans (WithLp.norm_fst_le (x := v))
  have hn : ∀ j, ‖n j‖ ≤ ‖n‖ := fun j => PiLp.norm_apply_le _ j
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hb : ‖∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) (n j)))‖ ≤ symbolNormErrorConst * ‖n‖ * ‖v‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [symbolNormErrorConst, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    refine ((bifundamentalDoubletFirstRep.adjointSymbol j).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 := (bifundamentalDoubletFirstRep.symbol i).le_opNorm (infinitesimalRepresentation (v.fst i) (n j))
    have e2 : ‖infinitesimalRepresentation (v.fst i) (n j)‖ ≤ ‖infinitesimalRepresentation‖ * ‖v.fst i‖ * ‖n j‖ := infinitesimalRepresentation.le_opNorm₂ _ _
    have g1 := norm_nonneg (bifundamentalDoubletFirstRep.adjointSymbol j)
    have g2 := norm_nonneg (bifundamentalDoubletFirstRep.symbol i)
    have g3 := norm_nonneg infinitesimalRepresentation
    have hnorm := norm_nonneg (v.fst i)
    have g5 := norm_nonneg (n j)
    calc ‖bifundamentalDoubletFirstRep.adjointSymbol j‖ * ‖bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) (n j))‖
        ≤ ‖bifundamentalDoubletFirstRep.adjointSymbol j‖ * (‖bifundamentalDoubletFirstRep.symbol i‖ * (‖infinitesimalRepresentation‖ * ‖v.fst i‖ * ‖n j‖)) := by gcongr; exact e1.trans (by gcongr)
      _ ≤ ‖bifundamentalDoubletFirstRep.adjointSymbol j‖ * ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖infinitesimalRepresentation‖ * ‖n‖ * ‖v‖ := by
        have := hf i; have := hn j
        calc _ = ‖bifundamentalDoubletFirstRep.adjointSymbol j‖ * ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖infinitesimalRepresentation‖ * (‖v.fst i‖ * ‖n j‖) := by ring
          _ ≤ ‖bifundamentalDoubletFirstRep.adjointSymbol j‖ * ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖infinitesimalRepresentation‖ * (‖v‖ * ‖n‖) := by gcongr
          _ = _ := by ring
  calc ‖v.snd‖ * ‖∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) (n j)))‖ ≤ ‖v‖ * (symbolNormErrorConst * ‖n‖ * ‖v‖) := by
        gcongr
    _ = symbolNormErrorConst * ‖n‖ * ‖v‖ ^ 2 := by ring

end LinearizedOperatorCoercivity
end MonopoleEquations
