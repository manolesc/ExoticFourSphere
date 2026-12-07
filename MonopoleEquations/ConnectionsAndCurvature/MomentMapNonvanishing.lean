import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace FactorNormVanishing
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem factorInner_self_nonneg (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f ξ ξ := by
  unfold factorInner
  refine Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w :=
  Finset.sum_nonneg fun a _ => factorInner_self_nonneg f (w a)

theorem factorNormSq_eq_zero_of_forall {f : GaugeFactor r s} {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)}
    (h : ∀ (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), α.factor = f → w a α = 0) : factorNormSq f w = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun α _ => ?_
  split_ifs with hα
  · rw [h a α hα, mul_zero]
  · rfl

theorem selfDualFieldStrength_apply_of_curvatureResidual_eq_zero (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} {x : RealFourSpace}
    (h : P.curvatureResidual t e A Φ x = 0) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) :
    selfDualFieldStrength e A x a α = t α.factor * P.momentMap (Φ x) a α := by
  have h1 : selfDualFieldStrength e A x = P.scaledMomentMap t (Φ x) (Φ x) := sub_eq_zero.1 h
  rw [h1]
  show InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap a (Φ x) (Φ x)) α = _
  rw [InfinitesimalGaugeAlgebra.couplingScale_apply]
  rfl

end FactorNormVanishing
open FactorNormVanishing

theorem momentMapNonzeroOfPosCharge_of_integratedEnergyIdentities [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] : MomentMapNonzeroOfPosCharge := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M t c hP hc f hlev
  by_contra hno
  push Not at hno
  have fMe : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have fE : IntegratedEnergyIdentities := @Fact.out IntegratedEnergyIdentities _
  have hMe : M.frameGeometry.IntegralProperties := fMe M.frameGeometry
  have hL := (fE M t hP).2.1 c.potential hc.isSmoothConfiguration.isConnection f
  have izero : M.frameGeometry.integral (fun _ _ => (0 : ℝ)) = 0 := by simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
  have hP0 : M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x)) = 0 := by
    rw [hMe.integral_congr (g := fun _ _ => (0 : ℝ)) (fun a x hx => by
      show factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x) = 0
      refine factorNormSq_eq_zero_of_forall fun b α hα => ?_
      rw [selfDualFieldStrength_apply_of_curvatureResidual_eq_zero P ((hc.isSolutionOn a).curvatureResidual_eq x hx) b α, hno a x hx b α hα, mul_zero]), izero]
  have hMn : 0 ≤ M.frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) :=
    hMe.integral_nonneg fun a x _ => factorNormSq_nonneg f _
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  have := mul_pos hpi hlev
  linarith

instance instFactMomentMapNonzeroOfPosCharge [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] : Fact MomentMapNonzeroOfPosCharge :=
  ⟨momentMapNonzeroOfPosCharge_of_integratedEnergyIdentities⟩

end MonopoleEquations
