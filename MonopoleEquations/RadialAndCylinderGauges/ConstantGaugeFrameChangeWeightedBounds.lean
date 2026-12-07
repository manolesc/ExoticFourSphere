import MonopoleEquations.RadialAndCylinderGauges.ConstantGaugeFrameChange
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

theorem derivAlongReal_sub_const {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℂ → X) (l : X) :
    derivAlongReal (fun z => f z - l) = derivAlongReal f := funext fun z => by simp [derivAlongReal, fderiv_sub_const]
theorem derivAlongImag_sub_const {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℂ → X) (l : X) :
    derivAlongImag (fun z => f z - l) = derivAlongImag f := funext fun z => by simp [derivAlongImag, fderiv_sub_const]

theorem contDiffOn_star_comp {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g puncturedPlane) : ContDiffOn ℝ ∞ (fun z => star (g z)) puncturedPlane :=
  (GaugeAlgebraBracketFormulas.starCLM (r := 2) (s := 2)).contDiff.comp_contDiffOn hg

variable [Fact FrameChangeActionProperties] [Fact WeightedAlgebraMapProperties] [Fact AwayFromOriginCalculus]

theorem allDerivsBoundedAwayFromOrigin_of_weightedAlgebraMap {y : Fin 4 → ℝ} {l : GaugeAmbientAlgebra 2 2} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : WeightedAlgebraMap y l g) : AllDerivsBoundedAwayFromOrigin g :=
  (((Fact.out : WeightedAlgebraMapProperties) y).2.1 l g h).1

theorem allDerivsBoundedAwayFromOrigin_star {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g puncturedPlane) (hB : AllDerivsBoundedAwayFromOrigin g) : AllDerivsBoundedAwayFromOrigin fun z => star (g z) :=
  allDerivsBoundedAwayFromOrigin_comp_contDiff hg hB (GaugeAlgebraBracketFormulas.starCLM (r := 2) (s := 2)).contDiff

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem allDerivsWeightedL2AwayFromOrigin_comp_sub_of_deriv_eq {Γ : GaugeAmbientAlgebra 2 2 → X} (hΓ : ContDiff ℝ ∞ Γ) (M : GaugeAmbientAlgebra 2 2 →L[ℝ] X →L[ℝ] X) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hsm : ContDiffOn ℝ ∞ g puncturedPlane) (hB : AllDerivsBoundedAwayFromOrigin g) (hfar : AllDerivsWeightedL2AwayFromOrigin fun z => g z - 1)
    (hbd : ∃ C, ∀ z ∈ puncturedPlane, ‖Γ (g z)‖ ≤ C)
    (hd : ∀ z ∈ puncturedPlane, derivAlongReal (fun x => Γ (g x)) z = M (derivAlongReal g z * star (g z)) (Γ (g z)) ∧
      derivAlongImag (fun x => Γ (g x)) z = M (derivAlongImag g z * star (g z)) (Γ (g z))) :
    AllDerivsWeightedL2AwayFromOrigin fun z => Γ (g z) - Γ 1 := by
  have hsm' : ContDiffOn ℝ ∞ (fun z => Γ (g z)) puncturedPlane := hΓ.comp_contDiffOn hsm
  have hdt : AllDerivsWeightedL2AwayFromOrigin (derivAlongReal g) := by
    simpa [derivAlongReal_sub_const] using allDerivsWeightedL2AwayFromOrigin_derivAlongReal (hsm.sub contDiffOn_const) hfar
  have hdh : AllDerivsWeightedL2AwayFromOrigin (derivAlongImag g) := by
    simpa [derivAlongImag_sub_const] using allDerivsWeightedL2AwayFromOrigin_derivAlongImag (hsm.sub contDiffOn_const) hfar
  have hst := allDerivsBoundedAwayFromOrigin_star hsm hB
  have hsts := contDiffOn_star_comp hsm
  have hAt : AllDerivsWeightedL2AwayFromOrigin fun z => derivAlongReal g z * star (g z) :=
    allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded (contDiffOn_derivAlongReal hsm) hdt hsts hst (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))
  have hAh : AllDerivsWeightedL2AwayFromOrigin fun z => derivAlongImag g z * star (g z) :=
    allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded (contDiffOn_derivAlongImag hsm) hdh hsts hst (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))
  have hAts : ContDiffOn ℝ ∞ (fun z => derivAlongReal g z * star (g z)) puncturedPlane := (contDiffOn_derivAlongReal hsm).mul hsts
  have hAhs : ContDiffOn ℝ ∞ (fun z => derivAlongImag g z * star (g z)) puncturedPlane := (contDiffOn_derivAlongImag hsm).mul hsts
  obtain ⟨Cb, hCb⟩ := hB 0
  obtain ⟨K, hK⟩ := exists_norm_sub_le_of_contDiff_one (hΓ.of_le (by simp)) (max Cb ‖(1 : GaugeAmbientAlgebra 2 2)‖)
  refine allDerivsWeightedL2AwayFromOrigin_sub_of_linear_system (Γ 1) hsm' (M.contDiff.comp_contDiffOn hAts) (M.contDiff.comp_contDiffOn hAhs)
    hbd ?_ (allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hAts hAt M) (allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hAhs hAh M) hd
  refine exists_weightedL2BoundAwayFromOrigin_of_norm_le (hsm'.continuousOn.sub continuousOn_const) (hsm.continuousOn.sub continuousOn_const)
    (hfar 0) (K := K) (R := 1) fun z hz => ?_
  have hgz : ‖g z‖ ≤ Cb := by
    have := hCb z (by linarith); simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this
  exact hK (g z) 1 (hgz.trans (le_max_left _ _)) (le_max_right _ _)
end

def infinitesimalFrameChangeComp : GaugeAmbientAlgebra 2 2 →L[ℝ] (FieldSpace →L[ℝ] FieldSpace) →L[ℝ] (FieldSpace →L[ℝ] FieldSpace) :=
  (ContinuousLinearMap.compL ℝ FieldSpace FieldSpace FieldSpace).comp (fderiv ℝ constGaugeFrameChange 1)

theorem constGaugeFrameChange_sub_one_weightedL2_and_bounded {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hW : WeightedGauge y g) :
    AllDerivsWeightedL2AwayFromOrigin (fun z => constGaugeFrameChange (g z) - 1) ∧ AllDerivsBoundedAwayFromOrigin (fun z => constGaugeFrameChange (g z)) := by
  obtain ⟨hwalg, hU⟩ := hW
  have hIsG : IsSmoothUnitaryGauge puncturedPlane g := ⟨hwalg.contDiffOn, hU⟩
  have hB : AllDerivsBoundedAwayFromOrigin g := allDerivsBoundedAwayFromOrigin_of_weightedAlgebraMap hwalg
  refine ⟨?_, allDerivsBoundedAwayFromOrigin_comp_contDiff hwalg.contDiffOn hB contDiff_constGaugeFrameChange⟩
  have := allDerivsWeightedL2AwayFromOrigin_comp_sub_of_deriv_eq contDiff_constGaugeFrameChange infinitesimalFrameChangeComp hwalg.contDiffOn hB hwalg.exists_bound_away_from_origin ⟨1, fun z hz => opNorm_constGaugeFrameChange_le_one (hU z hz)⟩
    fun z hz => ⟨fderiv_constGaugeFrameChange_comp hIsG hz 1, fderiv_constGaugeFrameChange_comp hIsG hz Complex.I⟩
  rwa [constGaugeFrameChange_one] at this

end FieldGaugeAction
end MonopoleEquations
