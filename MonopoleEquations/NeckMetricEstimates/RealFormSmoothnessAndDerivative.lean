import MonopoleEquations.NeckMetricEstimates.HolomorphicMapRealForm
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace HolomorphicMapRealForm
open ComplexStructureNormalizer

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem isSmoothNear_of_eventuallyEq {f g : A → B} {x : A} (h : f =ᶠ[𝓝 x] g) (hg : IsSmoothNear g x) : IsSmoothNear f x := by
  filter_upwards [h.eventuallyEq_nhds, hg] with y hy hgy
  exact hgy.congr_of_eventuallyEq hy

theorem isSmoothNear_clm_comp {f : A → B} {x : A} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : B →L[ℝ] D) (h : IsSmoothNear f x) : IsSmoothNear (fun y => L (f y)) x := by
  filter_upwards [h] with y hy
  exact L.contDiff.contDiffAt.comp y hy

theorem isSmoothNear_const (c : B) (x : A) : IsSmoothNear (fun _ : A => c) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

theorem isSmoothNear_add {f g : A → ℝ} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2
  exact h1.add h2

theorem isSmoothNear_mul {f g : A → ℝ} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y h1 h2
  exact h1.mul h2
end

theorem fderiv_realMapOfComplexPairMap {Φ : ℂ × ℂ → ℂ × ℂ} {y : RealFourSpace} (h : DifferentiableAt ℂ Φ (realFourSpaceToComplexPair y)) :
    fderiv ℝ (realMapOfComplexPairMap Φ) y = realForm (fderiv ℂ Φ (realFourSpaceToComplexPair y)) := (hasFDerivAt_realMapOfComplexPairMap h).fderiv

theorem realMapOfComplexPairMap_spec_of_analyticAt {Φ : ℂ × ℂ → ℂ × ℂ} {x : RealFourSpace} (h : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) :
    IsSmoothNear (realMapOfComplexPairMap Φ) x ∧ (∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) y (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y v)) ∧
    (∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) x v = complexPairToRealFourSpace (fderiv ℂ Φ (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v))) ∧
    (fderiv ℝ (realMapOfComplexPairMap Φ) x).det = ‖complexDerivDet Φ (realFourSpaceToComplexPair x)‖ ^ 2 ∧
    AnalyticAt ℂ (complexDerivDet Φ) (realFourSpaceToComplexPair x) := by
  refine ⟨isSmoothNear_realMapOfComplexPairMap h, ?_, fun v => by rw [fderiv_realMapOfComplexPairMap h.differentiableAt]; rfl, ?_,
    analyticAt_complexDerivDet h⟩
  · filter_upwards [eventually_analyticAt_realFourSpaceToComplexPair h] with y hy v
    rw [fderiv_realMapOfComplexPairMap hy.differentiableAt]; exact realForm_complexStructure _ v
  · rw [fderiv_realMapOfComplexPairMap h.differentiableAt, det_realForm]; rfl

theorem exists_clm_eq_realMap_conjComplexPair : ∃ L : RealFourSpace →L[ℝ] RealFourSpace, (L : RealFourSpace → RealFourSpace) = realMapOfComplexPairMap conjComplexPair ∧ IsOrientedOrthogonalNormalizingIf L True ∧
    ∀ v, L (complexStructure v) = -complexStructure (L v) :=
  ⟨conjCLM, coe_conjCLM, ⟨norm_conjCLM, by rw [det_conjCLM]; norm_num, fun _ => Or.inr conjCLM_complexStructure⟩, conjCLM_complexStructure⟩

theorem realMapOfComplexPairMap_conj_comp (Φ : ℂ × ℂ → ℂ × ℂ) : realMapOfComplexPairMap (conjComplexPair ∘ Φ) = conjCLM ∘ realMapOfComplexPairMap Φ := by
  funext y; simp only [Function.comp_apply, realMapOfComplexPairMap, conjCLM_complexPairToRealFourSpace]

theorem realMap_conj_comp_spec_of_analyticAt {Φ : ℂ × ℂ → ℂ × ℂ} {x : RealFourSpace} (h : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) :
    IsSmoothNear (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) x ∧
    (∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) y (complexStructure v) = -complexStructure (fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) y v)) ∧
    (fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) x).det = ‖complexDerivDet Φ (realFourSpaceToComplexPair x)‖ ^ 2 := by
  have hfd : ∀ y, AnalyticAt ℂ Φ (realFourSpaceToComplexPair y) →
      fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) y = conjCLM ∘L realForm (fderiv ℂ Φ (realFourSpaceToComplexPair y)) := by
    intro y hy; rw [realMapOfComplexPairMap_conj_comp]
    exact (conjCLM.hasFDerivAt.comp y (hasFDerivAt_realMapOfComplexPairMap hy.differentiableAt)).fderiv
  refine ⟨?_, ?_, ?_⟩
  · rw [realMapOfComplexPairMap_conj_comp]
    filter_upwards [isSmoothNear_realMapOfComplexPairMap h] with y hy
    exact conjCLM.contDiff.contDiffAt.comp y hy
  · filter_upwards [eventually_analyticAt_realFourSpaceToComplexPair h] with y hy v
    rw [hfd y hy, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, realForm_complexStructure, conjCLM_complexStructure]
  · rw [hfd x h, det_comp, det_conjCLM, one_mul, det_realForm]; rfl

end HolomorphicMapRealForm
end MonopoleEquations
