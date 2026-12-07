import MonopoleEquations.NeckMetricEstimates.BoundedCoframe
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

variable {A CB : ℝ}

theorem coframeComplexSecondDeriv_congr_fderiv {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u u' : RealFourSpace → ℝ} {x : RealFourSpace}
    (h : ∀ᶠ y in 𝓝 x, fderiv ℝ u y = fderiv ℝ u' y) : coframeComplexSecondDeriv θ u x = coframeComplexSecondDeriv θ u' x := by
  have hg : coframeGradient θ u =ᶠ[𝓝 x] coframeGradient θ u' := by
    filter_upwards [h] with y hy; simp only [coframeGradient, coframeDeriv, hy]
  have hh : coframeSecondDeriv θ u x = coframeSecondDeriv θ u' x := by
    rw [coframeSecondDeriv_eq, coframeSecondDeriv_eq, hg.fderiv_eq]
  simp only [coframeComplexSecondDeriv, hh]

theorem eventually_fderiv_comp_snd_eq_of_eventually {g g' : ℂ → ℝ} {z : ℂ}
    (hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g w ∧ DifferentiableAt ℝ g' w ∧ fderiv ℝ g w = fderiv ℝ g' w)
    (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = z) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ (fun y => g (realFourSpaceToComplexPair y).2) y = fderiv ℝ (fun y => g' (realFourSpaceToComplexPair y).2) y := by
  have e : ∀ g : ℂ → ℝ, (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) = g ∘ secondComplexCoord := fun g => funext fun y => by
    simp [realFourSpaceToComplexPair_snd_eq]
  rw [realFourSpaceToComplexPair_snd_eq] at hx
  have hc := secondComplexCoord.continuous.continuousAt (x := x)
  have hev' : ∀ᶠ w in 𝓝 (secondComplexCoord x), DifferentiableAt ℝ g w ∧ DifferentiableAt ℝ g' w ∧
      fderiv ℝ g w = fderiv ℝ g' w := by rw [hx]; exact hev
  filter_upwards [hc.eventually hev'] with y ⟨h1, h2, h3⟩
  rw [e, e, fderiv_comp y h1 secondComplexCoord.differentiableAt, fderiv_comp y h2 secondComplexCoord.differentiableAt, h3]

theorem eventually_differentiableAt_of_isSmoothNear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {z : ℂ}
    (h : IsSmoothNear f z) : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w := by
  filter_upwards [h] with w hw
  exact hw.differentiableAt (by simp)

theorem eventually_fderiv_re_eq_re_localMap (d : ChartPointData A CB) (ph0 : ℂ → ℂ) (hph0 : IsSmoothNear ph0 d.point)
    (hα : ∀ᶠ y in 𝓝 d.point, (chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter).phaseDifferential y = fderiv ℝ ph0 y) :
    ∀ᶠ w in 𝓝 d.point, DifferentiableAt ℝ (fun w => (ph0 w).re) w ∧
      DifferentiableAt ℝ (fun w => (d.localMap (d.parameter, w)).re) w ∧
      fderiv ℝ (fun w => (ph0 w).re) w = fderiv ℝ (fun w => (d.localMap (d.parameter, w)).re) w := by
  have hP : IsSmoothNear (fun w => d.localMap (d.parameter, w) + ((d.kappaProfile w : ℝ) : ℂ) * Complex.I) d.point :=
    IsSmoothNearCalculus.isSmoothNear_add (isSmoothNear_slice (d.adaptedChart.jetBound.2.1 (d.parameter, d.point) ⟨d.parameter_mem, d.point_mem_ball⟩).1) (d.isSmoothNear_kappaProfile_mul_I d.point d.point_mem_ball)
  filter_upwards [eventually_differentiableAt_of_isSmoothNear hph0, eventually_differentiableAt_of_isSmoothNear hP, hα] with w h1 h2 h3
  have e : (fun w => (d.localMap (d.parameter, w)).re) =
      fun w => Complex.reCLM (d.localMap (d.parameter, w) + ((d.kappaProfile w : ℝ) : ℂ) * Complex.I) := by
    funext w; simp
  have d1 : HasFDerivAt (fun w => (ph0 w).re) (Complex.reCLM ∘L fderiv ℝ ph0 w) w :=
    Complex.reCLM.hasFDerivAt.comp w h1.hasFDerivAt
  have d2 : HasFDerivAt (fun w => Complex.reCLM (d.localMap (d.parameter, w) + ((d.kappaProfile w : ℝ) : ℂ) * Complex.I))
      (Complex.reCLM ∘L fderiv ℝ (fun w => d.localMap (d.parameter, w) + ((d.kappaProfile w : ℝ) : ℂ) * Complex.I) w) w :=
    Complex.reCLM.hasFDerivAt.comp w h2.hasFDerivAt
  refine ⟨d1.differentiableAt, e ▸ d2.differentiableAt, ?_⟩
  rw [d1.fderiv, e, d2.fderiv, ← h3]
  rfl

end MidRegionPositivity
end MonopoleEquations
