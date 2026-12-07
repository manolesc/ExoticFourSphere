import MonopoleEquations.WeightedAnalysis.MollificationDerivativeBounds
open scoped Convolution ContDiff RealInnerProductSpace Pointwise
open MeasureTheory ContinuousLinearMap Metric

noncomputable section
namespace MonopoleEquations.Mollification
open MonopoleEquations MonopoleEquations.WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ε : ℝ}

theorem mollify_comp_neg (f : ℂ → W) (z : ℂ) : mollify ε (fun w => f (-w)) z = mollify ε f (-z) := by
  show ∫ y, mollifierKernel ε y • f (-(z - y)) = ∫ y, mollifierKernel ε y • f (-z - y)
  have h := integral_neg_eq_self (fun y => mollifierKernel ε y • f (-z - y)) volume
  rw [← h]
  congr 1; funext y
  rw [mollifierKernel_neg]; congr 2; ring

theorem mollify_smul (f : ℂ → W) (c : ℝ) : mollify ε (c • f) = c • mollify ε f := by
  funext z
  simp only [mollify, Pi.smul_apply]
  rw [← integral_smul]
  congr 1; funext y
  exact smul_comm _ _ _

theorem mollify_add (hε : 0 < ε) {f g : ℂ → W} (hf : Continuous f) (hg : Continuous g) :
    mollify ε (f + g) = mollify ε f + mollify ε g := by
  funext z
  simp only [mollify, Pi.add_apply, smul_add]
  rw [integral_add (integrable_mollifierKernel_smul hε hf z) (integrable_mollifierKernel_smul hε hg z)]

theorem mollify_comp_continuousLinearMap (hε : 0 < ε) {f : ℂ → W} (hf : Continuous f) {W' : Type} [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (L : W →L[ℝ] W') (z : ℂ) :
    mollify ε (fun w => L (f w)) z = L (mollify ε f z) := by
  simp only [mollify]
  rw [← L.integral_comp_comm (integrable_mollifierKernel_smul hε hf z)]
  simp only [map_smul]

theorem integrable_prod_mollifierKernel_mul_inner (hε : 0 < ε) {f g : ℂ → W} (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Integrable (Function.uncurry fun z y => mollifierKernel ε y * ⟪g z, f (z - y)⟫) (volume.prod volume) := by
  have hc : Continuous (Function.uncurry fun (z y : ℂ) => mollifierKernel ε y * ⟪g z, f (z - y)⟫) :=
    ((continuous_mollifierKernel ε).comp continuous_snd).mul
      ((hg.comp continuous_fst).inner (hf.comp (continuous_fst.sub continuous_snd)))
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hgc.isCompact.prod (isCompact_closedBall (0 : ℂ) ε)) ?_
  rintro ⟨z, y⟩ hp
  simp only [Function.uncurry_apply_pair]
  by_cases hy : ε ≤ ‖y‖
  · simp [mollifierKernel_eq_zero_of_le_norm hε y hy]
  have hz : z ∉ tsupport g := fun hz =>
    hp ⟨hz, by rw [mem_closedBall, dist_zero_right]; exact (not_le.1 hy).le⟩
  have hgz : g z = 0 := by
    by_contra h
    exact hz (subset_tsupport _ h)
  simp [hgz]

theorem integral_inner_mollify_symm (hε : 0 < ε) {K : Set ℂ} {f g : ℂ → W} (hf : IsSmoothSupportedIn K f) (hg : IsSmoothSupportedIn K g) :
    ∫ z, ⟪mollify ε f z, g z⟫ = ∫ z, ⟪f z, mollify ε g z⟫ := by
  have fc := hf.1.continuous
  have gc := hg.1.continuous
  have A : ∀ z, ⟪mollify ε f z, g z⟫ = ∫ y, mollifierKernel ε y * ⟪g z, f (z - y)⟫ := fun z => by
    rw [real_inner_comm]
    show ⟪g z, ∫ y, mollifierKernel ε y • f (z - y)⟫ = _
    rw [← integral_inner (integrable_mollifierKernel_smul hε fc z) (g z)]
    simp only [real_inner_smul_right]
  have B : ∀ w, ⟪f w, mollify ε g w⟫ = ∫ y, mollifierKernel ε y * ⟪f w, g (w - y)⟫ := fun w => by
    show ⟪f w, ∫ y, mollifierKernel ε y • g (w - y)⟫ = _
    rw [← integral_inner (integrable_mollifierKernel_smul hε gc w) (f w)]
    simp only [real_inner_smul_right]
  simp only [A, B]
  rw [integral_integral_swap (integrable_prod_mollifierKernel_mul_inner hε fc gc hg.2.1),
    integral_integral_swap (integrable_prod_mollifierKernel_mul_inner hε gc fc hf.2.1)]
  have hL : ∀ y, ∫ z, mollifierKernel ε y * ⟪g z, f (z - y)⟫ = ∫ w, mollifierKernel ε y * ⟪g (w + y), f w⟫ := fun y => by
    have := integral_add_right_eq_self (μ := volume) (fun z => mollifierKernel ε y * ⟪g z, f (z - y)⟫) y
    simp only [add_sub_cancel_right] at this
    exact this.symm
  have h := integral_neg_eq_self (fun y => ∫ w, mollifierKernel ε y * ⟪f w, g (w - y)⟫) volume
  rw [← h]
  congr 1; funext y
  rw [hL y, mollifierKernel_neg]
  congr 1; funext w
  rw [real_inner_comm, sub_neg_eq_add]

end MonopoleEquations.Mollification
