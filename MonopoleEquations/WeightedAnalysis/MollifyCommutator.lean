import MonopoleEquations.WeightedAnalysis.CommutatorIteratedDerivativeBounds
open scoped Topology ContDiff RealInnerProductSpace
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace PlanarMollifierCommutator
open WeightedPuncturedPlane

theorem withTop_top_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  first | simp | decide | exact_mod_cast ENat.top_ne_zero

theorem isSmoothSupportedIn_univ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ → V} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : IsSmoothSupportedIn univ f := ⟨hf, hc, subset_univ _⟩

theorem contDiff_mollify_and_hasCompactSupport (hCv : FlatConvolutionProperties) {ε : ℝ} (hε : 0 < ε) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : ℂ → V) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (mollify ε f) ∧ HasCompactSupport (mollify ε f) := by
  have := ((hCv V ε hε univ).1 f (isSmoothSupportedIn_univ hf hc)).1
  exact ⟨this.1, this.2.1⟩

theorem contDiff_apply_and_hasCompactSupport {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (A : ℂ → V →L[ℝ] V') (hAs : ContDiff ℝ ∞ A) (f : ℂ → V) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun w => A w (f w)) ∧ HasCompactSupport (fun w => A w (f w)) := by
  refine ⟨hAs.clm_apply hf, hc.mono fun w hw => ?_⟩
  exact Function.mem_support.2 (fun h0 => (Function.mem_support.1 hw) (by simp [h0]))

theorem exists_norm_sub_le_mul_norm_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : ℂ → V) (hAs : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) : ∃ L, 0 ≤ L ∧ ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL⟩ := (hAs.continuous_fderiv withTop_top_ne_zero).bounded_above_of_compact_support
    (hAc.fderiv (𝕜 := ℝ))
  refine ⟨max L 0, le_max_right _ _, fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hAs.differentiable withTop_top_ne_zero x)
    (fun x _ => (hL x).trans (le_max_left L 0)) convex_univ (mem_univ y) (mem_univ x)

theorem mollifierKernel_properties (hCv : FlatConvolutionProperties) {ε : ℝ} (hε : 0 < ε) : Continuous (mollifierKernel ε) ∧ HasCompactSupport (mollifierKernel ε) ∧
    (∀ y, 0 ≤ mollifierKernel ε y) ∧ (∀ y, ε ≤ ‖y‖ → mollifierKernel ε y = 0) ∧ ∫ y, mollifierKernel ε y = 1 := by
  obtain ⟨-, -, hk, hkc, hk1⟩ := hCv ℝ ε hε univ
  refine ⟨hkc, HasCompactSupport.intro (isCompact_closedBall 0 ε) fun y hy => (hk y).2.2 ?_,
    fun y => (hk y).1, fun y hy => (hk y).2.2 hy, hk1⟩
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact hy.le

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def mollifyCommutator (ε : ℝ) (A : ℂ → W →L[ℝ] W') (f : ℂ → W) (z : ℂ) : W' :=
  A z (mollify ε f z) - mollify ε (fun w => A w (f w)) z

def sumSqNormIteratedFDeriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℂ → V) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∫ z, ‖iteratedFDeriv ℝ i g z‖ ^ 2

theorem contDiff_mollifyCommutator_and_hasCompactSupport (hCv : FlatConvolutionProperties) {ε : ℝ} (hε : 0 < ε) (A : ℂ → W →L[ℝ] W') (hAs : ContDiff ℝ ∞ A)
    (f : ℂ → W) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (mollifyCommutator ε A f) ∧ HasCompactSupport (mollifyCommutator ε A f) := by
  have hcv := contDiff_mollify_and_hasCompactSupport hCv hε f hf hc
  have hp := contDiff_apply_and_hasCompactSupport A hAs f hf hc
  have hcp := contDiff_mollify_and_hasCompactSupport hCv hε _ hp.1 hp.2
  have hq := contDiff_apply_and_hasCompactSupport A hAs (mollify ε f) hcv.1 hcv.2
  exact ⟨hq.1.sub hcp.1, hq.2.sub hcp.2⟩

theorem fderiv_mollifyCommutator_apply (hCv : FlatConvolutionProperties) {ε : ℝ} (hε : 0 < ε) (A : ℂ → W →L[ℝ] W') (hAs : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (f : ℂ → W) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z v : ℂ) :
    fderiv ℝ (mollifyCommutator ε A f) z v =
      mollifyCommutator ε (fun w => fderiv ℝ A w v) f z + mollifyCommutator ε A (fun w => fderiv ℝ f w v) z := by
  obtain ⟨hdf, hdfc⟩ := contDiff_fderiv_apply_and_hasCompactSupport f hf hc v
  obtain ⟨hdA, -⟩ := contDiff_fderiv_apply_and_hasCompactSupport A hAs hAc v
  have hcv := contDiff_mollify_and_hasCompactSupport hCv hε f hf hc
  have hp := contDiff_apply_and_hasCompactSupport A hAs f hf hc
  have hCA := (hCv W' ε hε univ).1 _ (isSmoothSupportedIn_univ hp.1 hp.2)
  have hCf := (hCv W ε hε univ).1 _ (isSmoothSupportedIn_univ hf hc)
  have d1 : DifferentiableAt ℝ A z := hAs.differentiable withTop_top_ne_zero z
  have d2 : DifferentiableAt ℝ (mollify ε f) z := hcv.1.differentiable withTop_top_ne_zero z
  have d3 : DifferentiableAt ℝ (mollify ε (fun w => A w (f w))) z :=
    (contDiff_mollify_and_hasCompactSupport hCv hε _ hp.1 hp.2).1.differentiable withTop_top_ne_zero z
  have e1 : mollifyCommutator ε A f = fun z => A z (mollify ε f z) - mollify ε (fun w => A w (f w)) z := rfl
  rw [e1, fderiv_fun_sub (d1.clm_apply d2) d3, fderiv_clm_apply d1 d2]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hCf.2.1 z v, hCA.2.1 z v]
  have hfd : (fun w => fderiv ℝ (fun w => A w (f w)) w v) =
      (fun w => A w (fderiv ℝ f w v)) + (fun w => fderiv ℝ A w v (f w)) := by
    funext w
    rw [fderiv_clm_apply (hAs.differentiable withTop_top_ne_zero w) (hf.differentiable withTop_top_ne_zero w)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Pi.add_apply]
  have hq1 := contDiff_apply_and_hasCompactSupport A hAs _ hdf hdfc
  have hq2 := contDiff_apply_and_hasCompactSupport _ hdA f hf hc
  rw [hfd, (((hCv W' ε hε univ).1 _ (isSmoothSupportedIn_univ hq1.1 hq1.2)).2.2.2.2.2.2.1 _ (isSmoothSupportedIn_univ hq2.1 hq2.2)).1,
    Pi.add_apply]
  simp only [mollifyCommutator]
  abel

theorem mollifyCommutator_eq_mollify_sub (hCv : FlatConvolutionProperties) {ε : ℝ} (hε : 0 < ε) (A : ℂ → W →L[ℝ] W') (hAs : ContDiff ℝ ∞ A)
    (f : ℂ → W) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : ℂ) :
    mollifyCommutator ε A f z = mollify ε (fun w => A z (f w) - A w (f w)) z := by
  have hFs : ContDiff ℝ ∞ (fun w => A z (f w)) := (A z).contDiff.comp hf
  have hFc : HasCompactSupport (fun w => A z (f w)) := hc.comp_left (g := A z) (map_zero _)
  have hG := contDiff_apply_and_hasCompactSupport A hAs f hf hc
  have hGs' : IsSmoothSupportedIn univ ((-1 : ℝ) • fun w => A w (f w)) := isSmoothSupportedIn_univ (hG.1.const_smul _) (hG.2.smul_left)
  have eF : (fun w => A z (f w) - A w (f w)) =
      (fun w => A z (f w)) + (-1 : ℝ) • (fun w => A w (f w)) := by
    funext w; simp [sub_eq_add_neg]
  rw [eF, (((hCv W' ε hε univ).1 _ (isSmoothSupportedIn_univ hFs hFc)).2.2.2.2.2.2.1 _ hGs').1, Pi.add_apply,
    ((hCv W' ε hε univ).1 _ (isSmoothSupportedIn_univ hG.1 hG.2)).2.2.2.2.2.1 (-1), Pi.smul_apply,
    ((hCv W ε hε univ).1 f (isSmoothSupportedIn_univ hf hc)).2.2.2.2.2.2.2 W' (A z) z]
  simp [mollifyCommutator, sub_eq_add_neg]

end
end PlanarMollifierCommutator
end MonopoleEquations
