import MonopoleEquations.NeckMetricEstimates.WidthOfDepthBounds
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSmoothNear_comp_pair {F : ℝ × ℝ → ℝ} {g h : E → ℝ} {x : E} (hF : IsSmoothNear F (g x, h x)) (hg : IsSmoothNear g x)
    (hh : IsSmoothNear h x) : IsSmoothNear (fun y => F (g y, h y)) x := by
  have hgh : IsSmoothNear (fun y => (g y, h y)) x := by
    filter_upwards [hg, hh] with y a b using ContDiffAt.prodMk a b
  have hc : ContinuousAt (fun y => (g y, h y)) x := hgh.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hF, hgh] with y h1 h2
  exact h1.comp y h2

theorem isSmoothNear_of_eventuallyEq {f g : E → ℝ} {x : E} (h : IsSmoothNear f x) (hgf : g =ᶠ[𝓝 x] f) : IsSmoothNear g x := by
  have : ∀ᶠ y in 𝓝 x, g =ᶠ[𝓝 y] f := hgf.eventually_nhds
  filter_upwards [h, this] with y a b using a.congr_of_eventuallyEq b

theorem abs_inv_mul_lt_one {M y : ℝ} (hy : 0 < y) (hM : y < M) : |M⁻¹ * y| < 1 := by
  have hM0 : 0 < M := hy.trans hM
  rw [abs_of_pos (by positivity), inv_mul_lt_iff₀ hM0]; linarith

theorem isSmoothNear_selfInteractionTerm [hP : Fact ProfileFunctionProperties] {A : ℝ} {T l : E → ℝ} {x : E} (hT : IsSmoothNear T x) (hl : IsSmoothNear l x)
    (hA : 0 < A) (h1 : 0 < A + l x) (h2 : |T x * A| < 1) (h3 : |T x * (A + l x)| < 1) :
    IsSmoothNear (fun y => BubbleGluing.selfInteractionTerm A (T y) (l y)) x :=
  isSmoothNear_comp_pair (F := fun z : ℝ × ℝ => BubbleGluing.selfInteractionTerm A z.1 z.2) (hP.out.isSmoothNear_jointly A hA (T x, l x) h1 h2 h3).1 hT hl

theorem isSmoothNear_farInteractionTerm [hP : Fact ProfileFunctionProperties] {A : ℝ} {T l : E → ℝ} {x : E} (hT : IsSmoothNear T x) (hl : IsSmoothNear l x)
    (hA : 0 < A) (h1 : 0 < A + l x) (h2 : |T x * A| < 1) (h3 : |T x * (A + l x)| < 1) :
    IsSmoothNear (fun y => BubbleGluing.farInteractionTerm A (T y) (l y)) x :=
  isSmoothNear_comp_pair (F := fun z : ℝ × ℝ => BubbleGluing.farInteractionTerm A z.1 z.2) (hP.out.isSmoothNear_jointly A hA (T x, l x) h1 h2 h3).2 hT hl

theorem isSmoothNear_modelPotential [Fact ProfileFunctionProperties] {A : ℝ} {M a b : E → ℝ} {x : E} (hM : IsSmoothNear M x) (ha : IsSmoothNear a x)
    (hb : IsSmoothNear b x) (hA : 0 < A) (hM0 : 0 < M x) (h1 : 0 < A + a x) (h2 : 0 ≤ b x)
    (h3 : A + (a x + b x) < M x) (h4 : A + b x < M x) :
    IsSmoothNear (fun y => BubbleGluing.modelPotential A (M y) (a y) (b y)) x := by
  have hMi : IsSmoothNear (fun y => (M y)⁻¹) x := isSmoothNear_comp (isSmoothNear_inv hM0) hM
  have hA' : |(M x)⁻¹ * A| < 1 := abs_inv_mul_lt_one hA (by linarith)
  unfold BubbleGluing.modelPotential
  refine isSmoothNear_add (isSmoothNear_add ?_ ?_) ?_
  · exact isSmoothNear_selfInteractionTerm hMi ha hA h1 hA' (abs_inv_mul_lt_one h1 (by linarith))
  · exact isSmoothNear_selfInteractionTerm hMi hb hA (by linarith) hA' (abs_inv_mul_lt_one (by linarith) h4)
  · exact isSmoothNear_farInteractionTerm hMi (isSmoothNear_add ha hb) hA (by linarith) hA' (abs_inv_mul_lt_one (by linarith) h3)

theorem isSmoothNear_widthOfDepth {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) (hb : 0 < K.constants.lengthOffset + b) :
    IsSmoothNear (fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2) (p, b) := by
  obtain ⟨-, hk, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses h
  have hkL : 0 < K.kappa * K.gluing.depth := by positivity
  refine UniformDerivBoundsCalculus.isSmoothNear_of_isOpen _ {z : ℝ × ℝ | 0 < K.constants.lengthOffset + z.2}
    (isOpen_lt continuous_const (continuous_const.add continuous_snd)) (fun y hy => ?_) (p, b) hb
  have hy : 0 < K.constants.lengthOffset + y.2 := hy
  show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => K.fullWidth * Real.exp (3 * Real.log K.gluing.depth * smoothStep z.1 *
    smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + z.2)) / (Real.log K.gluing.depth / 2)))) y
  have hin : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + z.2))) y := by
    apply ContDiffAt.log
    · exact contDiffAt_const.div (contDiffAt_const.add contDiffAt_snd) hy.ne'
    · exact (div_pos hkL hy).ne'
  apply contDiffAt_const.mul
  apply ContDiffAt.exp
  apply ContDiffAt.mul (contDiffAt_const.mul (Real.smoothTransition.contDiffAt.comp y contDiffAt_fst))
  exact Real.smoothTransition.contDiffAt.comp y (hin.div_const _)

set_option maxHeartbeats 1000000 in
theorem isSmoothNear_potentialPerturbation [Fact ProfileFunctionProperties] {K : BubblingData} (h : K.NumericalHypotheses) (p ah b : ℝ) (hR : K.IsAdmissibleHeightDepth p ah b) :
    IsSmoothNear (fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2) (p, ah, b) := by
  obtain ⟨hA, hk, hk6, -, -, hL, -⟩ := bounds_of_numericalHypotheses h
  obtain ⟨r1, r2, r3, r4⟩ := hR
  have hML : K.fullWidth = 2 * K.gluing.depth + 2 * K.constants.lengthOffset := rfl
  have hkL : 0 < K.kappa * K.gluing.depth := by positivity
  have hkL' : K.kappa * K.gluing.depth ≤ K.gluing.depth / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right hk6 (by linarith : (0 : ℝ) ≤ K.gluing.depth); linarith
  have hMg := fullWidth_le_widthOfDepth h p b
  have hA0 : 0 < K.constants.lengthOffset := by linarith
  show IsSmoothNear (fun z : ℝ × ℝ × ℝ => ((1 - smoothStep (z.2.1 / (K.kappa * K.gluing.depth) - 1)) *
    BubbleGluing.modelPotential K.constants.lengthOffset K.fullWidth (z.2.1 - K.constants.lengthOffset) z.2.2 + smoothStep (z.2.1 / (K.kappa * K.gluing.depth) - 1) *
    BubbleGluing.modelPotential K.constants.lengthOffset (K.widthOfDepth z.1 z.2.2) (z.2.1 - K.constants.lengthOffset) z.2.2) - BubbleGluing.selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ z.2.2) (p, ah, b)
  have hbb : IsSmoothNear (fun z : ℝ × ℝ × ℝ => z.2.2) (p, ah, b) := isSmoothNear_of_contDiff (by fun_prop) (p, ah, b)
  have hp : IsSmoothNear (fun z : ℝ × ℝ × ℝ => z.1) (p, ah, b) := isSmoothNear_of_contDiff (by fun_prop) (p, ah, b)
  have ha' : IsSmoothNear (fun z : ℝ × ℝ × ℝ => z.2.1 - K.constants.lengthOffset) (p, ah, b) := isSmoothNear_of_contDiff (by fun_prop) (p, ah, b)
  have hσ : IsSmoothNear (fun z : ℝ × ℝ × ℝ => smoothStep (z.2.1 / (K.kappa * K.gluing.depth) - 1)) (p, ah, b) :=
    isSmoothNear_comp (isSmoothNear_smoothStep _) (isSmoothNear_of_contDiff (by fun_prop) (p, ah, b))
  have hwidth_smooth : IsSmoothNear (fun z : ℝ × ℝ × ℝ => K.widthOfDepth z.1 z.2.2) (p, ah, b) :=
    isSmoothNear_comp_pair (F := fun q : ℝ × ℝ => K.widthOfDepth q.1 q.2) (isSmoothNear_widthOfDepth h p b (by linarith)) hp hbb
  have hc1 : IsSmoothNear (fun _ : ℝ × ℝ × ℝ => (1 : ℝ)) (p, ah, b) := isSmoothNear_of_contDiff contDiff_const (p, ah, b)
  have hcM : IsSmoothNear (fun _ : ℝ × ℝ × ℝ => K.fullWidth) (p, ah, b) := isSmoothNear_of_contDiff contDiff_const (p, ah, b)
  have hcMi : IsSmoothNear (fun _ : ℝ × ℝ × ℝ => K.fullWidth⁻¹) (p, ah, b) := isSmoothNear_of_contDiff contDiff_const (p, ah, b)
  have c1 : 0 < K.constants.lengthOffset + (ah - K.constants.lengthOffset) := by linarith
  have c4 : K.constants.lengthOffset + b < K.fullWidth := by rw [hML]; linarith
  have c3' : K.constants.lengthOffset + (ah - K.constants.lengthOffset + b) < K.widthOfDepth p b := by rw [hML] at hMg; linarith
  have c4' : K.constants.lengthOffset + b < K.widthOfDepth p b := by linarith
  have T1 : IsSmoothNear (fun z : ℝ × ℝ × ℝ => (1 - smoothStep (z.2.1 / (K.kappa * K.gluing.depth) - 1)) *
      BubbleGluing.modelPotential K.constants.lengthOffset K.fullWidth (z.2.1 - K.constants.lengthOffset) z.2.2) (p, ah, b) := by
    by_cases hlt : ah < 3 * (K.kappa * K.gluing.depth)
    · have c3 : K.constants.lengthOffset + (ah - K.constants.lengthOffset + b) < K.fullWidth := by rw [hML]; linarith
      have U1 := isSmoothNear_modelPotential (A := K.constants.lengthOffset) (M := fun _ => K.fullWidth) (a := fun z => z.2.1 - K.constants.lengthOffset) (b := fun z => z.2.2)
          (x := (p, ah, b)) hcM ha' hbb hA0 (fullWidth_pos h) c1 r2 c3 c4
      exact isSmoothNear_mul (isSmoothNear_sub hc1 hσ) U1
    · push_neg at hlt
      refine isSmoothNear_of_eventuallyEq (isSmoothNear_of_contDiff (contDiff_const (c := (0 : ℝ))) (p, ah, b)) ?_
      have ho : IsOpen {z : ℝ × ℝ × ℝ | 2 * (K.kappa * K.gluing.depth) < z.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      filter_upwards [ho.mem_nhds (show 2 * (K.kappa * K.gluing.depth) < ah by linarith)] with z hz
      have hz' : 2 * (K.kappa * K.gluing.depth) < z.2.1 := hz
      have h1 : smoothStep (z.2.1 / (K.kappa * K.gluing.depth) - 1) = 1 := by
        apply Real.smoothTransition.one_of_one_le
        rw [le_sub_iff_add_le, le_div_iff₀ hkL]; linarith
      rw [h1]; ring
  have U2 := isSmoothNear_modelPotential (A := K.constants.lengthOffset) (M := fun z => K.widthOfDepth z.1 z.2.2) (a := fun z => z.2.1 - K.constants.lengthOffset)
      (b := fun z => z.2.2) (x := (p, ah, b)) hwidth_smooth ha' hbb hA0 (widthOfDepth_pos h p b) c1 r2 c3' c4'
  have T3 := isSmoothNear_selfInteractionTerm (T := fun _ => K.fullWidth⁻¹) (l := fun z => z.2.2) (x := (p, ah, b)) hcMi hbb hA0
      (show 0 < K.constants.lengthOffset + b by linarith) (abs_inv_mul_lt_one hA0 (by linarith))
      (abs_inv_mul_lt_one (show 0 < K.constants.lengthOffset + b by linarith) c4)
  exact isSmoothNear_sub (isSmoothNear_add T1 (isSmoothNear_mul hσ U2)) T3

theorem isSmoothNear_and_widthOfDepth_bounds [Fact ProfileFunctionProperties] (K : BubblingData) (h : K.NumericalHypotheses) (p ah b : ℝ) (hR : K.IsAdmissibleHeightDepth p ah b) :
    IsSmoothNear (fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2) (p, ah, b) ∧ IsSmoothNear (fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2) (p, b) ∧
    K.fullWidth ≤ K.widthOfDepth p b ∧ K.widthOfDepth p b ≤ K.fullWidth * K.gluing.depth ^ 3 ∧ (p ≤ 0 ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b → K.widthOfDepth p b = K.fullWidth) ∧
    (K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth → K.widthOfDepth p b = K.widthOfDepth p 0) := by
  have hA := (bounds_of_numericalHypotheses h).1
  have e := widthOfDepth_eq_of_large_or_small h p b hR.2.1
  exact ⟨isSmoothNear_potentialPerturbation h p ah b hR, isSmoothNear_widthOfDepth h p b (by linarith [hR.2.1]), fullWidth_le_widthOfDepth h p b, widthOfDepth_le_fullWidth_mul_depth_pow h p b, e.1, e.2⟩

end ProfileJetBounds
end MonopoleEquations
