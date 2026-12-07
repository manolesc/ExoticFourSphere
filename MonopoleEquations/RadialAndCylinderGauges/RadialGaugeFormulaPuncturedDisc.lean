import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Set Metric MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace PuncturedDiscRadialIdentity
open PlanarFieldEquations

theorem bracket_self (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket ξ ξ = 0 := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem isOpen_puncturedDisc (ρ : ℝ) : IsOpen (puncturedDisc ρ) := isOpen_ball.sdiff isClosed_singleton

theorem smul_mem_puncturedDisc {ρ : ℝ} {z : ℂ} (hz : z ∈ puncturedDisc ρ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : s • z ∈ puncturedDisc ρ := by
  rw [puncturedDisc, Set.mem_sdiff] at hz ⊢
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff] at hz1 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact hs.2
      _ < ρ := by simpa using hz1
  · simp only [mem_singleton_iff] at hz2 ⊢
    exact smul_ne_zero hs.1.ne' hz2

theorem re_smul_one_add_im_smul_I (w : ℂ) : w.re • (1 : ℂ) + w.im • Complex.I = w := by
  apply Complex.ext <;> simp

theorem derivs_eq_zero_of_re_smul_add_im_smul_eq_zero {U : Set ℂ} (hU : IsOpen U) {a b : ℂ → GaugeAlgebra} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hr : ∀ z ∈ U, z.re • a z + z.im • b z = 0) {y : ℂ} (hy : y ∈ U) :
    a y + y.re • derivAlongReal a y + y.im • derivAlongReal b y = 0 ∧ y.re • derivAlongImag a y + b y + y.im • derivAlongImag b y = 0 := by
  have hda : DifferentiableAt ℝ a y := (ha.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hdb : DifferentiableAt ℝ b y := (hb.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hre : HasFDerivAt (fun y : ℂ => y.re) Complex.reCLM y := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun y : ℂ => y.im) Complex.imCLM y := Complex.imCLM.hasFDerivAt
  have hφ := (hre.smul hda.hasFDerivAt).add (him.smul hdb.hasFDerivAt)
  have h0 : HasFDerivAt (fun y : ℂ => y.re • a y + y.im • b y) (0 : ℂ →L[ℝ] GaugeAlgebra) y := by
    apply (hasFDerivAt_const (0 : GaugeAlgebra) y).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hy] with w hw using hr w hw
  have he := hφ.unique h0
  have e1 := congrArg (fun L => L 1) he
  have e2 := congrArg (fun L => L Complex.I) he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add,
    ContinuousLinearMap.zero_apply] at e1 e2
  constructor
  · rw [← e1]; simp only [derivAlongReal]; abel
  · rw [← e2]; simp only [derivAlongImag]; abel

theorem intervalIntegrable_smul_smul_comp_of_norm_le_rpow {c : ℂ → GaugeAlgebra} {U : Set ℂ} (hc : ContinuousOn c U) {z : ℂ} (k β C δ : ℝ) (hβ : -2 < β)
    (hδ : 0 < δ) (hU : ∀ s ∈ Ioc (0 : ℝ) δ, s • z ∈ U)
    (hB : ∀ s ∈ Ioc (0 : ℝ) δ, ‖c (s • z)‖ ≤ C * ‖s • z‖ ^ β) :
    IntervalIntegrable (fun s : ℝ => k • (s • c (s • z))) volume 0 δ := by
  have hg : IntervalIntegrable (fun s : ℝ => (|k| * C * ‖z‖ ^ β) * s ^ (1 + β)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  refine hg.mono_fun' ?_ ?_
  · rw [uIoc_of_le hδ.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.const_smul (ContinuousOn.smul (f := fun s : ℝ => s) continuousOn_id ?_) k
    exact hc.comp (by fun_prop) (fun s hs => hU s hs)
  · rw [uIoc_of_le hδ.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := hs.1
    have h1 := hB s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, Real.mul_rpow hs0.le (norm_nonneg z)] at h1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    rw [Real.rpow_add hs0, Real.rpow_one]
    calc |k| * (s * ‖c (s • z)‖) ≤ |k| * (s * (C * (s ^ β * ‖z‖ ^ β))) := by gcongr
      _ = |k| * C * ‖z‖ ^ β * (s * s ^ β) := by ring

theorem tendsto_smul_comp_smul_nhdsGT_zero {a : ℂ → GaugeAlgebra} {z : ℂ} (ε C δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hB : ∀ s ∈ Ioc (0 : ℝ) δ, ‖a (s • z)‖ ≤ C * ‖s • z‖ ^ (ε - 1)) :
    Tendsto (fun s : ℝ => s • a (s • z)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => C * ‖z‖ ^ (ε - 1) * s ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => C * ‖z‖ ^ (ε - 1) * s ^ ε) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hε.le))
    have h2 := hc.tendsto
    simp only [Real.zero_rpow hε.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT hδ] with s hs
  have hs0 : 0 < s := hs.1
  have h1 := hB s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, Real.mul_rpow hs0.le (norm_nonneg z)] at h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have he : s ^ ε = s * s ^ (ε - 1) := by
    conv_lhs => rw [show ε = 1 + (ε - 1) by ring]
    rw [Real.rpow_add hs0, Real.rpow_one]
  calc s * ‖a (s • z)‖ ≤ s * (C * (s ^ (ε - 1) * ‖z‖ ^ (ε - 1))) := by gcongr
    _ = C * ‖z‖ ^ (ε - 1) * s ^ ε := by rw [he]; ring

theorem eq_smul_radialIntegral_of_add_smul_fderiv_eq {ρ : ℝ} {a c : ℂ → GaugeAlgebra} (hρ : 0 < ρ) (ha : ContDiffOn ℝ ∞ a (puncturedDisc (2 * ρ)))
    (hc : ContinuousOn c (puncturedDisc (2 * ρ))) {ε β Ca Cc : ℝ} (hε : 0 < ε) (hβ : -2 < β)
    (hBa : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ ρ → ‖a x‖ ≤ Ca * ‖x‖ ^ (ε - 1))
    (hBc : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ ρ → ‖c x‖ ≤ Cc * ‖x‖ ^ β)
    {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) (k : ℝ)
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, a (s • z) + s • fderiv ℝ a (s • z) z = k • (s • c (s • z))) :
    a z = k • radialIntegral 0 c z := by
  have hz0 : z ≠ 0 := by rw [puncturedDisc, Set.mem_sdiff] at hz; simpa using hz.2
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hδ : 0 < min 1 (ρ / ‖z‖) := lt_min one_pos (div_pos hρ hzn)
  have hδ1 : min 1 (ρ / ‖z‖) ≤ 1 := min_le_left _ _
  have hS : ∀ s ∈ Ioc (0 : ℝ) 1, s • z ∈ puncturedDisc (2 * ρ) := fun s hs => smul_mem_puncturedDisc hz hs
  have hsmall : ∀ s ∈ Ioc (0 : ℝ) (min 1 (ρ / ‖z‖)), s • z ≠ 0 ∧ ‖s • z‖ ≤ ρ := by
    intro s hs
    refine ⟨smul_ne_zero hs.1.ne' hz0, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    calc s * ‖z‖ ≤ (ρ / ‖z‖) * ‖z‖ := by gcongr; exact hs.2.trans (min_le_right _ _)
      _ = ρ := div_mul_cancel₀ _ hzn.ne'
  have hIoc : ∀ s ∈ Ioc (0 : ℝ) (min 1 (ρ / ‖z‖)), s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hδ1⟩
  have hder : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s • a (s • z)) (k • (s • c (s • z))) s := by
    intro s hs
    have hda : DifferentiableAt ℝ a (s • z) :=
      (ha.differentiableOn (by simp)).differentiableAt ((isOpen_puncturedDisc _).mem_nhds (hS s hs))
    have hin : HasDerivAt (fun s : ℝ => s • z) z s := by
      simpa using (hasDerivAt_id s).smul_const z
    have h1 : HasDerivAt (fun s : ℝ => s • a (s • z)) (s • fderiv ℝ a (s • z) z + (1 : ℝ) • a (s • z)) s :=
      (hasDerivAt_id s).smul (hda.hasFDerivAt.comp_hasDerivAt s hin)
    exact h1.congr_deriv (by rw [← hd s hs, one_smul, add_comm])
  have hint : IntervalIntegrable (fun s : ℝ => k • (s • c (s • z))) volume 0 1 := by
    refine (intervalIntegrable_smul_smul_comp_of_norm_le_rpow hc k β Cc _ hβ hδ (fun s hs => hS s (hIoc s hs))
      fun s hs => hBc _ (hsmall s hs).1 (hsmall s hs).2).trans ?_
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hδ1]
    refine ContinuousOn.const_smul (ContinuousOn.smul (f := fun s : ℝ => s) continuousOn_id ?_) k
    exact hc.comp (by fun_prop) (fun s hs => hS s ⟨hδ.trans_le hs.1, hs.2⟩)
  have h0 := tendsto_smul_comp_smul_nhdsGT_zero (a := a) (z := z) ε Ca _ hε hδ fun s hs => hBa _ (hsmall s hs).1 (hsmall s hs).2
  have h1 : Tendsto (fun s : ℝ => s • a (s • z)) (𝓝[<] 1) (𝓝 (a z)) := by
    have := (hder 1 ⟨one_pos, le_rfl⟩).continuousAt.tendsto
    simp only [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun s hs => hder s (Ioo_subset_Ioc_self hs)) hint h0 h1
  rw [intervalIntegral.integral_smul, sub_zero] at this
  simp only [radialIntegral, zero_add, sub_zero]
  rw [this]

theorem exists_norm_le_rpow_of_scaledDerivBigONearOrigin {ρ α : ℝ} {f : ℂ → GaugeAlgebra} (hf : ScaledDerivBigONearOrigin α ρ f) :
    ∃ C, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ ρ → ‖f x‖ ≤ C * ‖x‖ ^ α := by
  obtain ⟨C, hC⟩ := hf.2 0
  refine ⟨C, fun x hx hxr => ?_⟩
  have := hC x hx hxr
  simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this

end PuncturedDiscRadialIdentity

open PuncturedDiscRadialIdentity PlanarFieldEquations in
theorem radialGaugeFormulaOnPuncturedDisc : RadialGaugeFormulaOnPuncturedDisc := by
  intro ρ ε β a b hρ hε hβ ha hb hF hr z hz
  have hU : IsOpen (puncturedDisc (2 * ρ)) := isOpen_puncturedDisc _
  obtain ⟨Ca, hCa⟩ := exists_norm_le_rpow_of_scaledDerivBigONearOrigin ha
  obtain ⟨Cb, hCb⟩ := exists_norm_le_rpow_of_scaledDerivBigONearOrigin hb
  obtain ⟨Cf, hCf⟩ := exists_norm_le_rpow_of_scaledDerivBigONearOrigin hF
  have ha' := ha.1
  have hb' := hb.1
  have hfa := ha'.continuousOn_fderiv_of_isOpen hU (by simp)
  have hfb := hb'.continuousOn_fderiv_of_isOpen hU (by simp)
  have hca : ContinuousOn (curvatureComponent a b) (puncturedDisc (2 * ρ)) := by
    show ContinuousOn (fun z => fderiv ℝ b z 1 - fderiv ℝ a z Complex.I + InfinitesimalGaugeAlgebra.bracket (a z) (b z)) _
    exact ((hfb.clm_apply continuousOn_const).sub (hfa.clm_apply continuousOn_const)).add
      ((InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn ha'.continuousOn).clm_apply hb'.continuousOn)
  have key : ∀ (s : ℝ) (f : ℂ → GaugeAlgebra),
      s • fderiv ℝ f (s • z) z = (s * z.re) • derivAlongReal f (s • z) + (s * z.im) • derivAlongImag f (s • z) := by
    intro s f
    have := re_smul_one_add_im_smul_I (s • z)
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at this
    have hL : ∀ (L : ℂ →L[ℝ] GaugeAlgebra), s • L z = (s * z.re) • L 1 + (s * z.im) • L Complex.I := by
      intro L; rw [← map_smul, ← map_smul, ← map_smul, ← map_add, this]
    simp only [derivAlongReal, derivAlongImag]
    exact hL _
  constructor
  · refine eq_smul_radialIntegral_of_add_smul_fderiv_eq hρ ha' hca hε hβ hCa hCf hz _ fun s hs => ?_
    have hy := smul_mem_puncturedDisc hz hs
    obtain ⟨h1, -⟩ := derivs_eq_zero_of_re_smul_add_im_smul_eq_zero hU ha' hb' hr hy
    have h0 := hr _ hy
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h1 h0
    have hbr : (s * z.im) • InfinitesimalGaugeAlgebra.bracket (a (s • z)) (b (s • z)) = 0 := by
      rw [← map_smul, eq_neg_of_add_eq_zero_right h0]; simp [bracket_self]
    rw [key s a]
    simp only [curvatureComponent]
    linear_combination (norm := module) h1 + hbr
  · refine eq_smul_radialIntegral_of_add_smul_fderiv_eq hρ hb' hca hε hβ hCb hCf hz _ fun s hs => ?_
    have hy := smul_mem_puncturedDisc hz hs
    obtain ⟨-, h2⟩ := derivs_eq_zero_of_re_smul_add_im_smul_eq_zero hU ha' hb' hr hy
    have h0 := hr _ hy
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h2 h0
    have hbr : (s * z.re) • InfinitesimalGaugeAlgebra.bracket (a (s • z)) (b (s • z)) = 0 := by
      rw [← ContinuousLinearMap.smul_apply, ← map_smul, eq_neg_of_add_eq_zero_left h0]; simp [bracket_self]
    rw [key s b]
    simp only [curvatureComponent]
    linear_combination (norm := module) h2 - hbr

instance instFactRadialGaugeFormulaOnPuncturedDisc : Fact RadialGaugeFormulaOnPuncturedDisc := ⟨radialGaugeFormulaOnPuncturedDisc⟩

end MonopoleEquations
