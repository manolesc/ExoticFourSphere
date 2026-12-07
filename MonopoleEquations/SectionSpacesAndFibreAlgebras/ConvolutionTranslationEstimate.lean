import MonopoleEquations.SectionSpacesAndFibreAlgebras.RescaledMollifier
open scoped Convolution ContDiff Pointwise RealInnerProductSpace
open MeasureTheory ContinuousLinearMap

noncomputable section
namespace MonopoleEquations.MollifierConvolution
open MonopoleEquations

variable {ρ : RealFourSpace → ℝ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem integral_inner_convolve_symm (hρ : IsMollifierProfile ρ) (K : Set RealFourSpace) (hK : IsCompact K) (n : ℕ) (f g : RealFourSpace → W)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) (hg : ContDiff ℝ ∞ g) (hsg : tsupport g ⊆ K) :
    ∫ x, ⟪convolve (rescaledMollifier ρ n) f x, g x⟫ = ∫ x, ⟪f x, convolve (rescaledMollifier ρ n) g x⟫ := by
  set r := rescaledMollifier ρ n
  have hr : Continuous r := (contDiff_rescaledMollifier hρ n).continuous
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hsg
  have hrx : ∀ x, Continuous fun y => r (x - y) := fun x => hr.comp (continuous_const.sub continuous_id)
  have e1 : ∀ x, ⟪convolve r f x, g x⟫ = ∫ y, r (x - y) * ⟪f y, g x⟫ := by
    intro x
    unfold convolve
    rw [real_inner_comm, ← integral_inner]
    · congr 1; funext y; rw [real_inner_smul_right, real_inner_comm]
    · exact integrable_of_continuous_of_hasCompactSupport ((hrx x).smul hf.continuous) (hasCompactSupport_of_eq_zero_imp hfc fun y hy => by simp [hy])
  have e2 : ∀ x, ⟪f x, convolve r g x⟫ = ∫ y, r (x - y) * ⟪f x, g y⟫ := by
    intro x
    unfold convolve
    rw [← integral_inner]
    · congr 1; funext y; rw [real_inner_smul_right]
    · exact integrable_of_continuous_of_hasCompactSupport ((hrx x).smul hg.continuous) (hasCompactSupport_of_eq_zero_imp hgc fun y hy => by simp [hy])
  simp_rw [e1, e2]
  have hint : Integrable (Function.uncurry fun x y => r (x - y) * ⟪f y, g x⟫)
      (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun (x y : RealFourSpace) => r (x - y) * ⟪f y, g x⟫) :=
      (hr.comp (continuous_fst.sub continuous_snd)).mul
        ((hf.continuous.comp continuous_snd).inner (hg.continuous.comp continuous_fst))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (IsCompact.prod hgc hfc) ?_
    rintro ⟨x, y⟩ hp
    simp only [Function.uncurry_apply_pair]
    by_cases hx : x ∈ tsupport g
    · have hy : y ∉ tsupport f := fun hy => hp ⟨hx, hy⟩
      simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [integral_integral_swap hint]
  congr 1; funext x; congr 1; funext y
  rw [← neg_sub, show r (-(x - y)) = r (x - y) from rescaledMollifier_neg hρ n _]

theorem norm_sub_sq_le_integral_fderiv_segment (f : RealFourSpace → W) (hf : ContDiff ℝ ∞ f) (x t : RealFourSpace) :
    ‖f (x - t) - f x‖ ^ 2 ≤ ‖t‖ ^ 2 * ∫ s in Set.Ioc (0:ℝ) 1, ‖fderiv ℝ f (x - s • t)‖ ^ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (x - s • t)) (fderiv ℝ f (x - s • t) (-t)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x - s • t) (-t) s := by
      simpa using ((hasDerivAt_id s).smul_const t).const_sub x
    exact (hd (x - s • t)).hasFDerivAt.comp_hasDerivAt s h1
  have hpc : Continuous fun s : ℝ => x - s • t := continuous_const.sub (continuous_id.smul continuous_const)
  have hcont : Continuous fun s : ℝ => fderiv ℝ f (x - s • t) (-t) :=
    (hc.comp hpc).clm_apply continuous_const
  have hftc : ∫ s in (0:ℝ)..1, fderiv ℝ f (x - s • t) (-t) = f (x - t) - f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hpath s)
      (hcont.intervalIntegrable 0 1)]
    simp
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
  set a := fun s : ℝ => ‖fderiv ℝ f (x - s • t)‖ with ha_def
  have ha : Continuous a := (hc.comp hpc).norm
  have hint : ∀ (F : ℝ → ℝ), Continuous F → Integrable F (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    fun F hF => (hF.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h1 : ‖∫ s in Set.Ioc (0:ℝ) 1, fderiv ℝ f (x - s • t) (-t)‖ ≤
      ∫ s in Set.Ioc (0:ℝ) 1, a s * ‖t‖ :=
    norm_integral_le_of_norm_le (hint _ (ha.mul continuous_const))
      (Filter.Eventually.of_forall fun s => by
        simpa [a, norm_neg] using (fderiv ℝ f (x - s • t)).le_opNorm (-t))
  rw [integral_mul_const] at h1
  have hcs : (∫ s in Set.Ioc (0:ℝ) 1, a s) ^ 2 ≤ ∫ s in Set.Ioc (0:ℝ) 1, a s ^ 2 := by
    have := sq_integral_mul_le_weighted (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) (fun _ => (1:ℝ)) a
      (fun _ => zero_le_one) (hint _ continuous_const) (hint _ (continuous_const.mul ha))
      (hint _ (continuous_const.mul (ha.pow 2)))
    simpa using this
  calc ‖∫ s in Set.Ioc (0:ℝ) 1, fderiv ℝ f (x - s • t) (-t)‖ ^ 2
      ≤ ((∫ s in Set.Ioc (0:ℝ) 1, a s) * ‖t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖t‖ ^ 2 * (∫ s in Set.Ioc (0:ℝ) 1, a s) ^ 2 := by ring
    _ ≤ ‖t‖ ^ 2 * ∫ s in Set.Ioc (0:ℝ) 1, a s ^ 2 := mul_le_mul_of_nonneg_left hcs (by positivity)

theorem integrable_and_integral_fderiv_segment_eq (f : RealFourSpace → W) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (t : RealFourSpace) :
    Integrable (fun x => ∫ s in Set.Ioc (0:ℝ) 1, ‖fderiv ℝ f (x - s • t)‖ ^ 2) ∧
    ∫ x, ∫ s in Set.Ioc (0:ℝ) 1, ‖fderiv ℝ f (x - s • t)‖ ^ 2 = ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  set u := fun y => ‖fderiv ℝ f y‖ ^ 2 with hu_def
  have hu : Continuous u := (hf.continuous_fderiv (by simp)).norm.pow 2
  have huc : HasCompactSupport u := hasCompactSupport_of_eq_zero_imp (hfc.fderiv (𝕜 := ℝ)) fun x hx => by simp [u, hx]
  have hui : Integrable u := integrable_of_continuous_of_hasCompactSupport hu huc
  have hFc : Continuous fun p : RealFourSpace × ℝ => u (p.1 - p.2 • t) :=
    hu.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hFi : Integrable (fun p : RealFourSpace × ℝ => u (p.1 - p.2 • t))
      (volume.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun s => hui.comp_sub_right (s • t), ?_⟩
    have : (fun s : ℝ => ∫ x, ‖u (x - s • t)‖) = fun _ => ∫ x, ‖u x‖ := by
      funext s; exact integral_sub_right_eq_self (fun x => ‖u x‖) (s • t)
    simp only [this]
    exact integrable_const _
  refine ⟨hFi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x s => u (x - s • t)) hFi]
  have : ∀ s : ℝ, ∫ x, u (x - s • t) = ∫ x, u x := fun s => integral_sub_right_eq_self u (s • t)
  simp only [this]
  simp

theorem integral_norm_translate_sub_sq_le (f : RealFourSpace → W) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (t : RealFourSpace) :
    ∫ x, ‖f (x - t) - f x‖ ^ 2 ≤ ‖t‖ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  obtain ⟨hi, he⟩ := integrable_and_integral_fderiv_segment_eq f hf hfc t
  calc ∫ x, ‖f (x - t) - f x‖ ^ 2
      ≤ ∫ x, ‖t‖ ^ 2 * ∫ s in Set.Ioc (0:ℝ) 1, ‖fderiv ℝ f (x - s • t)‖ ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (hi.const_mul _) (Filter.Eventually.of_forall fun x => norm_sub_sq_le_integral_fderiv_segment f hf x t)
    _ = _ := by rw [integral_const_mul, he]

end MonopoleEquations.MollifierConvolution
