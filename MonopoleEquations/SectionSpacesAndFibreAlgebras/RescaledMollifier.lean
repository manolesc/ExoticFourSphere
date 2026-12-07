import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConvolutionNormBounds
open scoped Convolution ContDiff Pointwise RealInnerProductSpace
open MeasureTheory ContinuousLinearMap

noncomputable section
namespace MonopoleEquations.MollifierConvolution
open MonopoleEquations

theorem natCast_le_top (j : ℕ) : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

variable {ρ : RealFourSpace → ℝ}

theorem contDiff_rescaledMollifier (hρ : IsMollifierProfile ρ) (n : ℕ) : ContDiff ℝ ∞ (rescaledMollifier ρ n) := by
  unfold rescaledMollifier
  exact contDiff_const.mul (hρ.contDiff.comp (contDiff_const_smul _))

theorem rescaledMollifier_nonneg (hρ : IsMollifierProfile ρ) (n : ℕ) (x : RealFourSpace) : 0 ≤ rescaledMollifier ρ n x :=
  mul_nonneg (by positivity) (hρ.nonneg _)

theorem norm_lt_of_rescaledMollifier_ne_zero (hρ : IsMollifierProfile ρ) (n : ℕ) (x : RealFourSpace) (hx : rescaledMollifier ρ n x ≠ 0) :
    ‖x‖ < 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hn]
  by_contra h
  apply hx
  unfold rescaledMollifier
  rw [hρ.eq_zero_of_one_le_norm _ (by rw [norm_smul, Real.norm_of_nonneg hn.le]; linarith), mul_zero]

theorem hasCompactSupport_rescaledMollifier (hρ : IsMollifierProfile ρ) (n : ℕ) : HasCompactSupport (rescaledMollifier ρ n) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) 1) fun x hx => by
    by_contra h
    apply hx
    rw [mem_closedBall_zero_iff]
    have h1 := norm_lt_of_rescaledMollifier_ne_zero hρ n x h
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith

theorem integral_rescaledMollifier (hρ : IsMollifierProfile ρ) (n : ℕ) : ∫ x, rescaledMollifier ρ n x = 1 := by
  unfold rescaledMollifier
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => ρ x), finrank_euclideanSpace_fin,
    hρ.integral_eq_one]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [smul_eq_mul, mul_one, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity)]

theorem integral_norm_rescaledMollifier (hρ : IsMollifierProfile ρ) (n : ℕ) : ∫ x, ‖rescaledMollifier ρ n x‖ = 1 := by
  simp_rw [Real.norm_of_nonneg (rescaledMollifier_nonneg hρ n _)]
  exact integral_rescaledMollifier hρ n

theorem rescaledMollifier_neg (hρ : IsMollifierProfile ρ) (n : ℕ) (z : RealFourSpace) : rescaledMollifier ρ n (-z) = rescaledMollifier ρ n z := by
  simp only [rescaledMollifier, smul_neg, hρ.apply_neg]

theorem convolve_eq_convolution {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : RealFourSpace → ℝ) (f : RealFourSpace → A) :
    convolve g f = g ⋆[lsmul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  simp [convolve]

theorem integralJetNormSq_univ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (F : RealFourSpace → A)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (k : ℕ) :
    integralJetNormSq Set.univ k F = ∑ j ∈ Finset.range (k + 1), ∫ x, ‖iteratedFDeriv ℝ j F x‖ ^ 2 := by
  unfold integralJetNormSq jetNormSq
  rw [Measure.restrict_univ, integral_finsetSum]
  intro j _
  exact integrable_of_continuous_of_hasCompactSupport ((hF.continuous_iteratedFDeriv (natCast_le_top j)).norm.pow 2)
    (hasCompactSupport_of_eq_zero_imp (hc.iteratedFDeriv (𝕜 := ℝ) j) fun x hx => by simp [hx])

theorem integralJetNormSq_eq_univ_of_tsupport_subset {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (f : RealFourSpace → A)
    (hs : tsupport f ⊆ K) (k : ℕ) : integralJetNormSq K k f = integralJetNormSq Set.univ k f := by
  unfold integralJetNormSq
  rw [Measure.restrict_univ]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  unfold jetNormSq
  refine Finset.sum_eq_zero fun j _ => ?_
  have : iteratedFDeriv ℝ j f x = 0 := by
    by_contra h
    exact hx (hs (support_iteratedFDeriv_subset j h))
  simp [this]

theorem integralJetNormSq_univ_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (F : RealFourSpace → A)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) : integralJetNormSq Set.univ 0 F = ∫ x, ‖F x‖ ^ 2 := by
  rw [integralJetNormSq_univ F hF hc]
  simp [norm_iteratedFDeriv_zero]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem contDiff_convolve_and_tsupport_subset_cthickening (hρ : IsMollifierProfile ρ) (K : Set RealFourSpace) (n : ℕ) (f : RealFourSpace → W) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ K) : ContDiff ℝ ∞ (convolve (rescaledMollifier ρ n) f) ∧
      tsupport (convolve (rescaledMollifier ρ n) f) ⊆ Metric.cthickening (1 / ((n : ℝ) + 1)) K := by
  rw [convolve_eq_convolution]
  refine ⟨(hasCompactSupport_rescaledMollifier hρ n).contDiff_convolution_left _ (contDiff_rescaledMollifier hρ n)
    hf.continuous.locallyIntegrable, ?_⟩
  refine closure_minimal ?_ Metric.isClosed_cthickening
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  refine Metric.mem_cthickening_of_dist_le _ b _ K (hs (subset_tsupport _ hb)) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact (norm_lt_of_rescaledMollifier_ne_zero hρ n a ha).le

theorem exists_uniform_integralJetNormSq_convolve_le (hρ : IsMollifierProfile ρ) (K : Set RealFourSpace) (hK : IsCompact K) (k : ℕ) :
    ∃ C, ∀ n (f : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K →
      integralJetNormSq Set.univ k (convolve (rescaledMollifier ρ n) f) ≤ C * integralJetNormSq K k f := by
  refine ⟨‖(lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)‖ ^ 2, fun n f hf hs => ?_⟩
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  set L := (lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
  have hgc := hasCompactSupport_rescaledMollifier hρ n
  have hg := contDiff_rescaledMollifier hρ n
  have hF : ContDiff ℝ ∞ (rescaledMollifier ρ n ⋆[L, volume] f) :=
    hgc.contDiff_convolution_left _ hg hf.continuous.locallyIntegrable
  have hFc : HasCompactSupport (rescaledMollifier ρ n ⋆[L, volume] f) := hgc.convolution _ hfc
  rw [integralJetNormSq_eq_univ_of_tsupport_subset K f hs, convolve_eq_convolution, integralJetNormSq_univ _ hF hFc, integralJetNormSq_univ _ hf hfc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  set u := fun t => ‖iteratedFDeriv ℝ j f t‖ with hu_def
  have hu : Continuous u := (hf.continuous_iteratedFDeriv (natCast_le_top j)).norm
  have huc : HasCompactSupport u := hasCompactSupport_of_eq_zero_imp (hfc.iteratedFDeriv (𝕜 := ℝ) j) fun x hx => by simp [u, hx]
  set g' := fun t => ‖rescaledMollifier ρ n t‖ with hg'_def
  have hg' : Continuous g' := hg.continuous.norm
  have hg'c : HasCompactSupport g' := hasCompactSupport_of_eq_zero_imp hgc fun x hx => by simp [g', hx]
  have hci : Integrable fun x => (‖L‖ * (g' ⋆[mul ℝ ℝ, volume] u) x) ^ 2 :=
    integrable_of_continuous_of_hasCompactSupport ((continuous_const.mul (continuous_convolution g' u hg' hg'c hu)).pow 2)
      (hasCompactSupport_of_eq_zero_imp (hasCompactSupport_convolution g' u hg'c huc) fun x hx => by simp [hx])
  calc ∫ x, ‖iteratedFDeriv ℝ j (rescaledMollifier ρ n ⋆[L, volume] f) x‖ ^ 2
      ≤ ∫ x, (‖L‖ * (g' ⋆[mul ℝ ℝ, volume] u) x) ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hci
          (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
            (norm_iteratedFDeriv_convolution_le_right _ hg.continuous hgc j L f hf hfc x) 2)
    _ = ‖L‖ ^ 2 * ∫ x, ((g' ⋆[mul ℝ ℝ, volume] u) x) ^ 2 := by
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ ≤ ‖L‖ ^ 2 * ((∫ x, g' x) ^ 2 * ∫ x, u x ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_sq_convolution_le g' u hg' hg'c (fun _ => norm_nonneg _) hu huc)
          (by positivity)
    _ = ‖L‖ ^ 2 * ∫ x, ‖iteratedFDeriv ℝ j f x‖ ^ 2 := by
        rw [hg'_def, integral_norm_rescaledMollifier hρ n]; simp [u]

theorem exists_integralJetNormSq_convolve_le_zero (hρ : IsMollifierProfile ρ) (K : Set RealFourSpace) (hK : IsCompact K) (n m : ℕ) :
    ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      integralJetNormSq Set.univ m (convolve (rescaledMollifier ρ n) f) ≤ C * integralJetNormSq K 0 f := by
  set L := (lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
  refine ⟨∑ j ∈ Finset.range (m + 1),
    ‖L‖ ^ 2 * (∫ t, ‖iteratedFDeriv ℝ j (rescaledMollifier ρ n) t‖) ^ 2, fun f hf hs => ?_⟩
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  have hgc := hasCompactSupport_rescaledMollifier hρ n
  have hg := contDiff_rescaledMollifier hρ n
  have hF : ContDiff ℝ ∞ (rescaledMollifier ρ n ⋆[L, volume] f) :=
    hgc.contDiff_convolution_left _ hg hf.continuous.locallyIntegrable
  have hFc : HasCompactSupport (rescaledMollifier ρ n ⋆[L, volume] f) := hgc.convolution _ hfc
  rw [integralJetNormSq_eq_univ_of_tsupport_subset K f hs, convolve_eq_convolution, integralJetNormSq_univ _ hF hFc, integralJetNormSq_univ_zero f hf hfc, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  set u := fun t => ‖f t‖ with hu_def
  have hu : Continuous u := hf.continuous.norm
  have huc : HasCompactSupport u := hasCompactSupport_of_eq_zero_imp hfc fun x hx => by simp [u, hx]
  set g' := fun t => ‖iteratedFDeriv ℝ j (rescaledMollifier ρ n) t‖ with hg'_def
  have hg' : Continuous g' := (hg.continuous_iteratedFDeriv (natCast_le_top j)).norm
  have hg'c : HasCompactSupport g' := hasCompactSupport_of_eq_zero_imp (hgc.iteratedFDeriv (𝕜 := ℝ) j) fun x hx => by simp [g', hx]
  have hci : Integrable fun x => (‖L‖ * (g' ⋆[mul ℝ ℝ, volume] u) x) ^ 2 :=
    integrable_of_continuous_of_hasCompactSupport ((continuous_const.mul (continuous_convolution g' u hg' hg'c hu)).pow 2)
      (hasCompactSupport_of_eq_zero_imp (hasCompactSupport_convolution g' u hg'c huc) fun x hx => by simp [hx])
  calc ∫ x, ‖iteratedFDeriv ℝ j (rescaledMollifier ρ n ⋆[L, volume] f) x‖ ^ 2
      ≤ ∫ x, (‖L‖ * (g' ⋆[mul ℝ ℝ, volume] u) x) ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hci
          (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
            (norm_iteratedFDeriv_convolution_le_left f hf.continuous j L _ hg hgc x) 2)
    _ = ‖L‖ ^ 2 * ∫ x, ((g' ⋆[mul ℝ ℝ, volume] u) x) ^ 2 := by
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ ≤ ‖L‖ ^ 2 * ((∫ x, g' x) ^ 2 * ∫ x, u x ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_sq_convolution_le g' u hg' hg'c (fun _ => norm_nonneg _) hu huc)
          (by positivity)
    _ = ‖L‖ ^ 2 * (∫ t, ‖iteratedFDeriv ℝ j (rescaledMollifier ρ n) t‖) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
        simp only [g', u]; ring

end
end MonopoleEquations.MollifierConvolution
