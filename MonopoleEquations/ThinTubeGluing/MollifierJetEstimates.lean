import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatCompactJetEmbedding
import MonopoleEquations.SectionSpacesAndFibreAlgebras.InteriorEllipticEstimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompactSupportEllipticEstimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierConvolutionEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FirstOrderCommutatorEstimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DerivCommutatorL2Estimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothFunctionsCompleteness
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatPointwiseJetBound
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetIntegralClosability
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace MollifierEllipticRegularity
open JetNormCompactness

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integralJetNormSq_add_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {f g : RealFourSpace → W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : integralJetNormSq K k (f + g) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g :=
  ((localJetEstimates_holds W W W K univ k hK isOpen_univ (subset_univ _)).2.2.2.2 f g hf.contDiffOn
    hg.contDiffOn).2.2.1

omit [FiniteDimensional ℝ W] in
theorem jetNormSq_neg (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : jetNormSq k (-f) x = jetNormSq k f x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_neg_apply, norm_neg]

omit [FiniteDimensional ℝ W] in
theorem integralJetNormSq_neg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → W) : integralJetNormSq K k (-f) = integralJetNormSq K k f := by
  unfold integralJetNormSq; simp only [jetNormSq_neg]

omit [FiniteDimensional ℝ W] in
theorem integralJetNormSq_sub_comm (K : Set RealFourSpace) (k : ℕ) (f g : RealFourSpace → W) : integralJetNormSq K k (f - g) = integralJetNormSq K k (g - f) := by
  rw [← integralJetNormSq_neg, neg_sub]

theorem integralJetNormSq_sub_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {f g : RealFourSpace → W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : integralJetNormSq K k (f - g) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g := by
  have := integralJetNormSq_add_le hK k hf hg.neg
  rw [show (fun x => -g x) = -g from rfl, integralJetNormSq_neg, ← sub_eq_add_neg] at this
  exact this

theorem integralJetNormSq_sub_le_sub_add_sub {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {f g h : RealFourSpace → W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    integralJetNormSq K k (f - h) ≤ 2 * integralJetNormSq K k (f - g) + 2 * integralJetNormSq K k (g - h) := by
  have := integralJetNormSq_add_le hK k (f := f - g) (g := g - h) (hf.sub hg) (hg.sub hh)
  rwa [sub_add_sub_cancel] at this

omit [FiniteDimensional ℝ W] in
theorem integralJetNormSq_congr {K : Set RealFourSpace} (hK : IsCompact K) {k : ℕ} {f g : RealFourSpace → W}
    (h : ∀ x ∈ K, f =ᶠ[𝓝 x] g) : integralJetNormSq K k f = integralJetNormSq K k g := FirstOrderOperatorEstimate.integralJetNormSq_congr hK h

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem integralJetNormSq_le_of_jetNormSq_le {K : Set RealFourSpace} (hK : IsCompact K) {k l : ℕ} {f : RealFourSpace → W} {g : RealFourSpace → W'} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ x ∈ K, jetNormSq k g x ≤ C * jetNormSq l f x) :
    integralJetNormSq K k g ≤ max C 0 * integralJetNormSq K l f := by
  refine FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul ?_ (integralJetNormSq_nonneg _ _ _)
  unfold integralJetNormSq
  rw [← integral_const_mul]
  exact FirstOrderOperatorEstimate.setIntegral_mono_of_nonneg hK (fun x _ => jetNormSq_nonneg _ _ _)
    ((FirstOrderOperatorEstimate.integrableOn_jetNormSq hK hf l).const_mul C) h

theorem exists_integralJetNormSq_clm_apply_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {c : RealFourSpace → W →L[ℝ] W'} (hc : ContDiff ℝ ∞ c) :
    ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → integralJetNormSq K k (fun y => c y (f y)) ≤ C * integralJetNormSq K k f := by
  obtain ⟨C, hC⟩ := (localJetEstimates_holds W W' W K univ k hK isOpen_univ (subset_univ _)).1 c hc.contDiffOn
  exact ⟨_, le_max_right C 0, fun f hf => integralJetNormSq_le_of_jetNormSq_le hK hf (hC f hf.contDiffOn)⟩

theorem exists_integralJetNormSq_smul_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {c : RealFourSpace → ℝ} (hc : ContDiff ℝ ∞ c) :
    ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → integralJetNormSq K k (fun y => c y • f y) ≤ C * integralJetNormSq K k f :=
  exists_integralJetNormSq_clm_apply_le hK k (c := fun y => c y • ContinuousLinearMap.id ℝ W) (hc.smul contDiff_const)

theorem exists_integralJetNormSq_firstOrderOp_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → integralJetNormSq K k (firstOrderOp a b f) ≤ C * integralJetNormSq K (k + 1) f := by
  obtain ⟨C, hC⟩ := (localJetEstimates_holds W W' W K univ k hK isOpen_univ (subset_univ _)).2.1 a b
    ha.contDiffOn hb.contDiffOn
  exact ⟨_, le_max_right C 0, fun f hf => integralJetNormSq_le_of_jetNormSq_le hK hf (hC f hf.contDiffOn)⟩

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem contDiff_firstOrderOp {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (firstOrderOp a b f) :=
  (ha.clm_apply (hf.fderiv_right FirstOrderOperatorEstimate.infty_add_one_le)).add (hb.clm_apply hf)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem firstOrderOp_sub (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') {f g : RealFourSpace → W}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : firstOrderOp a b (f - g) = firstOrderOp a b f - firstOrderOp a b g := by
  funext x
  simp only [firstOrderOp, Pi.sub_apply]
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [map_sub]; abel

structure IsSmoothSupportedIn (K : Set RealFourSpace) (u : RealFourSpace → W) : Prop where
  contDiff : ContDiff ℝ ∞ u
  tsupport_subset : tsupport u ⊆ K

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem tsupport_subset_of_eq_zero {u : RealFourSpace → W} {A : Type} [Zero A] {v : RealFourSpace → A}
    (h : ∀ x ∉ tsupport v, u x = 0) : tsupport u ⊆ tsupport v :=
  closure_minimal (fun x hx => by by_contra h'; exact hx (h x h')) (isClosed_tsupport _)

omit [FiniteDimensional ℝ W] in
theorem IsSmoothSupportedIn.add {K : Set RealFourSpace} {u v : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (hv : IsSmoothSupportedIn K v) : IsSmoothSupportedIn K (u + v) :=
  ⟨hu.contDiff.add hv.contDiff, (tsupport_add u v).trans (union_subset hu.tsupport_subset hv.tsupport_subset)⟩

omit [FiniteDimensional ℝ W] in
theorem IsSmoothSupportedIn.sub {K : Set RealFourSpace} {u v : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (hv : IsSmoothSupportedIn K v) : IsSmoothSupportedIn K (u - v) :=
  ⟨hu.contDiff.sub hv.contDiff, (tsupport_sub u v).trans (union_subset hu.tsupport_subset hv.tsupport_subset)⟩

omit [FiniteDimensional ℝ W] in
theorem IsSmoothSupportedIn.mono {K L : Set RealFourSpace} {u : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (h : K ⊆ L) : IsSmoothSupportedIn L u := ⟨hu.contDiff, hu.tsupport_subset.trans h⟩

omit [FiniteDimensional ℝ W] in
theorem IsSmoothSupportedIn.integralJetNormSq_eq_univ {K : Set RealFourSpace} {u : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (k : ℕ) : integralJetNormSq K k u = integralJetNormSq univ k u :=
  (integralJetNormSq_univ_eq_of_tsupport_subset hu.tsupport_subset k).symm

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem IsSmoothSupportedIn.isSmoothSupportedIn_firstOrderOp {K : Set RealFourSpace} {u : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : IsSmoothSupportedIn K (firstOrderOp a b u) := by
  refine ⟨contDiff_firstOrderOp ha hb hu.contDiff, (tsupport_subset_of_eq_zero fun x hx => ?_).trans hu.tsupport_subset⟩
  have h1 : fderiv ℝ u x = 0 := by
    by_contra h; exact hx (support_fderiv_subset ℝ h)
  simp [MonopoleEquations.firstOrderOp, h1, image_eq_zero_of_notMem_tsupport hx]

omit [FiniteDimensional ℝ W] in
theorem IsSmoothSupportedIn.smul_of_tsupport_subset {K : Set RealFourSpace} {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ K) {u : RealFourSpace → W}
    (hu : ContDiff ℝ ∞ u) : IsSmoothSupportedIn K (fun y => χ y • u y) :=
  ⟨hχ.smul hu, (tsupport_subset_of_eq_zero fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]).trans hs⟩

theorem IsSmoothSupportedIn.integralJetNormSq_add_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {u v : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (hv : IsSmoothSupportedIn K v) :
    integralJetNormSq univ k (u + v) ≤ 2 * integralJetNormSq univ k u + 2 * integralJetNormSq univ k v := by
  rw [← (hu.add hv).integralJetNormSq_eq_univ, ← hu.integralJetNormSq_eq_univ, ← hv.integralJetNormSq_eq_univ]; exact MollifierEllipticRegularity.integralJetNormSq_add_le hK k hu.contDiff hv.contDiff

theorem IsSmoothSupportedIn.integralJetNormSq_sub_le {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) {u v : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (hv : IsSmoothSupportedIn K v) :
    integralJetNormSq univ k (u - v) ≤ 2 * integralJetNormSq univ k u + 2 * integralJetNormSq univ k v := by
  rw [← (hu.sub hv).integralJetNormSq_eq_univ, ← hu.integralJetNormSq_eq_univ, ← hv.integralJetNormSq_eq_univ]; exact MollifierEllipticRegularity.integralJetNormSq_sub_le hK k hu.contDiff hv.contDiff

omit [FiniteDimensional ℝ W] in
theorem IsSmoothSupportedIn.integralJetNormSq_le_integralJetNormSq_univ {K : Set RealFourSpace} (hK : IsCompact K) {u : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) (L : Set RealFourSpace) (k : ℕ) :
    integralJetNormSq L k u ≤ integralJetNormSq univ k u := integralJetNormSq_le_univ hu.contDiff (hasCompactSupport_of_tsupport_subset hK hu.tsupport_subset) L k

abbrev mollify (ρ : RealFourSpace → ℝ) (n : ℕ) (u : RealFourSpace → W) : RealFourSpace → W := convolve (rescaledMollifier ρ n) u

variable {ρ : RealFourSpace → ℝ}

theorem IsSmoothSupportedIn.isSmoothSupportedIn_mollify (hρ : IsMollifierProfile ρ) {K : Set RealFourSpace} (n : ℕ) {u : RealFourSpace → W} (hu : IsSmoothSupportedIn K u) :
    IsSmoothSupportedIn (cthickening 1 K) (mollify ρ n u) :=
  have h := MollifierConvolution.contDiff_convolve_and_tsupport_subset_cthickening hρ K n u hu.contDiff hu.tsupport_subset
  ⟨h.1, tsupport_subset_cthickening_one n h.2⟩

theorem mollify_sub (hρ : IsMollifierProfile ρ) (n : ℕ) {u v : RealFourSpace → W} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    mollify ρ n (u - v) = mollify ρ n u - mollify ρ n v := by
  have hi : ∀ {w : RealFourSpace → W}, ContDiff ℝ ∞ w → ∀ x, Integrable (fun y => rescaledMollifier ρ n (x - y) • w y) := by
    intro w hw x
    refine Continuous.integrable_of_hasCompactSupport
      (((MollifierConvolution.contDiff_rescaledMollifier hρ n).continuous.comp (by fun_prop)).smul hw.continuous) ?_
    exact HasCompactSupport.smul_right
      ((MollifierConvolution.hasCompactSupport_rescaledMollifier hρ n).comp_homeomorph (Homeomorph.subLeft x))
  funext x
  simp only [convolve, Pi.sub_apply, smul_sub]
  exact integral_sub (hi hu x) (hi hv x)

theorem exists_integralJetNormSq_mollify_le (hρ : IsMollifierProfile ρ) {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), IsSmoothSupportedIn K u → integralJetNormSq univ k (mollify ρ n u) ≤ C * integralJetNormSq univ k u := by
  obtain ⟨C, h⟩ := MollifierConvolution.exists_uniform_integralJetNormSq_convolve_le (W := W) hρ K hK k
  exact ⟨_, le_max_right C 0, fun n u hu =>
    FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul (hu.integralJetNormSq_eq_univ k ▸ h n u hu.contDiff hu.tsupport_subset) (integralJetNormSq_nonneg _ _ _)⟩

theorem exists_integralJetNormSq_mollify_le_order_zero (hρ : IsMollifierProfile ρ) {K : Set RealFourSpace} (hK : IsCompact K) (n k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : RealFourSpace → W), IsSmoothSupportedIn K u → integralJetNormSq univ k (mollify ρ n u) ≤ C * integralJetNormSq univ 0 u := by
  obtain ⟨C, h⟩ := MollifierConvolution.exists_integralJetNormSq_convolve_le_zero (W := W) hρ K hK n k
  exact ⟨_, le_max_right C 0, fun u hu =>
    FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul (hu.integralJetNormSq_eq_univ 0 ▸ h u hu.contDiff hu.tsupport_subset) (integralJetNormSq_nonneg _ _ _)⟩

theorem exists_integralJetNormSq_mollify_sub_self_le (hρ : IsMollifierProfile ρ) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), IsSmoothSupportedIn K u →
      integralJetNormSq univ 0 (mollify ρ n u - u) ≤ 1 / ((n : ℝ) + 1) ^ 2 * (C * integralJetNormSq univ 1 u) := by
  obtain ⟨C, h⟩ := MollifierConvolution.integralJetNormSq_convolve_sub_le (W := W) hρ K hK
  refine ⟨_, le_max_right C 0, fun n u hu => (h n u hu.contDiff hu.tsupport_subset).trans ?_⟩
  rw [hu.integralJetNormSq_eq_univ, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  have := integralJetNormSq_nonneg univ 1 u
  gcongr
  exact le_max_left _ _

theorem exists_integralJetNormSq_commutator_mollify_le (hρ : IsMollifierProfile ρ) {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ)
    {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a)
    (ha' : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b) :
    ∃ C, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), IsSmoothSupportedIn K u →
      integralJetNormSq univ k (firstOrderOp a b (mollify ρ n u) - mollify ρ n (firstOrderOp a b u)) ≤ C * integralJetNormSq univ k u := by
  obtain ⟨C, h⟩ := firstOrderCommutatorEstimate_holds W W' ρ K k a b hρ hK ha ha' hb hb'
  exact ⟨_, le_max_right C 0, fun n u hu =>
    FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul (hu.integralJetNormSq_eq_univ k ▸ h n u hu.contDiff hu.tsupport_subset) (integralJetNormSq_nonneg _ _ _)⟩

end MollifierEllipticRegularity
end MonopoleEquations
