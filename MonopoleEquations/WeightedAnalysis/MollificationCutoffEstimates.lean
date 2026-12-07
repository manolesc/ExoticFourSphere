import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace WeightedMollification

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _
theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  have : (volume : Measure ℂ) {0} = 0 := measure_singleton 0
  exact compl_mem_ae_iff.2 this
section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem isSmoothSupportedIn_of_zeros_subset {K K' : Set ℂ} {h : ℂ → A} {f : ℂ → A'} (hh : IsSmoothSupportedIn K h) (hK : K ⊆ originComplement) (hK' : K ⊆ K')
    (hf : ContDiffOn ℝ ∞ f originComplement) (h0 : ∀ z, h z = 0 → f z = 0) : IsSmoothSupportedIn K' f := by
  have hs : tsupport f ⊆ tsupport h := closure_mono fun z hz hz' => hz (h0 z hz')
  refine ⟨?_, hh.2.1.mono' ((subset_tsupport _).trans hs), hs.trans (hh.2.2.trans hK')⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · exact hf.contDiffAt (isOpen_puncturedPlane.mem_nhds (hK (hh.2.2 (hs hz))))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)
theorem isSmoothSupportedIn_smul {K : Set ℂ} {h : ℂ → ℝ} {g : ℂ → A} (hh : IsSmoothSupportedIn K h) (hK : K ⊆ originComplement)
    (hg : ContDiffOn ℝ ∞ g originComplement) : IsSmoothSupportedIn K fun z => h z • g z :=
  isSmoothSupportedIn_of_zeros_subset hh hK le_rfl (hh.1.contDiffOn.smul hg) fun z hz => by simp [hz]
theorem isSmoothSupportedIn_mul {K : Set ℂ} {h g : ℂ → ℝ} (hh : IsSmoothSupportedIn K h) (hK : K ⊆ originComplement)
    (hg : ContDiffOn ℝ ∞ g originComplement) : IsSmoothSupportedIn K fun z => h z * g z := isSmoothSupportedIn_smul hh hK hg
theorem isSmoothSupportedIn_add {K : Set ℂ} {f g : ℂ → A} (hf : IsSmoothSupportedIn K f) (hg : IsSmoothSupportedIn K g) : IsSmoothSupportedIn K (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩
theorem isSmoothSupportedIn_fderiv {K : Set ℂ} {f : ℂ → A} (hf : IsSmoothSupportedIn K f) (v : ℂ) : IsSmoothSupportedIn K fun z => fderiv ℝ f z v :=
  ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hf.2.1.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans hf.2.2⟩
theorem eq_zero_of_isSmoothSupportedIn_of_not_mem {K : Set ℂ} {f : ℂ → A} (hf : IsSmoothSupportedIn K f) {z : ℂ} (hz : z ∉ K) : f z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)

theorem isRapidlyDecaying_of_zeros_subset [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {K : Set ℂ} {h : ℂ → A} {f : ℂ → A'} (hh : IsSmoothSupportedIn K h) (hK : K ⊆ originComplement)
    (hf : ContDiffOn ℝ ∞ f originComplement) (h0 : ∀ z, h z = 0 → f z = 0) : IsRapidlyDecaying f := by
  have hr : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
  obtain ⟨R, hR⟩ := IsCompact.bddAbove_image hh.2.1.isCompact
    (hr.contDiffOn.continuousOn.mono (hh.2.2.trans hK))
  refine ((Fact.out : ScaledDerivBoundedCalculus) A' A' A').2.2.2.2.2.2.2.1 f R hf fun z _ hz => h0 z ?_
  exact image_eq_zero_of_notMem_tsupport fun h => absurd (hR ⟨z, h, rfl⟩) (not_le.2 hz)
theorem isRapidlyDecaying_of_isSmoothSupportedIn [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {K : Set ℂ} {f : ℂ → A} (hh : IsSmoothSupportedIn K f) (hK : K ⊆ originComplement) : IsRapidlyDecaying f :=
  isRapidlyDecaying_of_zeros_subset hh hK hh.1.contDiffOn fun _ h => h
theorem integrable_weightedNormIntegrand [Fact ScaledDerivBoundedCalculus] {f : ℂ → A} (hf : IsRapidlyDecaying f) (p : ℝ) (k : ℕ) : Integrable (weightedNormIntegrand p k f) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 (-2 - p) f (hf _)).2.2.2.2 p k (by linarith)
theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem scaledJetNormSq_mono {i k : ℕ} (h : i ≤ k) (f : ℂ → A) (z : ℂ) : scaledJetNormSq i f z ≤ scaledJetNormSq k f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by simp [scaledJetNormSq]
theorem scaledJetNormSq_congr {f g : ℂ → A} (h : Set.EqOn f g originComplement) (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) : scaledJetNormSq k f z = scaledJetNormSq k g z := by
  have : f =ᶠ[𝓝 z] g := eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) h
  unfold scaledJetNormSq
  exact Finset.sum_congr rfl fun j _ => by rw [(this.iteratedFDeriv ℝ j).eq_of_nhds]
theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem weightedNormIntegrand_nonneg [Fact ScaleFunctionsProperties] (p : ℝ) (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z := by
  have := slowWeight_pos z
  have := scaledJetNormSq_nonneg k f z
  unfold weightedNormIntegrand; positivity
theorem weightedNormSq_nonneg [Fact ScaleFunctionsProperties] (p : ℝ) (k : ℕ) (f : ℂ → A) : 0 ≤ weightedNormSq p k f := integral_nonneg (weightedNormIntegrand_nonneg p k f)
theorem weightedNormSq_congr {f g : ℂ → A} (h : Set.EqOn f g originComplement) (p : ℝ) (k : ℕ) : weightedNormSq p k f = weightedNormSq p k g :=
  integral_congr_ae (ae_mem_puncturedPlane.mono fun z hz => by simp only [weightedNormIntegrand, scaledJetNormSq_congr h k hz])
theorem weightedNormSq_le_add_of_scaledJetNormSq_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {A'' : Type} [NormedAddCommGroup A''] [NormedSpace ℝ A'']
    {f : ℂ → A} {g : ℂ → A'} {g' : ℂ → A''} (hg : IsRapidlyDecaying g) (hg' : IsRapidlyDecaying g') (p : ℝ) {k : ℕ} {C C' : ℝ}
    (h : ∀ z ∈ originComplement, scaledJetNormSq k f z ≤ C * scaledJetNormSq k g z + C' * scaledJetNormSq k g' z) : weightedNormSq p k f ≤ C * weightedNormSq p k g + C' * weightedNormSq p k g' := by
  unfold weightedNormSq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable_weightedNormIntegrand hg p k).const_mul C)
    ((integrable_weightedNormIntegrand hg' p k).const_mul C')]
  refine integral_mono_of_nonneg (Eventually.of_forall (weightedNormIntegrand_nonneg p k f))
    (((integrable_weightedNormIntegrand hg p k).const_mul C).add ((integrable_weightedNormIntegrand hg' p k).const_mul C')) (ae_mem_puncturedPlane.mono fun z hz => ?_)
  have h1 : 0 ≤ slowWeight z ^ (2 * p) / lengthScale z ^ 2 := by have := slowWeight_pos z; positivity
  have h2 := mul_le_mul_of_nonneg_left (h z hz) h1
  simp only [weightedNormIntegrand]
  calc _ = slowWeight z ^ (2 * p) / lengthScale z ^ 2 * scaledJetNormSq k f z := by ring
    _ ≤ _ := h2
    _ = _ := by ring
theorem weightedNormSq_le_of_scaledJetNormSq_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {f : ℂ → A} {g : ℂ → A'} (hg : IsRapidlyDecaying g) (p : ℝ) {k : ℕ} {C : ℝ}
    (h : ∀ z ∈ originComplement, scaledJetNormSq k f z ≤ C * scaledJetNormSq k g z) : weightedNormSq p k f ≤ C * weightedNormSq p k g := by
  simpa using weightedNormSq_le_add_of_scaledJetNormSq_le (C := C) (C' := 0) hg hg p (f := f) (k := k) (by simpa using h)
theorem weightedNormSq_add_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {f g : ℂ → A} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) (p : ℝ) (k : ℕ) :
    weightedNormSq p k (f + g) ≤ 2 * weightedNormSq p k f + 2 * weightedNormSq p k g :=
  weightedNormSq_le_add_of_scaledJetNormSq_le hf hg p fun _ hz => scaledJetNormSq_add_le (hf 0).contDiffOn (hg 0).contDiffOn k hz
theorem exists_scaledJetNormSq_smul_le [Fact ScaledJetCalculus] (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (h : ℂ → ℝ) (g : ℂ → A), ContDiffOn ℝ ∞ h originComplement → ContDiffOn ℝ ∞ g originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => h w • g w) z ≤ C * (scaledJetNormSq k h z * scaledJetNormSq k g z) := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCalculus) ℝ A A k).2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨|C| * (k + 1), by positivity, fun h g hh hg z hz => ?_⟩
  have h1 := hC h g hh hg z hz
  have h2 : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i h z * scaledJetNormSq (k - i) g z ≤ (k + 1) * (scaledJetNormSq k h z * scaledJetNormSq k g z) := by
    have := Finset.sum_le_card_nsmul (Finset.range (k + 1)) (fun i => scaledJetNormSq i h z * scaledJetNormSq (k - i) g z)
      (scaledJetNormSq k h z * scaledJetNormSq k g z) fun i hi => mul_le_mul (scaledJetNormSq_mono (by simp at hi; omega) _ _)
        (scaledJetNormSq_mono (by omega) _ _) (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
    simpa using this
  have h3 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i h z * scaledJetNormSq (k - i) g z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc _ ≤ _ := h1
    _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self C) h3
    _ ≤ |C| * _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = _ := by ring
theorem isSmoothSupportedIn_tsupport_cutoff [Fact CutoffProperties] (n : ℕ) : IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) (exhaustionCutoff n) :=
  ⟨((Fact.out : CutoffProperties).1 n).1, ((Fact.out : CutoffProperties).1 n).2.1, le_rfl⟩
theorem tsupport_cutoff_subset_puncturedPlane [Fact CutoffProperties] (n : ℕ) : tsupport (exhaustionCutoff n) ⊆ originComplement := ((Fact.out : CutoffProperties).1 n).2.2.1
theorem scaledJetNormSq_cutoff_smul_le [Fact ScaledJetCalculus] [Fact CutoffProperties] (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (g : ℂ → A), ContDiffOn ℝ ∞ g originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => exhaustionCutoff n w • g w) z ≤ C * scaledJetNormSq k g z := by
  obtain ⟨C, h0, hC⟩ := exists_scaledJetNormSq_smul_le A k
  obtain ⟨D, hD⟩ := (Fact.out : CutoffProperties).2.1 k
  refine ⟨C * |D|, by positivity, fun n g hg z hz => (hC _ g (isSmoothSupportedIn_tsupport_cutoff n).1.contDiffOn hg z hz).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hD n z hz).1.trans (le_abs_self D))
    (scaledJetNormSq_nonneg _ _ _)) h0
theorem weightedNormSq_cutoff_smul_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] [Fact CutoffProperties] (A : Type) [NormedAddCommGroup A]
    [NormedSpace ℝ A] (p : ℝ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (g : ℂ → A), IsRapidlyDecaying g →
      weightedNormSq p k (fun w => exhaustionCutoff n w • g w) ≤ C * weightedNormSq p k g := by
  obtain ⟨C, h0, hC⟩ := scaledJetNormSq_cutoff_smul_le A k
  exact ⟨C, h0, fun n g hg => weightedNormSq_le_of_scaledJetNormSq_le hg p (hC n g (hg 0).contDiffOn)⟩
end

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
theorem levelNorm_sub_le (s : InnerProductScale S) (k : ℕ) (u v : S) : s.levelNorm k (u - v) ≤ s.levelNorm k u + s.levelNorm k v :=
  norm_sub_le (E := s.Level k) u v
theorem levelNorm_mono (s : InnerProductScale S) {j k : ℕ} (h : j ≤ k) (u : S) : s.levelNorm j u ≤ s.levelNorm k u :=
  Real.sqrt_le_sqrt (monotone_nat_of_le_succ (f := fun k => s.innerForm k u u) (fun k => s.inner_self_le_succ k u) h)
theorem exists_forall_le_const_mul_of_lt_of_ge {ι : Type} (f : ℕ → ι → ℝ) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (k : ℕ)
    (h1 : ∀ n < k, ∃ C, ∀ i, f n i ≤ C * g i) (h2 : ∃ C, ∀ n ≥ k, ∀ i, f n i ≤ C * g i) :
    ∃ C, ∀ n i, f n i ≤ C * g i := by
  induction k with
  | zero => simpa using h2
  | succ k ih =>
    refine ih (fun n hn => h1 n (by omega)) ?_
    obtain ⟨C, hC⟩ := h1 k (by omega)
    obtain ⟨D, hD⟩ := h2
    refine ⟨max C D, fun n hn i => ?_⟩
    rcases hn.eq_or_lt with h | h
    · subst h; exact (hC i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg i))
    · exact (hD n h i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg i))
end

theorem levelNorm_le_of_weightedNormSq_le [Fact ScaleFunctionsProperties] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')}
    (hs : IsStandardScale s) (hs' : IsStandardScale s') (j k : ℕ) (C : ℝ) : ∃ D, ∀ (u : rapidEquivariantSubmodule σ) (v : rapidEquivariantSubmodule σ'),
    weightedNormSq k k v.1 ≤ C * weightedNormSq j j u.1 → s'.levelNorm k v ≤ D * s.levelNorm j u := by
  obtain ⟨C1, h1, hC1⟩ := hs.exists_inner_self_comparable_weightedNormSq j
  obtain ⟨C2, h2, hC2⟩ := hs'.exists_inner_self_comparable_weightedNormSq k
  refine ⟨√(C2 * |C| * C1), fun u v h => ?_⟩
  unfold InnerProductScale.levelNorm
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((hC2 v).1.trans ?_)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) h2.le
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (weightedNormSq_nonneg _ _ _)).trans
    (mul_le_mul_of_nonneg_left (hC1 u).2 (abs_nonneg C))
end WeightedMollification
end MonopoleEquations
