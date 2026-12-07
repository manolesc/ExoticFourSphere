import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff Nat
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TameFamilyCalculus
open WeightedPuncturedPlane

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem one_le_slowWeight (hW : ScaleFunctionsProperties) (z : ℂ) : 1 ≤ slowWeight z := (hW.2.2.1 z).2.2.1
theorem slowWeight_pos (hW : ScaleFunctionsProperties) (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight hW z)
theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _
theorem slowWeight_rpow_pos (hW : ScaleFunctionsProperties) (z : ℂ) (p : ℝ) : 0 < slowWeight z ^ p := Real.rpow_pos_of_pos (slowWeight_pos hW z) p
theorem slowWeight_rpow_le_rpow_of_le (hW : ScaleFunctionsProperties) (z : ℂ) {p q : ℝ} (h : p ≤ q) : slowWeight z ^ p ≤ slowWeight z ^ q :=
  Real.rpow_le_rpow_of_exponent_le (one_le_slowWeight hW z) h
theorem slowWeight_rpow_two_mul (hW : ScaleFunctionsProperties) (z : ℂ) (p : ℝ) : slowWeight z ^ (2 * p) = (slowWeight z ^ p) ^ 2 := by
  rw [mul_comm, Real.rpow_mul (slowWeight_pos hW z).le, Real.rpow_two]
theorem slowWeight_rpow_two_mul_add (hW : ScaleFunctionsProperties) (z : ℂ) (p q : ℝ) : slowWeight z ^ (2 * (p + q)) = slowWeight z ^ (2 * p) * slowWeight z ^ (2 * q) := by
  rw [mul_add, Real.rpow_add (slowWeight_pos hW z)]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq l f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem sq_scaled_norm_iteratedFDeriv_le_scaledJetNormSq {k j : ℕ} (hj : j ≤ k) (f : ℂ → A) (z : ℂ) :
    (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ scaledJetNormSq k f z :=
  Finset.single_le_sum (f := fun j => (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))

theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem scaledJetNormSq_congr_of_eventuallyEq (hJ : ScaledJetCalculus) (k : ℕ) {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    scaledJetNormSq k f z = scaledJetNormSq k g z := (hJ A A A k).2.1 f g z h

theorem scaledJetNormSq_congr_of_eqOn (hJ : ScaledJetCalculus) (k : ℕ) {f g : ℂ → A} (h : EqOn f g originComplement) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k f z = scaledJetNormSq k g z := scaledJetNormSq_congr_of_eventuallyEq hJ k (h.eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz))

theorem continuousOn_scaledJetNormSq (hJ : ScaledJetCalculus) (k : ℕ) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) :
    ContinuousOn (scaledJetNormSq k f) originComplement := ((hJ A A A k).1 f hf).1

theorem scaledJetNormSq_const (k : ℕ) (c : A) (z : ℂ) : scaledJetNormSq k (fun _ : ℂ => c) z = ‖c‖ ^ 2 := by
  unfold scaledJetNormSq
  rw [Finset.sum_range_succ']
  simp [iteratedFDeriv_const_of_ne]

theorem exists_nonneg_const_of_exists_le_mul {g w : ℂ → ℝ} (hw : ∀ z, 0 ≤ w z) (h : ∃ C, ∀ z ∈ originComplement, g z ≤ C * w z) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, g z ≤ C * w z := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun z hz =>
    (hC z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw z))⟩

theorem exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded (hW : ScaleFunctionsProperties) {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, scaledJetNormSq k f z ≤ C * slowWeight z ^ (2 * p) :=
  exists_nonneg_const_of_exists_le_mul (fun z => (slowWeight_rpow_pos hW z _).le) (hf.scaledJetNormSq_le k)

theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : -z ∈ originComplement := by
  simpa [originComplement] using hz

theorem isScaledDerivBounded_const (c : A) : IsScaledDerivBounded 0 fun _ : ℂ => c :=
  ⟨contDiffOn_const, fun k => ⟨‖c‖ ^ 2, fun z _ => by simp [scaledJetNormSq_const]⟩⟩

theorem isScaledDerivBounded_mono (hW : ScaleFunctionsProperties) {p q : ℝ} {f : ℂ → A} (hpq : p ≤ q) (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded q f :=
  ⟨hf.contDiffOn, fun k => by
    obtain ⟨C, hC0, hC⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf k
    exact ⟨C, fun z hz => (hC z hz).trans
      (mul_le_mul_of_nonneg_left (slowWeight_rpow_le_rpow_of_le hW z (by linarith)) hC0)⟩⟩

theorem isScaledDerivBounded_congr (hJ : ScaledJetCalculus) {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ⟨hf.contDiffOn.congr fun z hz => (h hz).symm, fun k => by
    obtain ⟨C, hC⟩ := hf.scaledJetNormSq_le k
    exact ⟨C, fun z hz => by rw [← scaledJetNormSq_congr_of_eqOn hJ k h hz]; exact hC z hz⟩⟩

theorem isScaledDerivBounded_comp_neg (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => f (-z) :=
  ⟨hf.contDiffOn.comp contDiff_neg.contDiffOn fun z hz => neg_mem_puncturedPlane hz, fun k => by
    obtain ⟨C, hC⟩ := hf.scaledJetNormSq_le k
    refine ⟨C, fun z hz => ?_⟩
    rw [(hJ A A A k).2.2.1 f z, ← (hW.2.2.1 z).2.2.2.2.2.1]
    exact hC _ (neg_mem_puncturedPlane hz)⟩

theorem exists_norm_le_mul_slowWeight_rpow (hW : ScaleFunctionsProperties) {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    ∃ C, ∀ z ∈ originComplement, ‖f z‖ ≤ C * slowWeight z ^ p := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf 0
  refine ⟨√C, fun z hz => ?_⟩
  have h1 := hC z hz
  rw [scaledJetNormSq_zero, slowWeight_rpow_two_mul hW z] at h1
  have h2 : ‖f z‖ ^ 2 ≤ (√C * slowWeight z ^ p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (slowWeight_rpow_pos hW z p).le)
    two_ne_zero).1 h2

theorem isScaledDerivBounded_lengthScale_smul_fderiv (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => lengthScale z • fderiv ℝ f z := by
  have hell : IsWeight lengthScale := hW.2.2.2.2.2.1
  refine ⟨hell.contDiffOn.smul (hf.contDiffOn.fderiv_of_isOpen isOpen_puncturedPlane (by simp)), fun k => ?_⟩
  obtain ⟨C0, hC0⟩ := (hJ A A A k).2.2.2.2.2.1
  obtain ⟨C, hC, hCf⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf (k + 1)
  refine ⟨max C0 0 * C, fun z hz => ?_⟩
  have h1 := (hC0 f hf.contDiffOn z hz).1
  calc _ ≤ C0 * scaledJetNormSq (k + 1) f z := h1
    _ ≤ max C0 0 * scaledJetNormSq (k + 1) f z := mul_le_mul_of_nonneg_right (le_max_left _ _) (scaledJetNormSq_nonneg _ _ _)
    _ ≤ max C0 0 * (C * slowWeight z ^ (2 * p)) := mul_le_mul_of_nonneg_left (hCf z hz) (le_max_right _ _)
    _ = _ := by ring

theorem isScaledDerivBounded_slowWeight_rpow_smul (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : WeightClassProperties) {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) :
    IsScaledDerivBounded (q + p) fun z => slowWeight z ^ q • f z := by
  have hrho : IsWeight slowWeight := hW.2.2.2.2.2.2.1
  have hm : IsWeight fun z => slowWeight z ^ q := hT.2.2.1 slowWeight q hrho
  refine ⟨hm.contDiffOn.smul hf.contDiffOn, fun k => ?_⟩
  obtain ⟨C0, hC0⟩ := (hJ A A A k).2.2.2.2.2.2 _ hm
  obtain ⟨C, hC, hCf⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf k
  refine ⟨max C0 0 * C, fun z hz => ?_⟩
  have h1 := (hC0 f hf.contDiffOn z hz).1
  have e : (slowWeight z ^ q) ^ 2 * slowWeight z ^ (2 * p) = slowWeight z ^ (2 * (q + p)) := by
    rw [slowWeight_rpow_two_mul_add hW, slowWeight_rpow_two_mul hW z q]
  calc _ ≤ C0 * (slowWeight z ^ q) ^ 2 * scaledJetNormSq k f z := h1
    _ ≤ max C0 0 * (slowWeight z ^ q) ^ 2 * scaledJetNormSq k f z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (scaledJetNormSq_nonneg _ _ _)
    _ ≤ max C0 0 * (slowWeight z ^ q) ^ 2 * (C * slowWeight z ^ (2 * p)) :=
        mul_le_mul_of_nonneg_left (hCf z hz) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    _ = _ := by rw [← e]; ring

theorem isScaledDerivBounded_continuousLinearMap_apply (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => L (f z) :=
  ⟨L.contDiff.comp_contDiffOn hf.contDiffOn, fun k => by
    obtain ⟨C, hC, hCf⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf k
    exact ⟨‖L‖ ^ 2 * C, fun z hz => ((hJ A A' A' k).2.2.2.2.1 L f hf.contDiffOn z hz).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hCf z hz) (sq_nonneg _))⟩⟩

theorem isScaledDerivBounded_bilinear_apply (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A}
    {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) : IsScaledDerivBounded (p + q) fun z => L (f z) (g z) :=
  ⟨(L.contDiff.comp_contDiffOn hf.contDiffOn).clm_apply hg.contDiffOn, fun k => by
    obtain ⟨C0, hC0⟩ := (hJ A A' A'' k).2.2.2.1 L
    obtain ⟨C, hC, hCf⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf k
    obtain ⟨D, hD, hDg⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hg k
    refine ⟨max C0 0 * ((k + 1) * (C * D)), fun z hz => ?_⟩
    have hs : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z ≤
        (k + 1) * ((C * slowWeight z ^ (2 * p)) * (D * slowWeight z ^ (2 * q))) := by
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), (C * slowWeight z ^ (2 * p)) * (D * slowWeight z ^ (2 * q)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul ((scaledJetNormSq_mono (by simp at hi; omega) f z).trans (hCf z hz))
              ((scaledJetNormSq_mono (by omega) g z).trans (hDg z hz)) (scaledJetNormSq_nonneg _ _ _)
              (mul_nonneg hC (slowWeight_rpow_pos hW z _).le)
        _ = _ := by simp
    calc _ ≤ C0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z := hC0 f g hf.contDiffOn hg.contDiffOn z hz
      _ ≤ max C0 0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))
      _ ≤ max C0 0 * ((k + 1) * ((C * slowWeight z ^ (2 * p)) * (D * slowWeight z ^ (2 * q)))) :=
          mul_le_mul_of_nonneg_left hs (le_max_right _ _)
      _ = _ := by rw [slowWeight_rpow_two_mul_add hW]; ring⟩

theorem isScaledDerivBounded_prodMk (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f)
    (hg : IsScaledDerivBounded p g) : IsScaledDerivBounded p fun z => (f z, g z) := by
  have e : (fun z => (f z, g z)) = (fun z => ContinuousLinearMap.inl ℝ A A' (f z)) +
      (fun z => ContinuousLinearMap.inr ℝ A A' (g z)) := by
    funext z; simp
  rw [e]
  exact (isScaledDerivBounded_continuousLinearMap_apply hW hJ _ hf).add (isScaledDerivBounded_continuousLinearMap_apply hW hJ _ hg)

end TameFamilyCalculus
end MonopoleEquations
