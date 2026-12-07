import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SlowWeightCutoff
open WeightedPuncturedPlane

variable {A A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'']
  [NormedSpace ℝ A'']

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq l f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem slowWeight_neg (z : ℂ) : slowWeight (-z) = slowWeight z := by simp [slowWeight, diskCutoff, norm_neg]
theorem isWeight_slowWeight [Fact ScaleFunctionsProperties] : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) :=
  (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.1
theorem isCompact_setOf_mem_puncturedPlane_slowWeight_le [Fact ScaleFunctionsProperties] (R : ℝ) : IsCompact {z | z ∈ originComplement ∧ slowWeight z ≤ R} :=
  (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.1 R

theorem contDiffOn_slowWeight [Fact ScaleFunctionsProperties] : ContDiffOn ℝ ∞ slowWeight originComplement := isWeight_slowWeight.contDiffOn

theorem scaledJetNormSq_congr_of_eventuallyEq [Fact ScaledJetCalculus] (k : ℕ) {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    scaledJetNormSq k f z = scaledJetNormSq k g z := ((Fact.out : ScaledJetCalculus) A ℝ ℝ k).2.1 f g z h

theorem scaledJetNormSq_congr_of_eqOn [Fact ScaledJetCalculus] (k : ℕ) {f g : ℂ → A} {z : ℂ} (hz : z ∈ originComplement)
    (h : ∀ w ∈ originComplement, f w = g w) : scaledJetNormSq k f z = scaledJetNormSq k g z :=
  scaledJetNormSq_congr_of_eventuallyEq k (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) h)

theorem exists_scaledJetNormSq_bilinear_le [Fact ScaledJetCalculus] (L : ℝ →L[ℝ] A →L[ℝ] A'') (k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (a : ℂ → ℝ) (b : ℂ → A) (Ca Cb : ℝ), ContDiffOn ℝ ∞ a originComplement → ContDiffOn ℝ ∞ b originComplement →
    ∀ z ∈ originComplement, scaledJetNormSq k a z ≤ Ca → scaledJetNormSq k b z ≤ Cb → scaledJetNormSq k (fun w => L (a w) (b w)) z ≤ C * (Ca * Cb) := by
  obtain ⟨C0, hC0⟩ := ((Fact.out : ScaledJetCalculus) ℝ A A'' k).2.2.2.1 L
  refine ⟨|C0| * (k + 1), by positivity, fun a b Ca Cb ha hb z hz hCa hCb => ?_⟩
  have h1 := hC0 a b ha hb z hz
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) b z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  have hS : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) b z ≤
      ∑ _i ∈ Finset.range (k + 1), Ca * Cb := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul ((scaledJetNormSq_mono hi' a z).trans hCa) ((scaledJetNormSq_mono (Nat.sub_le k i) b z).trans hCb)
      (scaledJetNormSq_nonneg _ _ _) ((scaledJetNormSq_nonneg _ _ _).trans hCa)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
  have h2 : C0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) b z ≤
      |C0| * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) b z :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hS0
  have h3 := mul_le_mul_of_nonneg_left hS (abs_nonneg C0)
  push_cast at h3
  nlinarith

def IsSmoothBoundedWithCompactDeriv (g : ℝ → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport (deriv g) ∧ ∃ M, ∀ s, |g s| ≤ M

theorem IsSmoothBoundedWithCompactDeriv.isSmoothBoundedWithCompactDeriv_deriv {g : ℝ → ℝ} (h : IsSmoothBoundedWithCompactDeriv g) : IsSmoothBoundedWithCompactDeriv (deriv g) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.1.deriv, ?_⟩
  obtain ⟨C, hC⟩ := (h.1.continuous_deriv (by simp)).bounded_above_of_compact_support h.2.1
  exact ⟨C, fun s => by simpa [Real.norm_eq_abs] using hC s⟩

end SlowWeightCutoff
end MonopoleEquations
