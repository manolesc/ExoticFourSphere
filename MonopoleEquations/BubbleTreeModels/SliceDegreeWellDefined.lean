import MonopoleEquations.BubbleTreeModels.SignedZeroCountHomotopyInvariance
import MonopoleEquations.BubbleTreeModels.RegularPerturbation
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCountHomotopy

variable {r : ℕ} {Y : Type} [TopologicalSpace Y]

theorem exists_small_regular_perturbation (hB : ChartIndependentSignAndContinuity) [T2Space Y] (K : FibredBundleSection r Y) (a : ℝ) (hZ : IsCompact (K.sliceZeros a))
    (O : Set Y) (hO : IsOpen O) (hZO : K.sliceZeros a ⊆ O) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ, ∃ h : K.IsCompactSupportSection σ, (K.perturb σ h).IsRegularSlice a ∧
      ∀ i, ∀ y ∈ (K.chart i).source, ‖σ i y‖ ≤ δ ∧ (y ∉ O → σ i y = 0) := by
  obtain ⟨D, hZP⟩ := exists_chartBumpFamily_cover K _ O hZ hO hZO
  obtain ⟨η, hη0, hη⟩ := D.exists_pos_le_norm_localSection_off_plateau a hB hZP
  have hc : 0 < min η δ := lt_min hη0 hδ
  set ε := min η δ / (D.card + 1) with hεdef
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨w, hw, hgood⟩ := D.exists_norm_lt_not_mem_image_criticalSet a hε
  have hmε : (D.card : ℝ) * ε < min η δ := by
    rw [hεdef, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hsum : ∑ b, ‖w b‖ < min η δ := by
    calc ∑ b, ‖w b‖ ≤ ∑ _b : Fin D.card, ‖w‖ := Finset.sum_le_sum fun b _ => norm_le_pi_norm w b
      _ = D.card * ‖w‖ := by simp
      _ ≤ D.card * ε := mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg _)
      _ < min η δ := hmε
  exact ⟨D.perturbation w, D.isCompactSupportSection_perturbation w,
    D.isRegularSlice_perturb hB hZ hZP hη w (hsum.trans_le (min_le_left _ _)) hgood,
    fun i y hy => ⟨(D.norm_perturbation_le_sum_norm w i y hy).trans (hsum.le.trans (min_le_right _ _)), D.perturbation_eq_zero_of_not_mem w i y⟩⟩

theorem isCompactSupportSection_zero (K : FibredBundleSection r Y) : K.IsCompactSupportSection (fun _ _ => 0) :=
  ⟨fun _ => contDiffOn_const.congr fun _ _ => rfl, fun _ _ _ _ => (map_zero _).symm,
    ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩⟩

theorem perturb_zero (K : FibredBundleSection r Y) : K.perturb (fun _ _ => 0) (isCompactSupportSection_zero K) = K := by
  cases K; simp [FibredBundleSection.perturb]

end SignedZeroCountHomotopy

theorem sliceDegreeWellDefined_holds [Fact ChartIndependentSignAndContinuity] [Fact BranchedDegreeInvariance] : SliceDegreeWellDefined := by
  intro r Y _ _ K a
  have hB : ChartIndependentSignAndContinuity := Fact.out
  have hD : BranchedDegreeInvariance := Fact.out
  refine ⟨fun hZ => ?_, fun m n hm hn => SignedZeroCountHomotopy.hasDegree_unique hB hD K a m n hm hn, fun hR => ?_,
    fun hZ O hO hZO δ hδ => SignedZeroCountHomotopy.exists_small_regular_perturbation hB K a hZ O hO hZO δ hδ⟩
  · obtain ⟨σ, h, hR, -⟩ := SignedZeroCountHomotopy.exists_small_regular_perturbation hB K a hZ univ isOpen_univ (subset_univ _) 1 one_pos
    exact ⟨_, hZ, σ, h, hR, rfl⟩
  · refine ⟨hR.1.isCompact, fun _ _ => 0, SignedZeroCountHomotopy.isCompactSupportSection_zero K, ?_, ?_⟩
    · rw [SignedZeroCountHomotopy.perturb_zero]; exact hR
    · rw [SignedZeroCountHomotopy.perturb_zero]

instance instFactThickenedModelDegree [Fact ChartIndependentSignAndContinuity] [Fact BranchedDegreeInvariance] : Fact SliceDegreeWellDefined :=
  ⟨sliceDegreeWellDefined_holds⟩

end MonopoleEquations
