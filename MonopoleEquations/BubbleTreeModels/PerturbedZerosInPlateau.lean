import MonopoleEquations.BubbleTreeModels.CriticalValuesMeasureZero
import MonopoleEquations.BubbleTreeModels.SliceProductCharts
open scoped ContDiff Topology
open Metric Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy
namespace ChartBumpFamily

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {O : Set Y} (D : ChartBumpFamily K O) (a : ℝ)

theorem perturbation_eq_zero_of_not_mem_tsupport (w : Fin D.card → StandardInnerSpace r) (j : K.chartIndexType) (y : Y) (hy : y ∉ ⋃ b, tsupport (D.bump b)) :
    D.perturbation w j y = 0 :=
  Finset.sum_eq_zero fun b _ => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (mem_iUnion.2 ⟨b, h⟩)), zero_smul,
      ContinuousLinearMap.zero_apply]

theorem exists_pos_le_norm_localSection_off_plateau (hB : ChartIndependentSignAndContinuity) (hZP : K.sliceZeros a ⊆ ⋃ b, D.plateau b) :
    ∃ η > 0, ∀ y, K.time y = a → y ∈ ⋃ b, tsupport (D.bump b) → y ∉ ⋃ b, D.plateau b →
      η ≤ ‖K.localSection (K.chartIndexAt y) y‖ := by
  set D0 := (⋃ b, tsupport (D.bump b)) ∩ ({y | K.time y = a} \ ⋃ b, D.plateau b)
  have hc : IsCompact D0 := (isCompact_iUnion D.isCompact_tsupport_bump).inter_right
    ((isClosed_eq (hB r Y K).1 continuous_const).sdiff (isOpen_iUnion D.isOpen_plateau))
  rcases D0.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun y h1 h2 h3 => ?_⟩
    have : y ∈ D0 := ⟨h2, h1, h3⟩
    rw [h0] at this; exact this.elim
  · obtain ⟨y1, hy1, hmin⟩ := hc.exists_isMinOn hne (hB r Y K).2.1.continuousOn
    refine ⟨‖K.localSection (K.chartIndexAt y1) y1‖, ?_, fun y h1 h2 h3 => hmin ⟨h2, h1, h3⟩⟩
    refine (norm_nonneg _).lt_of_ne fun h => hy1.2.2 (hZP ⟨hy1.2.1, ?_⟩)
    exact norm_eq_zero.1 h.symm

variable {a}

theorem mem_plateau_of_mem_sliceZeros_perturb (hZP : K.sliceZeros a ⊆ ⋃ b, D.plateau b) {η : ℝ}
    (hη : ∀ y, K.time y = a → y ∈ ⋃ b, tsupport (D.bump b) → y ∉ ⋃ b, D.plateau b → η ≤ ‖K.localSection (K.chartIndexAt y) y‖)
    (w : Fin D.card → StandardInnerSpace r) (hw : ∑ b, ‖w b‖ < η) (y : Y)
    (hy : y ∈ (K.perturb (D.perturbation w) (D.isCompactSupportSection_perturbation w)).sliceZeros a) : y ∈ ⋃ b, D.plateau b := by
  obtain ⟨ht, hs⟩ := hy
  have hs' : K.localSection (K.chartIndexAt y) y + D.perturbation w (K.chartIndexAt y) y = 0 := hs
  by_contra hn
  by_cases hT : y ∈ ⋃ b, tsupport (D.bump b)
  · have h1 := hη y ht hT hn
    have h2 := D.norm_perturbation_le_sum_norm w (K.chartIndexAt y) y (K.exists_mem_chart_source y).choose_spec
    rw [eq_neg_of_add_eq_zero_left hs', norm_neg] at h1
    linarith
  · rw [D.perturbation_eq_zero_of_not_mem_tsupport w _ y hT, add_zero] at hs'
    exact hn (hZP ⟨ht, hs'⟩)

end ChartBumpFamily
end MonopoleEquations.SignedZeroCountHomotopy
