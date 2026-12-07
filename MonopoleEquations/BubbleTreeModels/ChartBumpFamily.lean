import MonopoleEquations.BubbleTreeModels.SliceDegree
import MonopoleEquations.BubbleTreeModels.EmbeddingIntoTrivialBundle
import MonopoleEquations.BubbleTreeModels.SmoothBumpOfNhds
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy

variable {r : ℕ} {Y : Type} [TopologicalSpace Y]

structure ChartBumpFamily (K : FibredBundleSection r Y) (O : Set Y) where
  card : ℕ
  chartIndex : Fin card → K.chartIndexType
  bump : Fin card → Y → ℝ
  plateau : Fin card → Set Y
  isSmoothFamily_bump : ∀ b, K.IsSmoothFamily (fun _ => bump b)
  bump_nonneg : ∀ b z, 0 ≤ bump b z
  bump_le_one : ∀ b z, bump b z ≤ 1
  isCompact_tsupport_bump : ∀ b, IsCompact (tsupport (bump b))
  tsupport_bump_subset_chart_source : ∀ b, tsupport (bump b) ⊆ (K.chart (chartIndex b)).source
  tsupport_bump_subset : ∀ b, tsupport (bump b) ⊆ O
  isOpen_plateau : ∀ b, IsOpen (plateau b)
  plateau_subset_chart_source : ∀ b, plateau b ⊆ (K.chart (chartIndex b)).source
  bump_eq_one_of_mem_plateau : ∀ b, ∀ z ∈ plateau b, bump b z = 1

theorem exists_chartBumpFamily_cover [T2Space Y] (K : FibredBundleSection r Y) (Z O : Set Y) (hZ : IsCompact Z) (hO : IsOpen O)
    (hZO : Z ⊆ O) : ∃ D : ChartBumpFamily K O, Z ⊆ ⋃ b, D.plateau b := by
  have key : ∀ z, ∃ (ψ : Y → ℝ) (V : Set Y), IsOpen V ∧ (z ∈ O → z ∈ V) ∧ (∀ w ∈ V, ψ w = 1) ∧
      (∀ w, 0 ≤ ψ w ∧ ψ w ≤ 1) ∧ IsCompact (tsupport ψ) ∧
      tsupport ψ ⊆ (K.chart (K.chartIndexAt z)).source ∩ O ∧ K.IsSmoothFamily (fun _ => ψ) := by
    intro z
    by_cases hz : z ∈ O
    · obtain ⟨ψ, V, h1, h2, h3, h4, h5, h6, h7⟩ := SmoothBumpPartition.exists_smooth_bump_of_mem_nhds K z
        ((K.chart (K.chartIndexAt z)).source ∩ O)
        (inter_mem ((K.chart _).open_source.mem_nhds (K.exists_mem_chart_source z).choose_spec) (hO.mem_nhds hz))
      exact ⟨ψ, V, h1, fun _ => h2, h3, h4, h5, h6, h7⟩
    · refine ⟨0, ∅, isOpen_empty, fun h => absurd h hz, by simp, by simp, by simp, by simp,
        fun _ => contDiffOn_const⟩
  choose ψ V hV using key
  obtain ⟨t, -, ht⟩ := hZ.elim_nhds_subcover (fun z => V z ∩ (K.chart (K.chartIndexAt z)).source)
    (fun z hz => inter_mem ((hV z).1.mem_nhds ((hV z).2.1 (hZO hz)))
      ((K.chart _).open_source.mem_nhds (K.exists_mem_chart_source z).choose_spec))
  let e := t.equivFin.symm
  refine ⟨{ card := t.card
            chartIndex := fun b => K.chartIndexAt (e b).1
            bump := fun b => ψ (e b).1
            plateau := fun b => V (e b).1 ∩ (K.chart (K.chartIndexAt (e b).1)).source
            isSmoothFamily_bump := fun b => (hV _).2.2.2.2.2.2
            bump_nonneg := fun b z => ((hV _).2.2.2.1 z).1
            bump_le_one := fun b z => ((hV _).2.2.2.1 z).2
            isCompact_tsupport_bump := fun b => (hV _).2.2.2.2.1
            tsupport_bump_subset_chart_source := fun b => (hV _).2.2.2.2.2.1.trans inter_subset_left
            tsupport_bump_subset := fun b => (hV _).2.2.2.2.2.1.trans inter_subset_right
            isOpen_plateau := fun b => (hV _).1.inter (K.chart _).open_source
            plateau_subset_chart_source := fun b => inter_subset_right
            bump_eq_one_of_mem_plateau := fun b z hz => (hV _).2.2.1 z hz.1 }, fun z hz => ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
  refine mem_iUnion.2 ⟨e.symm ⟨x, hx⟩, ?_⟩
  simpa using hzx

namespace ChartBumpFamily
variable {K : FibredBundleSection r Y} {O : Set Y} (D : ChartBumpFamily K O)

def perturbation (w : Fin D.card → StandardInnerSpace r) (j : K.chartIndexType) (y : Y) : StandardInnerSpace r :=
  ∑ b, (D.bump b y • K.transition j (D.chartIndex b) y) (w b)

theorem isCompactSupportSection_perturbation (w : Fin D.card → StandardInnerSpace r) : K.IsCompactSupportSection (D.perturbation w) where
  isSmoothFamily j := (ContDiffOn.sum (s := Finset.univ) (f := fun b x =>
      (D.bump b ((K.chart j).symm x) • K.transition j (D.chartIndex b) ((K.chart j).symm x)) (w b)) fun b _ => (ChartDeterminantStabilization.contDiffOn_smul_comp_chart_symm K (D.bump b) (D.isSmoothFamily_bump b) j (D.chartIndex b) (D.tsupport_bump_subset_chart_source b) _
    (ChartDeterminantStabilization.contDiffOn_transition_comp_chart_symm K j (D.chartIndex b))).clm_apply contDiffOn_const).congr fun x _ => by
      simp [perturbation]
  eq_transition_apply i j y hy := by
    simp only [perturbation, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : D.bump b y = 0
    · simp [h]
    · have hb : y ∈ (K.chart (D.chartIndex b)).source := D.tsupport_bump_subset_chart_source b (subset_tsupport _ h)
      simp only [ContinuousLinearMap.smul_apply, map_smul]
      rw [show K.transition i j y (K.transition j (D.chartIndex b) y (w b)) = (K.transition i j y * K.transition j (D.chartIndex b) y) (w b) from rfl,
        K.transition_mul_transition i j (D.chartIndex b) y ⟨hy, hb⟩]
  exists_isCompact_forall_eq_zero := ⟨⋃ b, tsupport (D.bump b), isCompact_iUnion D.isCompact_tsupport_bump, fun i y _ hy =>
    Finset.sum_eq_zero fun b _ => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (mem_iUnion.2 ⟨b, h⟩)), zero_smul,
        ContinuousLinearMap.zero_apply]⟩

theorem norm_perturbation_le_sum_norm (w : Fin D.card → StandardInnerSpace r) (j : K.chartIndexType) (y : Y) (hy : y ∈ (K.chart j).source) :
    ‖D.perturbation w j y‖ ≤ ∑ b, ‖w b‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  by_cases h : D.bump b y = 0
  · simp [h]
  · have hb := D.tsupport_bump_subset_chart_source b (subset_tsupport _ h)
    rw [ContinuousLinearMap.smul_apply, norm_smul,
      ContinuousLinearMap.norm_map_of_mem_unitary (K.transition_mem_unitary j (D.chartIndex b) y ⟨hy, hb⟩),
      Real.norm_eq_abs, abs_of_nonneg (D.bump_nonneg b y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.bump_le_one b y)

theorem perturbation_eq_zero_of_not_mem (w : Fin D.card → StandardInnerSpace r) (j : K.chartIndexType) (y : Y) (hy : y ∉ O) : D.perturbation w j y = 0 :=
  Finset.sum_eq_zero fun b _ => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (D.tsupport_bump_subset b h)), zero_smul,
      ContinuousLinearMap.zero_apply]

theorem perturbation_add (w w' : Fin D.card → StandardInnerSpace r) (j : K.chartIndexType) (y : Y) :
    D.perturbation (w + w') j y = D.perturbation w j y + D.perturbation w' j y := by
  simp [perturbation, map_add, Finset.sum_add_distrib]

theorem perturbation_single (b : Fin D.card) (v : StandardInnerSpace r) (j : K.chartIndexType) (y : Y) :
    D.perturbation (Pi.single b v) j y = (D.bump b y • K.transition j (D.chartIndex b) y) v := by
  rw [perturbation, Finset.sum_eq_single b (fun c _ hc => by simp [Pi.single_apply, hc]) (by simp)]
  simp

theorem eq_update_zero_add_single (w : Fin D.card → StandardInnerSpace r) (b : Fin D.card) :
    w = Function.update w b 0 + Pi.single b (w b) := by
  funext c
  by_cases h : c = b
  · subst h; simp
  · simp [Function.update_of_ne h, h]

end ChartBumpFamily
end MonopoleEquations.SignedZeroCountHomotopy
