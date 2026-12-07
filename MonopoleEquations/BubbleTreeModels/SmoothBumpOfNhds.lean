import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothBumpPartition

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y]

theorem exists_smooth_bump_of_mem_nhds (K : FibredBundleSection r Y) (y : Y) (N : Set Y) (hN : N ∈ 𝓝 y) :
    ∃ (ψ : Y → ℝ) (V : Set Y), IsOpen V ∧ y ∈ V ∧ (∀ z ∈ V, ψ z = 1) ∧
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ N ∧
      K.IsSmoothFamily (fun _ => ψ) := by
  set i := K.chartIndexAt y
  have hy : y ∈ (K.chart i).source := (K.exists_mem_chart_source y).choose_spec
  set e := K.chart i with he
  have hSo : IsOpen (e.target ∩ e.symm ⁻¹' interior N) := e.isOpen_inter_preimage_symm isOpen_interior
  have hyS : e y ∈ e.target ∩ e.symm ⁻¹' interior N := by
    refine ⟨e.map_source hy, ?_⟩
    simp only [mem_preimage, e.left_inv hy]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo _ hyS
  set R := ε / 2
  have hR : 0 < R := half_pos hε
  have hcb : closedBall (e y) R ⊆ e.target ∩ e.symm ⁻¹' interior N :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  let f : ContDiffBump (e y) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let ψ : Y → ℝ := e.source.indicator (fun z => f (e z))
  set Kc := e.symm '' closedBall (e y) R with hKc
  have hKcc : IsCompact Kc :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun x hx => (hcb hx).1)
  have hKcN : Kc ⊆ N := by
    rintro _ ⟨x, hx, rfl⟩; exact interior_subset (hcb hx).2
  have hKcs : Kc ⊆ e.source := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_target (hcb hx).1
  have hsupp : ∀ z, z ∉ Kc → ψ z = 0 := by
    intro z hz
    by_cases hzs : z ∈ e.source
    · simp only [ψ, indicator_of_mem hzs]
      by_contra h
      apply hz
      have : e z ∈ Function.support f := h
      rw [f.support_eq] at this
      exact ⟨e z, ball_subset_closedBall this, e.left_inv hzs⟩
    · simp [ψ, indicator_of_notMem hzs]
  have hts : tsupport ψ ⊆ Kc := by
    refine closure_minimal (fun z hz => ?_) hKcc.isClosed
    by_contra h; exact hz (hsupp z h)
  refine ⟨ψ, e.source ∩ e ⁻¹' ball (e y) (R / 2), e.isOpen_inter_preimage isOpen_ball,
    ⟨hy, mem_ball_self (half_pos hR)⟩, ?_, ?_, hKcc.of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans hKcN, ?_⟩
  · rintro z ⟨hzs, hzb⟩
    simp only [ψ, indicator_of_mem hzs]
    exact f.one_of_mem_closedBall (ball_subset_closedBall hzb)
  · intro z
    by_cases hzs : z ∈ e.source
    · simp only [ψ, indicator_of_mem hzs]; exact ⟨f.nonneg, f.le_one⟩
    · simp [ψ, indicator_of_notMem hzs]
  · intro j
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    by_cases hz : (K.chart j).symm x ∈ Kc
    · refine ⟨(K.chart j).target ∩ (K.chart j).symm ⁻¹' e.source,
        (K.chart j).isOpen_inter_preimage_symm e.open_source, ⟨hx, hKcs hz⟩, ?_⟩
      have h1 : ContDiffOn ℝ ∞ (fun x => f ((e ∘ (K.chart j).symm) x))
          ((K.chart j).target ∩ (K.chart j).symm ⁻¹' e.source) :=
        f.contDiff.comp_contDiffOn (K.contDiffOn_chart_trans i j)
      refine (h1.mono inter_subset_right).congr ?_
      rintro w ⟨_, hw2, hw3⟩
      simp only [Function.comp, ψ, indicator_of_mem (show (K.chart j).symm w ∈ e.source from hw3)]
    · refine ⟨(K.chart j).target ∩ (K.chart j).symm ⁻¹' Kcᶜ,
        (K.chart j).isOpen_inter_preimage_symm hKcc.isClosed.isOpen_compl, ⟨hx, hz⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro w ⟨_, _, hw3⟩
      exact hsupp _ hw3

end SmoothBumpPartition
end MonopoleEquations
