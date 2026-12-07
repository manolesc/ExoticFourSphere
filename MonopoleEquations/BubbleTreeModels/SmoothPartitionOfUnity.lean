import MonopoleEquations.BubbleTreeModels.SmoothBumpOfNhds
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothBumpPartition

theorem sum_mul_prod_filter_lt_one_sub {n : ℕ} (φs : Fin n → ℝ) :
    ∑ a, φs a * ∏ b ∈ Finset.univ.filter (· < a), (1 - φs b) = 1 - ∏ b, (1 - φs b) := by
  rw [Finset.prod_one_sub_ordered]; ring

end SmoothBumpPartition

theorem existsSmoothPartitionOfUnity : ExistsSmoothPartitionOfUnity := by
  intro r Y _ _ K C W hC hW
  have hex : ∀ y : C, ∃ (ψ : Y → ℝ) (V : Set Y), IsOpen V ∧ y.1 ∈ V ∧ (∀ z ∈ V, ψ z = 1) ∧
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ W y.1 ∧
      K.IsSmoothFamily (fun _ => ψ) := fun y => SmoothBumpPartition.exists_smooth_bump_of_mem_nhds K y.1 (W y.1) (hW y.1 y.2)
  choose ψ V hVo hyV hψ_eq_one hψ01 hψc hψW hψS using hex
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun y : C => V y) hVo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyV _⟩)
  let e := t.equivFin
  let q : Fin t.card → C := fun a => (e.symm a).1
  let φs : Fin t.card → Y → ℝ := fun a => ψ (q a)
  have hsum : ∀ z, ∑ a, φs a z * ∏ b ∈ Finset.univ.filter (· < a), (1 - φs b z) =
      1 - ∏ b, (1 - φs b z) := fun z => SmoothBumpPartition.sum_mul_prod_filter_lt_one_sub (fun a => φs a z)
  have hprod : ∀ z, 0 ≤ ∏ b, (1 - φs b z) :=
    fun z => Finset.prod_nonneg fun b _ => sub_nonneg.2 (hψ01 _ z).2
  refine ⟨t.card, fun a => (q a).1,
    fun a z => φs a z * ∏ b ∈ Finset.univ.filter (· < a), (1 - φs b z), fun a => ?_, ?_, ?_⟩
  · have hts : tsupport (fun z => φs a z * ∏ b ∈ Finset.univ.filter (· < a), (1 - φs b z)) ⊆
        tsupport (φs a) := tsupport_mul_subset_left
    refine ⟨(q a).2, (hψc (q a)).of_isClosed_subset (isClosed_tsupport _) hts,
      hts.trans (hψW (q a)), fun z => ?_, fun j => ?_⟩
    · exact mul_nonneg (hψ01 _ z).1
        (Finset.prod_nonneg fun b _ => sub_nonneg.2 (hψ01 _ z).2)
    · have h1 := (hψS (q a) j).mul (contDiffOn_prod (t := Finset.univ.filter (· < a))
        fun b _ => (contDiffOn_const (c := (1 : ℝ))).sub (hψS (q b) j))
      exact h1
  · intro z
    rw [hsum z]; linarith [hprod z]
  · have hO : IsOpen (⋃ i ∈ t, V i) := isOpen_biUnion fun i _ => hVo i
    filter_upwards [hO.mem_nhdsSet.2 ht] with z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
    rw [hsum z]
    have hqa : q (e ⟨i, hi⟩) = i := by simp [q]
    have : ∏ b, (1 - φs b z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (e ⟨i, hi⟩)) (by simp only [φs, hqa, hψ_eq_one i z hzi, sub_self])
    rw [this, sub_zero]

instance instFactExistsSmoothPartitionOfUnity : Fact ExistsSmoothPartitionOfUnity := ⟨existsSmoothPartitionOfUnity⟩

end MonopoleEquations
