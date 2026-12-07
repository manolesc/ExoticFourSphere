import ClassicalDifferentialTopology.ClassicalTopology.Analysis.HalfSpaceReflectionExtension

open Set Function Metric
open scoped Topology ContDiff

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.HalfSpaceExtension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_contDiff_extension_local {m : ℕ} (n : ℕ∞)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ U)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F} (hf : ContDiffOn ℝ n f (U ∩ {y | 0 ≤ y 0})) :
    ∃ V : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → F, ContDiff ℝ n g ∧ EqOn g f (V ∩ {y | 0 ≤ y 0}) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  let χ : ContDiffBump x₀ := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hχsupp : tsupport χ ⊆ U := by rw [χ.tsupport_eq]; exact hεU
  have hχ1 : ∀ y ∈ ball x₀ (ε / 2), χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  let h : EuclideanSpace ℝ (Fin (m + 1)) → F := fun y => χ y • f y
  have hh : ContDiffOn ℝ n h {y | 0 ≤ y 0} := by
    refine contDiffOn_of_locally_contDiffOn fun y _ => ?_
    by_cases hyU : y ∈ U
    · refine ⟨U, hU, hyU, ?_⟩
      rw [inter_comm]
      exact χ.contDiff.contDiffOn.smul hf
    · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport _).isOpen_compl, fun hy => hyU (hχsupp hy), ?_⟩
      refine (contDiffOn_const (c := (0 : F))).congr fun z hz => ?_
      simp only [h, image_eq_zero_of_notMem_tsupport hz.2, zero_smul]
  obtain ⟨g, hg, hgh⟩ := exists_contDiff_extension_modelHalfSpace n h hh
  refine ⟨ball x₀ (ε / 2), isOpen_ball, mem_ball_self (by positivity),
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hεU,
    g, hg, fun y hy => ?_⟩
  rw [hgh hy.2]
  simp only [h, hχ1 y hy.1, one_smul]

theorem exists_contDiff_extension_closedBall {m : ℕ} (n : ℕ∞)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ U)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F} (hf : ContDiffOn ℝ n f (U ∩ {y | 0 ≤ y 0})) :
    ∃ r > (0 : ℝ), closedBall x₀ r ⊆ U ∧
      ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → F, ContDiff ℝ n g ∧
        EqOn g f (closedBall x₀ r ∩ {y | 0 ≤ y 0}) := by
  obtain ⟨V, hV, hx₀V, hVU, g, hg, hgf⟩ := exists_contDiff_extension_local n hU hx₀ hf
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx₀V)
  exact ⟨r, hr, hrV.trans hVU, g, hg, fun y hy => hgf ⟨hrV hy.1, hy.2⟩⟩

end ClassicalDifferentialTopology.ClassicalTopology.HalfSpaceExtension
