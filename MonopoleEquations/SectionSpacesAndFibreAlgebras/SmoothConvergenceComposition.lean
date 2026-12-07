import MonopoleEquations.BubbleTreeModels.ThickenedRegion
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LevelNormConvergenceBounds
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations.SmoothConvergenceNorms

variable {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']

theorem tendstoSmoothLocally_comp_of_tendsto {F : ℝ × RealFourSpace → W'} {U : Set RealFourSpace} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {ι : Type} {l : Filter ι} {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) : TendstoSmoothLocally l U (fun n y => F (t n, y)) (fun y => F (t₀, y)) := by
  refine ⟨hU, contDiffOn_comp_prodMk hF t₀, fun x hx k => ?_⟩
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hLU : closedBall x (ε0 / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_slice_sub_le_mul_abs hU hF (isCompact_closedBall x (ε0 / 2)) hLU (|t₀| + 1) k
  refine ⟨ε0 / 2, by linarith, fun ε hε => ?_⟩
  have hδ : 0 < min 1 (ε / (M + 1)) := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [Metric.tendsto_nhds.1 ht _ hδ] with n hn
  rw [Real.dist_eq] at hn
  have h1 : |t n - t₀| < 1 := hn.trans_le (min_le_left _ _)
  have h2 : |t n - t₀| < ε / (M + 1) := hn.trans_le (min_le_right _ _)
  have ha := neg_abs_le t₀
  have hb := le_abs_self t₀
  rw [abs_lt] at h1
  have htn : t n ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := ⟨by linarith, by linarith⟩
  have ht0 : t₀ ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := ⟨by linarith, by linarith⟩
  refine ⟨(contDiffOn_comp_prodMk hF (t n)).mono (ball_subset_closedBall.trans hLU), fun j hj y hy => ?_⟩
  calc _ ≤ M * |t n - t₀| := hM _ htn _ ht0 y (ball_subset_closedBall hy) j hj
    _ ≤ M * (ε / (M + 1)) := by gcongr
    _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith

theorem iteratedFDerivTwoDistBoundedOnCompacts_of_dist_le_mul_dist {F : ℝ × RealFourSpace → W'} {U : Set RealFourSpace} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {A : Type} [PseudoMetricSpace A] {D : Set A}
    {t : A → ℝ} {C : NNReal} (hD : Bornology.IsBounded D) (ht : LipschitzOnWith C t D) :
    IteratedFDerivTwoDistBoundedOnCompacts D U (fun ζ y => F (t ζ, y)) := by
  intro L hLU hL
  obtain ⟨T, hT⟩ : ∃ T, ∀ ζ ∈ D, |t ζ| ≤ T := by
    rcases D.eq_empty_or_nonempty with hE | ⟨ζ₀, hζ₀⟩
    · exact ⟨0, by simp [hE]⟩
    · obtain ⟨R, hR⟩ := hD.subset_closedBall ζ₀
      refine ⟨|t ζ₀| + C * R, fun ζ hζ => ?_⟩
      have h1 := ht.dist_le_mul ζ hζ ζ₀ hζ₀
      have h2 : dist ζ ζ₀ ≤ R := hR hζ
      rw [Real.dist_eq] at h1
      have h3 := abs_sub_abs_le_abs_sub (t ζ) (t ζ₀)
      have : (C : ℝ) * dist ζ ζ₀ ≤ C * R := by gcongr
      linarith
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_slice_sub_le_mul_abs hU hF hL hLU T 2
  refine ⟨M * C, fun ζ hζ ζ' hζ' x hx j hj => ?_⟩
  have hm : ∀ ζ ∈ D, t ζ ∈ Icc (-T) T := fun ζ hζ => abs_le.1 (hT ζ hζ)
  calc _ ≤ M * |t ζ - t ζ'| := hM _ (hm ζ hζ) _ (hm ζ' hζ') x hx j hj
    _ ≤ M * (C * dist ζ ζ') := by
        gcongr
        rw [← Real.dist_eq]
        exact ht.dist_le_mul ζ hζ ζ' hζ'
    _ = M * C * dist ζ ζ' := by ring

end MonopoleEquations.SmoothConvergenceNorms
