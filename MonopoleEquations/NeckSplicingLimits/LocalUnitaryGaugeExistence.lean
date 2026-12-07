import MonopoleEquations.NeckSplicingLimits.RescalingChangeOfVariables
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling
variable {r s : ℕ}

theorem exists_isOpen_isSmoothUnitaryOn_of_isCompact {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {W Q : Set RealFourSpace}
    (hg : EventuallyUnitaryLocally l g W) (hQ : IsCompact Q) (hQW : Q ⊆ W) :
    ∃ O, IsOpen O ∧ Q ⊆ O ∧ ∀ᶠ n in l, IsSmoothUnitaryOn (g n) O := by
  have : ∀ y ∈ Q, ∃ ρ > 0, ∀ᶠ n in l, IsSmoothUnitaryOn (g n) (ball y ρ) := fun y hy => hg y (hQW hy)
  choose! ρ hρ hev using this
  obtain ⟨t, htQ, hcov⟩ := hQ.elim_nhds_subcover (fun y => ball y (ρ y))
    (fun y hy => ball_mem_nhds y (hρ y hy))
  refine ⟨⋃ y ∈ t, ball y (ρ y), isOpen_biUnion fun y _ => isOpen_ball, hcov, ?_⟩
  have : ∀ᶠ n in l, ∀ y ∈ t, IsSmoothUnitaryOn (g n) (ball y (ρ y)) :=
    (Filter.eventually_all_finset t).2 fun y hy => hev y (htQ y hy)
  filter_upwards [this] with n hn
  refine ⟨?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact ⟨ball y (ρ y), isOpen_ball, hxy, (hn y hy).contDiffOn.mono inter_subset_right⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact (hn y hy).mem_unitary x hxy

theorem sq_le_sq_mul_of_pow_four_le {X η η' CS n4 n1 I : ℝ} (hη : 0 < η) (hη' : η' = η / (max CS 0 + 1))
    (h1 : X ^ 4 ≤ η' ^ 4 * I) (h2 : I ≤ n4) (h3 : n4 ≤ CS * n1 ^ 2) (hn1 : 0 ≤ n1) :
    X ^ 2 ≤ η ^ 2 * n1 := by
  set C' := max CS 0 + 1 with hC'
  have hC1 : 1 ≤ C' := by have := le_max_right CS 0; linarith
  have hCS : CS ≤ C' ^ 2 := by have := le_max_left CS 0; nlinarith
  have hη'0 : 0 ≤ η' := by rw [hη']; positivity
  have h4 : |X| ^ 4 ≤ (η' ^ 2 * C') ^ 2 * n1 ^ 2 := by
    have : |X| ^ 4 = X ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [this]
    calc X ^ 4 ≤ η' ^ 4 * I := h1
      _ ≤ η' ^ 4 * (CS * n1 ^ 2) := by gcongr; linarith
      _ ≤ η' ^ 4 * (C' ^ 2 * n1 ^ 2) := by gcongr
      _ = (η' ^ 2 * C') ^ 2 * n1 ^ 2 := by ring
  have h5 := sq_le_mul_of_pow_four_le (abs_nonneg X) (by positivity) hn1 h4
  rw [sq_abs] at h5
  calc X ^ 2 ≤ η' ^ 2 * C' * n1 := h5
    _ ≤ η ^ 2 * n1 := by
      apply mul_le_mul_of_nonneg_right _ hn1
      rw [hη', div_pow]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hc : C' ≤ C' ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg η)]

end BubbleRescaling
end MonopoleEquations
