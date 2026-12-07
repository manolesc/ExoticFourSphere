import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace PotentialUpperBound
open BubbleGluing

theorem exists_abs_regularizedLogSincProfile_le (hP : ProfileFunctionProperties) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ Icc (0:ℝ) (4/5), |regularizedLogSincProfile y| ≤ R := by
  have hc : ContinuousOn regularizedLogSincProfile (Icc (0:ℝ) (4/5)) := fun y hy =>
    ((hP.regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩).self_of_nhds.continuousAt).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max R 0, le_max_right _ _, fun y hy =>
    (by simpa [Real.norm_eq_abs] using hR y hy : |regularizedLogSincProfile y| ≤ R).trans (le_max_left _ _)⟩

theorem exists_abs_logSincProfile_le (hP : ProfileFunctionProperties) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc (1/5:ℝ) 1, |logSincProfile y| ≤ K := by
  have hc : ContinuousOn logSincProfile (Icc (1/5:ℝ) 1) := fun y hy =>
    ((hP.profile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩).self_of_nhds.continuousAt).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max K 0, le_max_right _ _, fun y hy =>
    (by simpa [Real.norm_eq_abs] using hK y hy : |logSincProfile y| ≤ K).trans (le_max_left _ _)⟩

theorem selfInteractionTerm_le_initial_add (A t l R : ℝ) (hR : ∀ y ∈ Icc (0:ℝ) (4/5), |regularizedLogSincProfile y| ≤ R) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (h : t * (A + l) < 4/5) : selfInteractionTerm A t l ≤ selfInteractionTerm A 0 l + 2 * R := by
  have hle : t * A ≤ t * (A + l) := mul_le_mul_of_nonneg_left (by linarith) ht
  have h1 := hR (t * A) ⟨by positivity, by linarith⟩
  have h2 := hR (t * (A + l)) ⟨by positivity, h.le⟩
  simp only [selfInteractionTerm, zero_mul]
  rw [abs_le] at h1 h2
  linarith

theorem abs_farInteractionTerm_le (A t l K : ℝ) (hK : ∀ y ∈ Icc (1/5:ℝ) 1, |logSincProfile y| ≤ K) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (h : t * (A + l) < 4/5) : farInteractionTerm A t l ≤ 2 * K ∧ -(2 * K) ≤ farInteractionTerm A t l := by
  have hle : t * A ≤ t * (A + l) := mul_le_mul_of_nonneg_left (by linarith) ht
  have h0 : 0 ≤ t * A := by positivity
  have h1 := hK (1 - t * A) ⟨by linarith, by linarith⟩
  have h2 := hK (1 - t * (A + l)) ⟨by linarith, by linarith⟩
  simp only [farInteractionTerm]
  rw [abs_le] at h1 h2
  constructor <;> linarith

theorem farPotential_zero (c : ConstantChoice) (u : ComplexTwoSpace) : c.farPotential 0 u = 0 := by
  simp [ConstantChoice.farPotential, farInteractionTerm]

theorem farPotential_le_of_mem_potentialDomain (c : ConstantChoice) (t K : ℝ) (u : ComplexTwoSpace) (hK : ∀ y ∈ Icc (1/5:ℝ) 1, |logSincProfile y| ≤ K) (hK0 : 0 ≤ K)
    (hA : 0 ≤ c.lengthOffset) (ht : 0 ≤ t) (hlam : ∀ D, 0 ≤ c.depth D u) (hu : u ∈ c.potentialDomain t) :
    c.farPotential t u ≤ ∑ _D : TubeFace, 2 * K + (∑ _D : TubeFace, ∑ _j : Fin 3, 6 * K) / 2 := by
  have h1 : ∑ D, farInteractionTerm c.lengthOffset t (c.depth D u) ≤ ∑ _D : TubeFace, 2 * K :=
    Finset.sum_le_sum fun D _ => (abs_farInteractionTerm_le _ _ _ _ hK hA ht (hlam D) (hu.2 D).1).1
  have h2 : (∑ D, ∑ j, if cornerInTriangle D j then farInteractionTerm c.lengthOffset t (c.depth D u + c.depth (neighborFace D j) u) - farInteractionTerm c.lengthOffset t (c.depth D u) -
      farInteractionTerm c.lengthOffset t (c.depth (neighborFace D j) u) else 0) ≤ ∑ _D : TubeFace, ∑ _j : Fin 3, 6 * K := by
    refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with htri
    · have a1 := abs_farInteractionTerm_le c.lengthOffset t _ K hK hA ht (add_nonneg (hlam D) (hlam (neighborFace D j)))
        (by rw [← add_assoc]; exact (hu.2 D).2 j htri)
      have a2 := abs_farInteractionTerm_le c.lengthOffset t _ K hK hA ht (hlam D) (hu.2 D).1
      have a3 := abs_farInteractionTerm_le c.lengthOffset t _ K hK hA ht (hlam (neighborFace D j)) (hu.2 (neighborFace D j)).1
      linarith [a1.1, a2.2, a3.2]
    · linarith
  simp only [ConstantChoice.farPotential]
  linarith

theorem potentialLeInitialAddConst_of_properties (hP : ProfileFunctionProperties) (hL : TubeDepthProperties) (hD : DepthFunctionProperties) : PotentialLeInitialAddConst := by
  obtain ⟨R, hR0, hR⟩ := exists_abs_regularizedLogSincProfile_le hP
  obtain ⟨K, hK0, hK⟩ := exists_abs_logSincProfile_le hP
  filter_upwards [hL, hD] with c hLc hDc
  refine ⟨∑ _D : TubeFace, 2 * R + (∑ _D : TubeFace, 2 * K + (∑ _D : TubeFace, ∑ _j : Fin 3, 6 * K) / 2),
    fun t ht u hu => ?_⟩
  have hA : 0 ≤ c.lengthOffset := by linarith [hDc.2.2.1]
  have hlam : ∀ D, 0 ≤ c.depth D u := fun D => ((hLc D).1 u hu.1).2.1
  have key : c.potential t u = c.potential 0 u + ∑ D, (selfInteractionTerm c.lengthOffset t (c.depth D u) - selfInteractionTerm c.lengthOffset 0 (c.depth D u)) +
      (c.farPotential t u - c.farPotential 0 u) := by
    simp only [ConstantChoice.potential, Finset.sum_sub_distrib]; ring
  have hG : ∑ D, (selfInteractionTerm c.lengthOffset t (c.depth D u) - selfInteractionTerm c.lengthOffset 0 (c.depth D u)) ≤ ∑ _D : TubeFace, 2 * R :=
    Finset.sum_le_sum fun D _ => by
      linarith [selfInteractionTerm_le_initial_add c.lengthOffset t (c.depth D u) R hR hA ht (hlam D) (hu.2 D).1]
  have hF := farPotential_le_of_mem_potentialDomain c t K u hK hK0 hA ht hlam hu
  rw [key, farPotential_zero]
  linarith

end PotentialUpperBound
end MonopoleEquations
