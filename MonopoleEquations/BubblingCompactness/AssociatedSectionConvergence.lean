import MonopoleEquations.BubblingCompactness.CovariantToCoordinateJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InducedConnectionSectionLimits

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_contDiffOn_extension_of_bounded_punctured [Fact SmoothExtensionAcrossRay] {O : Set RealFourSpace} {z : RealFourSpace} {ψ' : RealFourSpace → W} {ρ : ℝ} (hO : IsOpen O)
    (hψ' : ContDiffOn ℝ ∞ ψ' (O \ {z})) (hρ : 0 < ρ) (hBO : ball z ρ ⊆ O)
    (hd : ∀ k, ∃ C, ∀ y ∈ ball z ρ \ {z}, ‖iteratedFDeriv ℝ k ψ' y‖ ≤ C) :
    ∃ ψ'', ContDiffOn ℝ ∞ ψ'' O ∧ EqOn ψ'' ψ' (O \ {z}) := by
  classical
  have hmaps : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, y + z ∈ ball z ρ \ {z} := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact mem_ball_zero_iff.1 hy.1
    · intro h
      apply hy.2
      rw [mem_singleton_iff] at h ⊢
      exact add_eq_right.1 h
  obtain ⟨G, hG, hGe⟩ := (Fact.out : SmoothExtensionAcrossRay) W (ball 0 ρ) 0 (fun y => ψ' (y + z)) isOpen_ball
    (by
      rw [negRay_zero]
      exact hψ'.comp (contDiff_id.add contDiff_const).contDiffOn
        (fun y hy => ⟨hBO (hmaps y hy).1, (hmaps y hy).2⟩))
    (by
      intro x hx
      have hx' : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
      refine ⟨ρ - ‖x‖, by linarith, fun k => ?_⟩
      obtain ⟨C, hC⟩ := hd k
      refine ⟨C, fun y hy => ?_⟩
      rw [negRay_zero] at hy
      rw [iteratedFDeriv_comp_add_right]
      have hy1 : ‖y - x‖ < ρ - ‖x‖ := by rw [← dist_eq_norm]; exact mem_ball.1 hy.1
      have hy2 : ‖y‖ < ρ := by
        have := norm_le_insert' y x
        have := norm_sub_rev y x
        linarith [norm_le_norm_add_norm_sub' y x]
      exact hC _ (hmaps y ⟨mem_ball_zero_iff.2 hy2, hy.2⟩))
  rw [negRay_zero] at hGe
  refine ⟨fun y => if y = z then G 0 else ψ' y, ?_, fun y hy => if_neg hy.2⟩
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hxz : x = z
  · refine ⟨ball z ρ, isOpen_ball, hxz ▸ mem_ball_self hρ, ?_⟩
    have hGs : ContDiffOn ℝ ∞ (fun y => G (y - z)) (ball z ρ) :=
      hG.comp (contDiff_id.sub contDiff_const).contDiffOn (fun y hy => by
        rw [mem_ball_zero_iff]
        have := mem_ball.1 hy
        rwa [dist_eq_norm] at this)
    refine (hGs.mono inter_subset_right).congr fun y hy => ?_
    by_cases hyz : y = z
    · simp [hyz]
    · have hy0 : y - z ∈ ball (0 : RealFourSpace) ρ \ {0} := by
        refine ⟨?_, fun h => hyz (sub_eq_zero.1 (mem_singleton_iff.1 h))⟩
        rw [mem_ball_zero_iff, ← dist_eq_norm]
        exact mem_ball.1 hy.2
      have := hGe hy0
      simp only [if_neg hyz]
      rw [this]
      show ψ' y = ψ' (y - z + z)
      rw [sub_add_cancel]
  · refine ⟨O \ {z}, hO.sdiff isClosed_singleton, ⟨hx, hxz⟩, ?_⟩
    refine (hψ'.mono inter_subset_right).congr fun y hy => ?_
    simp only [if_neg (show y ≠ z from hy.2.2)]

end InducedConnectionSectionLimits

open InducedConnectionSectionLimits SmoothLocalConvergenceGaugeFields in
theorem associatedSectionConverges [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds]
    [Fact CurvatureGaugeCovariant] [Fact SmoothLocalCompactness] [Fact SmoothExtensionAcrossRay] : AssociatedSectionConverges := by
  intro r s V _ _ _ P τ hP ι l D g D' W _ _ _ act ψ hG hsm h1 hunit hψ
  have h : IsSmoothUnitaryAction act := ⟨hsm, h1, hunit⟩
  obtain ⟨ψ', hc⟩ := exists_tendstoSmoothLocally_gaugeTransformedSection h hG hψ
  refine ⟨ψ', hc, fun x hx I => tendsto_norm_iteratedCovariantDerivAlong h hG hψ hc hx I, ?_⟩
  rintro O z hO hU heO hAO ⟨ρ, hρ, hb⟩
  have hψ' : ContDiffOn ℝ ∞ ψ' (O \ {z}) := hU ▸ hc.contDiffOn
  by_cases hz : z ∈ O
  · obtain ⟨ρ₁, h₁, hsub⟩ := Metric.isOpen_iff.1 hO z hz
    have hρ' : 0 < min ρ ρ₁ / 2 := by positivity
    have hle : min ρ ρ₁ / 2 < ρ₁ := by
      have := min_le_right ρ ρ₁; linarith
    have hle' : min ρ ρ₁ / 2 ≤ ρ := by
      have := min_le_left ρ ρ₁; linarith
    have hBO : closedBall z (min ρ ρ₁ / 2) ⊆ O := (closedBall_subset_ball hle).trans hsub
    have hB : ∀ I, ∃ C, ∀ y ∈ ball z (min ρ ρ₁ / 2) \ {z},
        ‖iteratedCovariantDerivAlong D'.frame (inducedConnection act D'.potential) I ψ' y‖ ≤ C := by
      intro I
      obtain ⟨C, hC⟩ := hb I
      refine ⟨C, fun y hy => ?_⟩
      have hyU : y ∈ D'.domain := by rw [hU]; exact ⟨hBO (ball_subset_closedBall hy.1), hy.2⟩
      have hyb : y ∈ ball z ρ \ {z} := ⟨ball_subset_ball hle' hy.1, hy.2⟩
      exact le_of_tendsto (tendsto_norm_iteratedCovariantDerivAlong h hG hψ hc hyU I) (hC y hyb)
    have hd := exists_norm_iteratedFDeriv_le_of_covariant_bound h hO heO hAO hψ' hρ' hBO hB
    rw [hU]
    exact exists_contDiffOn_extension_of_bounded_punctured hO hψ' hρ' (ball_subset_closedBall.trans hBO) hd
  · rw [hU]
    exact ⟨ψ', by rw [← diff_singleton_eq_self hz]; exact hψ', fun _ _ => rfl⟩

instance instFactAssociatedSectionConverges
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact CurvatureGaugeCovariant] [Fact SmoothLocalCompactness]
    [Fact SmoothExtensionAcrossRay] : Fact AssociatedSectionConverges := ⟨associatedSectionConverges⟩

end MonopoleEquations
