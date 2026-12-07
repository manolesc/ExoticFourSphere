import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
import MonopoleEquations.BubbleTreeModels.ClampedIntegralMoments
import MonopoleEquations.BubbleTreeModels.UnitaryExponentialAction
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentStabilizerDiscreteness
open MonopoleEquations

theorem continuous_act {r L : ℕ} (g : StandardInnerSpaceEnd r) : Continuous fun Y : FrameSamples r L => FrameSamples.act g Y := by
  unfold FrameSamples.act
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_finsetSum _ fun b _ => ?_)
  exact continuous_const.mul ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

def infDistContinuousMap {r L : ℕ} (R : ℝ) (N : Set (FrameSamples r L)) : C(Cube (Fin r × Fin L) R, ℝ) :=
  ⟨fun y => infDist (WithLp.toLp 2 (fun p => (y p : ℝ)) : FrameSamples r L) N,
    (continuous_infDist_pt N).comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p => continuous_subtype_val.comp (continuous_apply p)))⟩

theorem infDistContinuousMap_clamp {r L : ℕ} {R : ℝ} (hR : -R ≤ R) (N : Set (FrameSamples r L)) (Y : FrameSamples r L) (hY : ‖Y‖ ≤ R) :
    infDistContinuousMap R N (clamp hR Y) = infDist Y N := by
  have : (WithLp.toLp 2 (fun p => (clamp hR Y p : ℝ)) : FrameSamples r L) = Y := by
    ext p; simp [clamp_apply_of_norm_le hR Y hY p]
  simp [infDistContinuousMap, this]

theorem eq_zero_of_moments_act_exp_smul_eq {r L : ℕ} {N : Set (FrameSamples r L)} {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ}
    {w : Θ → ℝ} {X : Θ → FrameSamples r L} (hN : IsCompact N) (hA : NoOneParameterOrbits N) (hw : Integrable w μ)
    (hw0 : ∀ θ, 0 ≤ w θ) (hpos : 0 < ∫ θ, w θ ∂μ) (hX : AEStronglyMeasurable X μ)
    (hXN : ∀ θ, w θ ≠ 0 → X θ ∈ N) {ξ : StandardInnerSpaceEnd r} (hξ : star ξ = -ξ)
    (hmom : ∀ (t : ℝ) (j : ℕ) (I : Fin j → Fin r × Fin L),
      ∫ θ, w θ * ∏ k, FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ) (I k) ∂μ = ∫ θ, w θ * ∏ k, X θ (I k) ∂μ) :
    ξ = 0 := by
  obtain ⟨R0, hR0⟩ := hN.isBounded.subset_closedBall 0
  set R := max R0 0 with hRdef
  have hR : -R ≤ R := by have := le_max_right R0 0; linarith
  have hXR : ∀ θ, w θ ≠ 0 → ‖X θ‖ ≤ R := fun θ h =>
    (mem_closedBall_zero_iff.mp (hR0 (hXN θ h))).trans (le_max_left _ _)
  have hφR : ∀ (t : ℝ) θ, w θ ≠ 0 → ‖FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ)‖ ≤ R := fun t θ h => by
    rw [norm_act_of_mem_unitary (exp_smul_mem_unitary_of_star_eq_neg hξ t)]; exact hXR θ h
  have hφm : ∀ t : ℝ, AEStronglyMeasurable (fun θ => FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ)) μ :=
    fun t => (continuous_act _).comp_aestronglyMeasurable hX
  have hinv : ∀ (t : ℝ) (f : C(Cube (Fin r × Fin L) R, ℝ)),
      ∫ θ, w θ * f (clamp hR (FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ))) ∂μ =
        ∫ θ, w θ * f (clamp hR (X θ)) ∂μ := by
    intro t f
    refine integral_mul_comp_clamp_eq_of_moments_eq hR hw hw0 _ _ (hφm t) hX (fun j I => ?_) f
    have e1 : ∀ θ, w θ * ∏ k, ((clamp hR (FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ)) (I k) : Icc (-R) R) : ℝ) =
        w θ * ∏ k, FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ) (I k) := by
      intro θ
      by_cases h : w θ = 0
      · simp [h]
      · simp only [clamp_apply_of_norm_le hR _ (hφR t θ h)]
    have e2 : ∀ θ, w θ * ∏ k, ((clamp hR (X θ) (I k) : Icc (-R) R) : ℝ) = w θ * ∏ k, X θ (I k) := by
      intro θ
      by_cases h : w θ = 0
      · simp [h]
      · simp only [clamp_apply_of_norm_le hR _ (hXR θ h)]
    simp only [e1, e2]
    exact hmom t j I
  have hzero : ∀ t : ℝ, ∀ᵐ θ ∂μ, w θ * infDistContinuousMap R N (clamp hR (FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ))) = 0 := by
    intro t
    have h0 : ∫ θ, w θ * infDistContinuousMap R N (clamp hR (X θ)) ∂μ = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun θ => ?_)
      by_cases h : w θ = 0
      · simp [h]
      · simp [infDistContinuousMap_clamp hR N _ (hXR θ h), infDist_zero_of_mem (hXN θ h)]
    rw [← hinv t] at h0
    have hnn : 0 ≤ᵐ[μ] fun θ => w θ * infDistContinuousMap R N (clamp hR (FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ))) :=
      Eventually.of_forall fun θ => mul_nonneg (hw0 θ) infDist_nonneg
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_mul_comp_clamp hR hw (hφm t) _)).mp h0
  have hall : ∀ᵐ θ ∂μ, ∀ q : ℚ,
      w θ * infDistContinuousMap R N (clamp hR (FrameSamples.act (NormedSpace.exp ((q : ℝ) • ξ)) (X θ))) = 0 :=
    ae_all_iff.mpr fun q => hzero q
  obtain ⟨θ, hθ, hθw⟩ : ∃ θ, (∀ q : ℚ,
      w θ * infDistContinuousMap R N (clamp hR (FrameSamples.act (NormedSpace.exp ((q : ℝ) • ξ)) (X θ))) = 0) ∧ w θ ≠ 0 := by
    by_contra hne
    push Not at hne
    have hae : w =ᵐ[μ] 0 := hall.mono fun θ h => hne θ h
    rw [integral_congr_ae hae] at hpos
    simp at hpos
  have hNne : N.Nonempty := ⟨X θ, hXN θ hθw⟩
  have hq : ∀ q : ℚ, FrameSamples.act (NormedSpace.exp ((q : ℝ) • ξ)) (X θ) ∈ N := by
    intro q
    have h := hθ q
    rw [infDistContinuousMap_clamp hR N _ (hφR q θ hθw)] at h
    rw [hN.isClosed.mem_iff_infDist_zero hNne]
    exact (mul_eq_zero.mp h).resolve_left hθw
  have hcl : IsClosed {t : ℝ | FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ) ∈ N} :=
    hN.isClosed.preimage (continuous_act_exp_smul ξ (X θ))
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ) ∈ N} := by
    rintro _ ⟨q, rfl⟩; exact hq q
  have hallt : ∀ t : ℝ, FrameSamples.act (NormedSpace.exp (t • ξ)) (X θ) ∈ N := by
    intro t
    have := closure_minimal hsub hcl
    rw [Rat.denseRange_cast.closure_range] at this
    exact this (mem_univ t)
  exact hA (X θ) (hXN θ hθw) ξ hξ hallt

end MonopoleEquations.MomentStabilizerDiscreteness
