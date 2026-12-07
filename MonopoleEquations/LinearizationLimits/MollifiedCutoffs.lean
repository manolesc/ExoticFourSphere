import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
import Mathlib
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MollifiedCutoffConvergence

theorem exists_isMollifierProfile : ∃ ρ : RealFourSpace → ℝ, IsMollifierProfile ρ := by
  let b : ContDiffBump (0 : RealFourSpace) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, ?_, fun x => b.nonneg_normed x,
    fun x => b.normed_neg x, b.integral_normed⟩⟩
  intro x hx
  have : x ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq]
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    exact hx
  exact Function.notMem_support.mp this

theorem contDiff_rescaledMollifier {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (j : ℕ) : ContDiff ℝ ∞ (rescaledMollifier ρ j) := by
  unfold rescaledMollifier
  exact contDiff_const.mul (hρ.contDiff.comp (contDiff_id.const_smul ((j : ℝ) + 1)))

theorem hasCompactSupport_rescaledMollifier {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (j : ℕ) : HasCompactSupport (rescaledMollifier ρ j) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) 1) (fun x hx => ?_)
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  unfold rescaledMollifier
  have h1 : (1 : ℝ) ≤ ‖((j : ℝ) + 1) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := j.cast_nonneg (α := ℝ); linarith
    nlinarith
  rw [hρ.eq_zero_of_one_le_norm _ h1, mul_zero]

theorem exists_smooth_cutoff {K K1 : Set RealFourSpace} (hK : IsCompact K) (hK1 : IsCompact K1) (h : K ⊆ interior K1) :
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ K, χ x = 1) ∧ tsupport χ ⊆ K1 := by
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, RealFourSpace) (n := ⊤)
    hK.isClosed h
  refine ⟨χ, contMDiff_iff_contDiff.mp χ.contMDiff, fun x hx => h1.self_of_nhdsSet x hx, ?_⟩
  refine closure_minimal (fun x hx => ?_) hK1.isClosed
  by_contra h'
  exact hx (h0 x h')

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_isOpen_superset_eventually_contDiffOn {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W} (hs : EventuallySmoothNear l f U)
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) V := by
  refine hK.induction_on (p := fun s => ∃ V, IsOpen V ∧ s ⊆ V ∧ ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) V)
    ?_ ?_ ?_ ?_
  · exact ⟨∅, isOpen_empty, subset_rfl, Eventually.of_forall fun n => contDiffOn_empty⟩
  · rintro s t hst ⟨V, hV, htV, hf⟩
    exact ⟨V, hV, hst.trans htV, hf⟩
  · rintro s t ⟨V, hV, hsV, hf⟩ ⟨V', hV', htV', hf'⟩
    refine ⟨V ∪ V', hV.union hV', union_subset_union hsV htV', ?_⟩
    filter_upwards [hf, hf'] with n h1 h2
    refine contDiffOn_of_locally_contDiffOn (fun x hx => ?_)
    rcases hx with hx | hx
    · exact ⟨V, hV, hx, h1.mono inter_subset_right⟩
    · exact ⟨V', hV', hx, h2.mono inter_subset_right⟩
  · intro x hx
    obtain ⟨ρ, hρ, hf⟩ := hs x (hKU hx)
    exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ), ball x ρ, isOpen_ball,
      subset_rfl, hf⟩

theorem contDiff_smul_of_tsupport_subset {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ) {V : Set RealFourSpace} (hV : IsOpen V)
    (hsub : tsupport χ ⊆ V) {h : RealFourSpace → W} (hh : ContDiffOn ℝ ∞ h V) :
    ContDiff ℝ ∞ (fun x => χ x • h x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ V
  · exact hχ.contDiffAt.smul (hh.contDiffAt (hV.mem_nhds hx))
  · have : x ∉ tsupport χ := fun h' => hx (hsub h')
    have h0 : (fun x => χ x • h x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem integrable_norm_sq_of_hasCompactSupport {h : RealFourSpace → W} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable (fun x => ‖h x‖ ^ 2) := by
  have hs' : HasCompactSupport ((fun v : W => ‖v‖ ^ 2) ∘ h) := hs.comp_left (by simp)
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport hs'

end MollifiedCutoffConvergence
end MonopoleEquations
