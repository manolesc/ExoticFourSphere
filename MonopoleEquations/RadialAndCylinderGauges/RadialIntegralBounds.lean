import MonopoleEquations.RadialAndCylinderGauges.RadialIntegralIteratedDeriv
import MonopoleEquations.RadialAndCylinderGauges.RadialIntegralBallEstimates
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace RadialIntegralDerivBounds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_iteratedFDerivNorm_radialIntegral_pow_le {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ : ℂ) (j : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ z in ball z₀ R, iteratedFDerivNorm j (radialIntegral z₀ G) z ^ 2 ≤ ∫ z in ball z₀ R, iteratedFDerivNorm j G z ^ 2) ∧
    ∫ z in ball z₀ R, iteratedFDerivNorm j (radialIntegral z₀ G) z ^ 4 ≤ ∫ z in ball z₀ R, iteratedFDerivNorm j G z ^ 4 := by
  have hD : Continuous (iteratedFDerivNorm j G) := (contDiff_iteratedFDeriv_of_contDiff hG j).continuous.norm
  have hseg : Continuous fun p : ℂ × ℝ => z₀ + p.2 • (p.1 - z₀) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hpt := fun z : ℂ => sq_le_and_pow_four_le_of_le_intervalIntegral
    (hD.comp (continuous_const.add (continuous_id.smul continuous_const)) :
      Continuous fun s : ℝ => iteratedFDerivNorm j G (z₀ + s • (z - z₀))) (norm_nonneg _) (iteratedFDerivNorm_radialIntegral_le hG z₀ z j)
  have hcp : ∀ p : ℕ, Continuous fun z : ℂ => ∫ s in (0 : ℝ)..1, s ^ 2 * iteratedFDerivNorm j G (z₀ + s • (z - z₀)) ^ p :=
    fun p => by
      have h : Continuous (fun q : ℂ × ℝ => q.2 ^ 2 * iteratedFDerivNorm j G (z₀ + q.2 • (q.1 - z₀)) ^ p) :=
        (continuous_snd.pow 2).mul ((hD.comp hseg).pow p)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : ℂ) (s : ℝ) => s ^ 2 * iteratedFDerivNorm j G (z₀ + s • (z - z₀)) ^ p) h 0 1
  constructor
  · refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (integrableOn_ball_of_continuous (hcp 2) z₀ R)
      (ae_of_all _ fun z => (hpt z).1)).trans ?_
    exact setIntegral_ball_intervalIntegral_sq_mul_le (H := fun z => iteratedFDerivNorm j G z ^ 2) (hD.pow 2) (fun z => by positivity) z₀ hR
  · refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (integrableOn_ball_of_continuous (hcp 4) z₀ R)
      (ae_of_all _ fun z => (hpt z).2)).trans ?_
    exact setIntegral_ball_intervalIntegral_sq_mul_le (H := fun z => iteratedFDerivNorm j G z ^ 4) (hD.pow 4) (fun z => by positivity) z₀ hR

lemma center_add_smul_sub_mem_ball {z₀ z : ℂ} {R s : ℝ} (hz : z ∈ ball z₀ R) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    z₀ + s • (z - z₀) ∈ ball z₀ R := by
  rw [mem_ball, dist_eq_norm] at *
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  calc s * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    _ < R := by simpa using hz

lemma exists_contDiff_eventuallyEq_radialIntegral {F : ℂ → E} {z₀ : ℂ} {ρ r : ℝ} (hF : ContDiffOn ℝ ∞ F (ball z₀ ρ)) (hr0 : 0 < r) (hr : r < ρ) :
    ∃ G : ℂ → E, ContDiff ℝ ∞ G ∧ ∀ z ∈ ball z₀ r, F =ᶠ[𝓝 z] G ∧ radialIntegral z₀ F =ᶠ[𝓝 z] radialIntegral z₀ G := by
  let χ : ContDiffBump z₀ := ⟨r, (r + ρ) / 2, hr0, by linarith⟩
  refine ⟨fun z => χ z • F z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball z₀ ρ
    · exact χ.contDiff.contDiffAt.smul (hF.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hx' : x ∈ (closedBall z₀ ((r + ρ) / 2))ᶜ := fun h => hx (closedBall_subset_ball (by linarith) h)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      have : (r + ρ) / 2 ≤ dist y z₀ := le_of_lt (by simpa using hy)
      simp [χ.zero_of_le_dist this]
  · have hEq : ∀ y ∈ ball z₀ r, F y = χ y • F y := fun y hy => by
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
    intro z hz
    refine ⟨?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hEq y hy
    · filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      unfold radialIntegral
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp only
      rw [← hEq _ (center_add_smul_sub_mem_ball hy hs)]

end RadialIntegralDerivBounds
open RadialIntegralDerivBounds

theorem radialIntegralBounds : RadialIntegralBounds := by
  intro E _ _ _ z₀ ρ F hF
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨?_, fun j ρ' M hρ' => ?_⟩
  · intro x hx
    have hd : dist x z₀ < ρ := mem_ball.1 hx
    obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_radialIntegral hF (r := (dist x z₀ + ρ) / 2)
      (by linarith [dist_nonneg (x := x) (y := z₀)]) (by linarith)
    have hxr : x ∈ ball z₀ ((dist x z₀ + ρ) / 2) := by rw [mem_ball]; linarith
    exact ((contDiff_radialIntegral hG z₀).contDiffAt.congr_of_eventuallyEq (hev x hxr).2).contDiffWithinAt
  · by_cases h0 : ρ' ≤ 0
    · rw [Metric.ball_eq_empty.2 h0]; simp
    push Not at h0
    obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_radialIntegral hF (r := (ρ' + ρ) / 2) (by linarith) (by linarith)
    have hsub : ball z₀ ρ' ⊆ ball z₀ ((ρ' + ρ) / 2) := ball_subset_ball (by linarith)
    have hF' : ∀ z ∈ ball z₀ ρ', iteratedFDerivNorm j F z = iteratedFDerivNorm j G z := fun z hz =>
      congrArg norm ((Filter.EventuallyEq.iteratedFDeriv ℝ (hev z (hsub hz)).1 j).eq_of_nhds)
    have hR' : ∀ z ∈ ball z₀ ρ', iteratedFDerivNorm j (radialIntegral z₀ F) z = iteratedFDerivNorm j (radialIntegral z₀ G) z := fun z hz =>
      congrArg norm ((Filter.EventuallyEq.iteratedFDeriv ℝ (hev z (hsub hz)).2 j).eq_of_nhds)
    obtain ⟨g2, hquartic⟩ := integral_iteratedFDerivNorm_radialIntegral_pow_le hG z₀ j h0
    have eR : ∀ p : ℕ, ∫ z in ball z₀ ρ', iteratedFDerivNorm j (radialIntegral z₀ F) z ^ p = ∫ z in ball z₀ ρ', iteratedFDerivNorm j (radialIntegral z₀ G) z ^ p :=
      fun p => setIntegral_congr_fun measurableSet_ball (fun z hz => by rw [hR' z hz])
    have eF : ∀ p : ℕ, ∫ z in ball z₀ ρ', iteratedFDerivNorm j F z ^ p = ∫ z in ball z₀ ρ', iteratedFDerivNorm j G z ^ p :=
      fun p => setIntegral_congr_fun measurableSet_ball (fun z hz => by rw [hF' z hz])
    refine ⟨fun hM z hz => ?_, by rw [eR 2, eF 2]; exact g2, by rw [eR 4, eF 4]; exact hquartic⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
    rw [hR' z hz]
    refine (iteratedFDerivNorm_radialIntegral_le hG z₀ z j).trans ?_
    have hD : Continuous (iteratedFDerivNorm j G) := (contDiff_iteratedFDeriv_of_contDiff hG j).continuous.norm
    have hI : ∫ s in (0 : ℝ)..1, s * M = M / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring
    calc ∫ s in (0 : ℝ)..1, s * iteratedFDerivNorm j G (z₀ + s • (z - z₀)) ≤ ∫ s in (0 : ℝ)..1, s * M := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((continuous_id.mul (hD.comp (continuous_const.add
              (continuous_id.smul continuous_const)))).intervalIntegrable 0 1)
            ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
          intro s hs
          have hm := center_add_smul_sub_mem_ball hz hs
          show s * iteratedFDerivNorm j G (z₀ + s • (z - z₀)) ≤ s * M
          rw [← hF' _ hm]
          exact mul_le_mul_of_nonneg_left (hM _ hm) hs.1
      _ ≤ M := by rw [hI]; linarith

instance instFactRadialIntegralBounds : Fact RadialIntegralBounds := ⟨radialIntegralBounds⟩

end MonopoleEquations
