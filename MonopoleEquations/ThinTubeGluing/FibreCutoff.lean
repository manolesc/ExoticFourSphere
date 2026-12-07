import MonopoleEquations.ThinTubeGluing.JetNormCompositionBounds
import MonopoleEquations.ThinTubeGluing.ModelSolutionData
open scoped ContDiff Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffExpansion
open NonlinearCompositionEstimate

def fibreBump {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : W) := ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩

section
variable {W₀ W W' : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def fibreCutoff (ρ : ℝ) (hρ : 0 < ρ) (n : RealFourSpace × W₀ × W → W') (q : RealFourSpace × W₀ × W) : W' :=
  (⇑(fibreBump (W := W₀) ρ hρ) q.2.1 * ⇑(fibreBump (W := W) ρ hρ) q.2.2) • n q

theorem contDiffOn_fibreCutoff {U : Set RealFourSpace} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ) {n : RealFourSpace × W₀ × W → W'}
    (hn : ContDiffOn ℝ ∞ n (U ×ˢ ball 0 ρ ×ˢ ball 0 ρ)) :
    ContDiffOn ℝ ∞ (fibreCutoff ρ hρ n) (U ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hb0 := ((fibreBump (W := W₀) ρ hρ).contDiff (n := ⊤))
  have hb := ((fibreBump (W := W) ρ hρ).contDiff (n := ⊤))
  by_cases hw : ‖p.2.1‖ < ρ ∧ ‖p.2.2‖ < ρ
  · have hn' : ContDiffAt ℝ ∞ n p :=
      hn.contDiffAt ((hU.prod (isOpen_ball.prod isOpen_ball)).mem_nhds
        ⟨hp.1, mem_ball_zero_iff.2 hw.1, mem_ball_zero_iff.2 hw.2⟩)
    exact (((hb0.comp (contDiff_fst.comp contDiff_snd)).contDiffAt).mul
      ((hb.comp (contDiff_snd.comp contDiff_snd)).contDiffAt)).smul hn'
  · refine contDiffAt_const (c := (0 : W')).congr_of_eventuallyEq ?_
    rcases not_and_or.1 hw with h | h
    · have ho : IsOpen {q : RealFourSpace × W₀ × W | 3 * ρ / 4 < ‖q.2.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_snd))
      refine Filter.eventuallyEq_of_mem (ho.mem_nhds
        (show 3 * ρ / 4 < ‖p.2.1‖ by have := not_lt.1 h; linarith)) fun q hq => ?_
      have : ⇑(fibreBump (W := W₀) ρ hρ) q.2.1 = 0 :=
        (fibreBump (W := W₀) ρ hρ).zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hq)
      simp [fibreCutoff, this]
    · have ho : IsOpen {q : RealFourSpace × W₀ × W | 3 * ρ / 4 < ‖q.2.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))
      refine Filter.eventuallyEq_of_mem (ho.mem_nhds
        (show 3 * ρ / 4 < ‖p.2.2‖ by have := not_lt.1 h; linarith)) fun q hq => ?_
      have : ⇑(fibreBump (W := W) ρ hρ) q.2.2 = 0 :=
        (fibreBump (W := W) ρ hρ).zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hq)
      simp [fibreCutoff, this]

theorem fibreCutoff_eq_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) (n : RealFourSpace × W₀ × W → W') (x : RealFourSpace) {w : W₀} {f : W}
    (hw : ‖w‖ ≤ ρ / 2) (hf : ‖f‖ ≤ ρ / 2) : fibreCutoff ρ hρ n (x, w, f) = n (x, w, f) := by
  simp only [fibreCutoff]
  rw [(fibreBump (W := W₀) ρ hρ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw),
    (fibreBump (W := W) ρ hρ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hf), one_mul, one_smul]

theorem fibreCutoff_apply_zero {U : Set RealFourSpace} {ρ : ℝ} (hρ : 0 < ρ) {n : RealFourSpace × W₀ × W → W'}
    (hn0 : ∀ x ∈ U, ∀ w ∈ ball (0 : W₀) ρ, n (x, w, 0) = 0) {x : RealFourSpace} (hx : x ∈ U) (w : W₀) :
    fibreCutoff ρ hρ n (x, w, 0) = 0 := by
  by_cases hw : ‖w‖ < ρ
  · simp only [fibreCutoff, hn0 x hx w (mem_ball_zero_iff.2 hw), smul_zero]
  · have : ⇑(fibreBump (W := W₀) ρ hρ) w = 0 :=
      (fibreBump (W := W₀) ρ hρ).zero_of_le_dist (by
        show 3 * ρ / 4 ≤ dist w 0
        rw [dist_zero_right]; have := not_lt.1 hw; linarith)
    simp only [fibreCutoff, this, zero_mul, zero_smul]

end

theorem norm_lt_half_of_jetNormSq_zero_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : RealFourSpace → A} {x : RealFourSpace}
    {C0 D F η ρ : ℝ} (h0 : jetNormSq 0 g x ≤ C0 * F) (hF : F ≤ η) (hF0 : 0 ≤ F) (hC : C0 ≤ D)
    (hD : 1 ≤ D) (hη : η = ρ ^ 2 / (8 * D)) (hρ : 0 < ρ) : ‖g x‖ < ρ / 2 := by
  have h1 : ‖g x‖ ^ 2 = jetNormSq 0 g x := by simp [jetNormSq, norm_iteratedFDeriv_zero]
  have h3 : ‖g x‖ ^ 2 ≤ D * η := by
    rw [h1]
    calc jetNormSq 0 g x ≤ C0 * F := h0
      _ ≤ D * F := mul_le_mul_of_nonneg_right hC hF0
      _ ≤ D * η := mul_le_mul_of_nonneg_left hF (by linarith)
  have h4 : D * η = ρ ^ 2 / 8 := by rw [hη]; field_simp
  have h5 : ‖g x‖ ^ 2 < (ρ / 2) ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h5

end FibreCutoffExpansion
end MonopoleEquations
