import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseEnergyInequality

theorem mul_add_le_mul_pointwise_energy (z n b G τ m θ Θ dU w L : ℝ) (hz : 0 ≤ z) (hn : 0 ≤ n) (_hb : 0 ≤ b) (hL : 0 ≤ L)
    (hm : 0 < m) (hG0 : -(τ * n ^ 4) ≤ G) (hG1 : |Θ| ≤ θ * n ^ 4 → (m - τ) * n ^ 4 ≤ G)
    (hw : w ≤ 1) (hc : (dU = 0 ∧ w = 0) ∨ (|Θ| < θ ∧ dU ≤ L * b)) :
    z * (dU + w) ≤ (L + (L / 2 + 1) / min (1 / 2) m) *
      (z * (b ^ 2 / 2 + (n ^ 2 - 2) ^ 2 / 2 + G + τ * n ^ 4)) := by
  have hm' : 0 < min (1 / 2 : ℝ) m := lt_min (by norm_num) hm
  have hD0 : 0 ≤ b ^ 2 / 2 + (n ^ 2 - 2) ^ 2 / 2 + G + τ * n ^ 4 := by
    have := sq_nonneg b; have := sq_nonneg (n ^ 2 - 2); linarith
  have hK : 0 ≤ L + (L / 2 + 1) / min (1 / 2) m := by positivity
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, add_zero, mul_zero]; positivity
  · set D := b ^ 2 / 2 + (n ^ 2 - 2) ^ 2 / 2 + G + τ * n ^ 4 with hD
    have hDm : b ^ 2 / 2 + min (1 / 2) m ≤ D := by
      rcases le_or_gt n 1 with hn1 | hn1
      · have hn2 : n ^ 2 ≤ 1 := by nlinarith
        have : 1 / 2 ≤ (n ^ 2 - 2) ^ 2 / 2 := by nlinarith
        have := min_le_left (1 / 2 : ℝ) m
        linarith
      · have hn4 : 1 ≤ n ^ 4 := one_le_pow₀ hn1.le
        have hθ : 0 ≤ θ := le_trans (abs_nonneg Θ) h1.le
        have hΘ : |Θ| ≤ θ * n ^ 4 := by nlinarith
        have := hG1 hΘ
        have := sq_nonneg (n ^ 2 - 2)
        have := min_le_right (1 / 2 : ℝ) m
        nlinarith
    have hw' : dU + w ≤ L * (b ^ 2 / 2) + (L / 2 + 1) := by
      have : L * b ≤ L * ((b ^ 2 + 1) / 2) := by
        apply mul_le_mul_of_nonneg_left _ hL; nlinarith [sq_nonneg (b - 1)]
      nlinarith
    have h3 : L * (b ^ 2 / 2) + (L / 2 + 1) ≤ (L + (L / 2 + 1) / min (1 / 2) m) * D := by
      have e1 : L * (b ^ 2 / 2) ≤ L * D := mul_le_mul_of_nonneg_left (by linarith) hL
      have e2 : (L / 2 + 1) ≤ (L / 2 + 1) / min (1 / 2) m * D := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm']
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [sq_nonneg b]
      nlinarith
    calc z * (dU + w) ≤ z * ((L + (L / 2 + 1) / min (1 / 2) m) * D) :=
          mul_le_mul_of_nonneg_left (hw'.trans h3) hz
      _ = _ := by ring

theorem covariantDeriv_comp_of_differentiableAt (e : Frame) {g : RealFourSpace → ℝ} {h : ℝ → ℝ} {x : RealFourSpace} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h (g x)) :
    covariantDeriv e (0 : Connection ℝ) (fun y => h (g y)) x = deriv h (g x) • covariantDeriv e (0 : Connection ℝ) g x := by
  have hc : fderiv ℝ (fun y => h (g y)) x = (fderiv ℝ h (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x hh hg
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hc, smul_eq_mul, mul_comm]

theorem isContinuous_const_mul_add {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {f g : 𝒜.LocalFamily ℝ} (k : ℝ) (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => k * (f a x + g a x)) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx],
    fun a => continuousOn_const.mul ((hf.2 a).add (hg.2 a))⟩

end PointwiseEnergyInequality
end MonopoleEquations
