import MonopoleEquations.NeckSplicingLimits.JetNormBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleEnergyQuantization
variable {r s : ℕ}

theorem neckWeight_le_two_mul_rpow {θ a b t q : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t)
    (h1 : a / t ≤ q) (h2 : t / b ≤ q) : neckWeight θ a b t ≤ 2 * q ^ θ := by
  unfold neckWeight
  have e1 : (a / t) ^ θ ≤ q ^ θ := Real.rpow_le_rpow (by positivity) h1 hθ.le
  have e2 : (t / b) ^ θ ≤ q ^ θ := Real.rpow_le_rpow (by positivity) h2 hθ.le
  linarith

theorem pow_four_mul_div_le_rpow_sub_four {lam C' c Cc b₀ d θ t om : ℝ} (hlam : 0 < lam) (hC' : 0 < C') (hc : 0 < c)
    (hb₀ : 0 < b₀) (hCc : 0 < Cc) (hd : 0 < d) (ht : lam * (c * d) ≤ t) (hom : om ≤ 2 * (Cc * d / b₀) ^ θ)
    (hj : 0 ≤ om) :
    lam ^ 4 * (C' * om / t ^ 4) ≤ 2 * C' * (Cc / b₀) ^ θ / c ^ 4 * d ^ (θ - 4) := by
  have htp : 0 < lam * (c * d) := by positivity
  have h1 : C' * om / t ^ 4 ≤ C' * (2 * (Cc * d / b₀) ^ θ) / (lam * (c * d)) ^ 4 := by
    have hx : 0 ≤ (Cc * d / b₀) ^ θ := by positivity
    calc C' * om / t ^ 4 ≤ C' * (2 * (Cc * d / b₀) ^ θ) / t ^ 4 := by gcongr
      _ ≤ C' * (2 * (Cc * d / b₀) ^ θ) / (lam * (c * d)) ^ 4 := by gcongr
  have h2 : (Cc * d / b₀) ^ θ = (Cc / b₀) ^ θ * d ^ θ := by
    rw [show Cc * d / b₀ = Cc / b₀ * d by ring]
    exact Real.mul_rpow (by positivity) hd.le
  have h3 : d ^ (θ - 4) = d ^ θ / d ^ 4 := by
    rw [Real.rpow_sub hd]; norm_cast
  calc lam ^ 4 * (C' * om / t ^ 4) ≤ lam ^ 4 * (C' * (2 * (Cc * d / b₀) ^ θ) / (lam * (c * d)) ^ 4) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * C' * (Cc / b₀) ^ θ / c ^ 4 * d ^ (θ - 4) := by
        rw [h2, h3]; field_simp

theorem exists_rescaled_energy_le_mul_norm_sub_rpow [Fact NeckDecayUnderJetControl] [Fact AnnulusIntegralSmall] {ι : Type} {l : Ultrafilter ι}
    {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : ι → Frame} {A : ι → GaugePotential r s} {j : ι → ℕ → RealFourSpace → ℝ}
    {x₀ : RealFourSpace} {R₀ : ℝ} {z : ι → RealFourSpace} {lam : ι → ℝ} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hR₀ : 0 < R₀) (hctl : ∀ᶠ n in (l : Filter ι), JetDensityControl C K (e n) (A n) (ball x₀ R₀) (j n))
    (hpos : ∀ n, 0 < lam n) (hlam : Tendsto lam l (𝓝 0)) (hz : Tendsto z l (𝓝 x₀))
    (hL : Tendsto L l (𝓝 L₀)) (hinv : L₀.IsInvertible) (w : RealFourSpace) :
    ∃ R > 0, ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, ∀ y ∈ ball w R \ {w}, ∀ᶠ n in (l : Filter ι),
      lam n ^ 4 * j n 0 (z n + lam n • L n y) ≤ M * ‖y - w‖ ^ (δ - 4) := by
  obtain ⟨ε, θ, C', hε, hθ, hC', hneck⟩ := (Fact.out : NeckDecayUnderJetControl) r s C K
  obtain ⟨c, Cc, hc, hCc, hLb⟩ := exists_norm_apply_bounds_of_tendsto_isInvertible hL hinv
  set z' : ι → RealFourSpace := fun n => z n + lam n • L n w with hz'def
  have hz' : Tendsto z' l (𝓝 x₀) := by
    have h1 : Tendsto (fun n => L n w) l (𝓝 (L₀ w)) :=
      ((ContinuousLinearMap.apply ℝ RealFourSpace w).continuous.tendsto L₀).comp hL
    simpa using hz.add (hlam.smul h1)
  have hTS := (Fact.out : AnnulusIntegralSmall) ι l (fun n => j n 0) z' lam (fun _ => ball x₀ R₀) (K 0)
    (hctl.mono fun n hn => ⟨hpos n, measurableSet_ball, hn.integrableOn_and_integral_le.1,
      fun y hy => (hn.jetDensityInequalities 0).nonneg 0 y hy, hn.integrableOn_and_integral_le.2⟩) (ε / 2) (by positivity)
  obtain ⟨b₀, hb₀, hsmall⟩ := hTS.1
  refine ⟨b₀ / (2 * Cc), by positivity, θ, hθ, 2 * C' * (Cc / b₀) ^ θ / c ^ 4, ?_⟩
  rintro y ⟨hyb, hyw⟩
  set d := ‖y - w‖ with hd
  have hdp : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyw)
  have hdR : d < b₀ / (2 * Cc) := by rw [hd, ← dist_eq_norm]; exact hyb
  have hCd : Cc * d < b₀ / 2 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * Cc)).1 hdR
    linarith
  set a := min (c * d / 2) (c * Cc * d ^ 2 / b₀) with ha
  have hap : 0 < a := lt_min (by positivity) (by positivity)
  have ha1 : a ≤ c * d / 2 := min_le_left _ _
  have ha2 : a ≤ c * Cc * d ^ 2 / b₀ := min_le_right _ _
  have hlsm : ∀ᶠ n in (l : Filter ι), lam n < min (ε / b₀) (R₀ / (4 * b₀)) :=
    hlam (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
  have hzc : ∀ᶠ n in (l : Filter ι), dist (z' n) x₀ < R₀ / 2 :=
    (Metric.tendsto_nhds.1 hz') (R₀ / 2) (by positivity)
  filter_upwards [hctl, hsmall a hap, hLb, hlsm, hzc] with n hn hsm hLn hln hzn
  have hlp := hpos n
  have hl1 : lam n < ε / b₀ := hln.trans_le (min_le_left _ _)
  have hl2 : lam n < R₀ / (4 * b₀) := hln.trans_le (min_le_right _ _)
  have hbε : b₀ * lam n ≤ ε := by
    have := (lt_div_iff₀ hb₀).1 hl1; linarith
  have hball : ball (z' n) (2 * (b₀ * lam n)) ⊆ ball x₀ R₀ := by
    refine ball_subset_ball' ?_
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 4 * b₀)).1 hl2
    linarith
  have hsub : annulus (z' n) (a * lam n) (b₀ * lam n) ⊆ ball x₀ R₀ := fun x hx =>
    hball (ball_subset_ball (by nlinarith) hx.1)
  have hint : IntegrableOn (j n 0) (annulus (z' n) (a * lam n) (b₀ * lam n)) := hn.integrableOn_and_integral_le.1.mono_set hsub
  have hI : (∫ x in annulus (z' n) (a * lam n) (b₀ * lam n), antiSelfDualEnergyDensity (e n) (A n) x) ≤ ε := by
    have h1 := hsm
    rw [inter_eq_left.2 hsub] at h1
    have hmeas : MeasurableSet (annulus (z' n) (a * lam n) (b₀ * lam n)) :=
      measurableSet_ball.diff measurableSet_closedBall
    calc (∫ x in annulus (z' n) (a * lam n) (b₀ * lam n), antiSelfDualEnergyDensity (e n) (A n) x)
        ≤ ∫ x in annulus (z' n) (a * lam n) (b₀ * lam n), 2 * j n 0 x :=
          integral_mono_of_nonneg (ae_of_all _ fun x => antiSelfDualEnergyDensity_nonneg _ _ x) (hint.const_mul 2)
            ((ae_restrict_iff' hmeas).2 (ae_of_all _ fun x hx => antiSelfDualEnergyDensity_le_of_jetDensityControl hn (hsub hx)))
      _ = 2 * ∫ x in annulus (z' n) (a * lam n) (b₀ * lam n), j n 0 x := integral_const_mul _ _
      _ ≤ ε := by linarith
  set x := z n + lam n • L n y with hx
  have hxz : x - z' n = lam n • L n (y - w) := by
    simp only [hx, hz'def, map_sub, smul_sub]; abel
  have ht : ‖x - z' n‖ = lam n * ‖L n (y - w)‖ := by
    rw [hxz, norm_smul, Real.norm_eq_abs, abs_of_pos hlp]
  have hlo : lam n * (c * d) ≤ ‖x - z' n‖ := by
    rw [ht]; exact mul_le_mul_of_nonneg_left (hLn (y - w)).1 hlp.le
  have hhi : ‖x - z' n‖ ≤ lam n * (Cc * d) := by
    rw [ht]; exact mul_le_mul_of_nonneg_left (hLn (y - w)).2 hlp.le
  have htp : 0 < ‖x - z' n‖ := lt_of_lt_of_le (by positivity) hlo
  have h2a : 2 * (a * lam n) ≤ ‖x - z' n‖ := by nlinarith
  have h2b : ‖x - z' n‖ ≤ b₀ * lam n / 2 := by nlinarith
  have hj := hneck (e n) (A n) (ball x₀ R₀) (j n) (z' n) (a * lam n) (b₀ * lam n) hn
    (by positivity) hbε hball hI x h2a h2b
  have hom : neckWeight θ (a * lam n) (b₀ * lam n) ‖x - z' n‖ ≤ 2 * (Cc * d / b₀) ^ θ := by
    refine neckWeight_le_two_mul_rpow hθ (by positivity) (by positivity) htp ?_ ?_
    · rw [div_le_iff₀ htp]
      have : a * lam n * b₀ ≤ Cc * d * (lam n * (c * d)) := by
        have := mul_le_mul_of_nonneg_right ha2 (by positivity : (0:ℝ) ≤ lam n * b₀)
        have e : c * Cc * d ^ 2 / b₀ * (lam n * b₀) = Cc * d * (lam n * (c * d)) := by
          field_simp
        nlinarith
      have h3 : Cc * d * (lam n * (c * d)) ≤ Cc * d * ‖x - z' n‖ :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hb₀]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      have : Cc * d / b₀ * (b₀ * lam n) = lam n * (Cc * d) := by field_simp
      rw [this]; exact hhi
  have hom0 : 0 ≤ neckWeight θ (a * lam n) (b₀ * lam n) ‖x - z' n‖ := by unfold neckWeight; positivity
  calc lam n ^ 4 * j n 0 x
      ≤ lam n ^ 4 * (C' * neckWeight θ (a * lam n) (b₀ * lam n) ‖x - z' n‖ / ‖x - z' n‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ ≤ _ := pow_four_mul_div_le_rpow_sub_four hlp hC' hc hb₀ hCc hdp hlo hom hom0

end BubbleEnergyQuantization
end MonopoleEquations
