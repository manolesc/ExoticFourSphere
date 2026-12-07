import MonopoleEquations.BubblingCompactness.PuncturedLimitDensityInequalities
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedLimitDecay

theorem rpow_decay_bound_eq {C' r b δ : ℝ} (hr : 0 < r) (hb : 0 < b) :
    C' * ((r ^ 2 / b / r) ^ δ + (r / b) ^ δ) / r ^ (2 * 0 + 4) = 2 * C' / b ^ δ * r ^ (δ - 4) := by
  have h1 : r ^ 2 / b / r = r / b := by field_simp
  have h4 : r ^ (4 : ℝ) = r ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast r 4
  rw [h1, Real.div_rpow hr.le hb.le, Real.rpow_sub hr, h4]
  have : 0 < b ^ δ := Real.rpow_pos_of_pos hb δ
  field_simp
  ring

theorem exists_rpow_decay_of_holeFillingInequality [Fact AnnulusIntegralSmall] [Fact AnnulusJetDecay] [Fact JetInequalitiesRestrictLocalLimit] {ι : Type} {l : Ultrafilter ι}
    {C : ℕ → ℝ → ℝ} {e : ι → Frame} {j : ι → ℕ → RealFourSpace → ℝ} {j' : ℕ → RealFourSpace → ℝ} {z : RealFourSpace} {R : ℝ}
    {e' : Frame} {ε₁ C₁ θ : ℝ} (hR : 0 < R) (hε₁ : 0 < ε₁) (hθ : 0 < θ)
    (hBF : JetDensityFamily C (l : Filter ι) e j (ball z R) e')
    (hj : ∀ k, TendstoSmoothLocally (l : Filter ι) (ball z R \ {z}) (fun n => j n k) (j' k))
    (hH : ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), ∀ a b, 0 < a → b ≤ ρ →
      (∫ y in annulus z a b, j n 0 y) ≤ ε₁ → HoleFillingInequality (j n 0) z a b C₁ θ) :
    ∃ δ K ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ y ∈ ball z ρ \ {z}, j' 0 y ≤ K * ‖y - z‖ ^ (δ - 4) := by
  obtain ⟨ρz, hρz, hBz, E, hE⟩ := hBF.locally_jetDensityInequalities_energy_bounded z (mem_ball_self hR)
  obtain ⟨ρh, hρh, hHn⟩ := hH
  obtain ⟨ρf, hρf, K, -, hF⟩ := exists_eventually_frameBoundedOn_ball hBF.limitFrame_isSmoothOn hBF.frame_tendstoSmoothLocally (mem_ball_self hR)
  obtain ⟨κ0, hκ0⟩ := hBz 0
  obtain ⟨ε, δ, hε, hδ, -, hND⟩ := (Fact.out : AnnulusJetDecay) K κ0 C₁ θ C hθ
  obtain ⟨C', -, hND0⟩ := hND 0
  have hTS := ((Fact.out : AnnulusIntegralSmall) ι l (fun n => j n 0) (fun _ => z) (fun _ => 1)
    (fun _ => ball z ρz) E ?_ (min ε ε₁) (lt_min hε hε₁)).1
  swap
  · filter_upwards [hE, hκ0] with n hn hb
    exact ⟨one_pos, measurableSet_ball, hn.1, fun y hy => hb.nonneg 0 y hy, hn.2⟩
  obtain ⟨b0, hb0, hT⟩ := hTS
  set b := min (min b0 ρz) (min (min ρh 1) (min ρf R)) with hbdef
  have hb : 0 < b := by positivity
  have bb0 : b ≤ b0 := (min_le_left _ _).trans (min_le_left _ _)
  have bz : b ≤ ρz := (min_le_left _ _).trans (min_le_right _ _)
  have bh : b ≤ ρh := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have b1 : b ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have bf : b ≤ ρf := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have bR : b ≤ R := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, 2 * C' / b ^ δ, b / 2, hδ, by positivity, ?_⟩
  intro y hy
  have hyz : 0 < ‖y - z‖ := by
    rw [norm_pos_iff, sub_ne_zero]; exact hy.2
  have hyb : ‖y - z‖ < b / 2 := by rw [← dist_eq_norm]; exact hy.1
  have ha : 0 < ‖y - z‖ ^ 2 / b := by positivity
  have h2a : 2 * (‖y - z‖ ^ 2 / b) ≤ ‖y - z‖ := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2, mul_assoc, sq, mul_assoc]
    have : ‖y - z‖ * (2 * b⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_one hb]; linarith
    calc ‖y - z‖ * (‖y - z‖ * (2 * b⁻¹)) ≤ ‖y - z‖ * 1 :=
          mul_le_mul_of_nonneg_left this hyz.le
      _ = ‖y - z‖ := mul_one _
  have hsubA : annulus z (‖y - z‖ ^ 2 / b) b ⊆ ball z ρz := fun w hw => ball_subset_ball bz hw.1
  have hev : ∀ᶠ n in (l : Filter ι), j n 0 y ≤
      C' * ((‖y - z‖ ^ 2 / b / ‖y - z‖) ^ δ + (‖y - z‖ / b) ^ δ) / ‖y - z‖ ^ (2 * 0 + 4) := by
    filter_upwards [hT _ ha, hκ0, hF, hHn, hE] with n hTn hκn hFn hHn' hEn
    have hTn' : (∫ w in annulus z (‖y - z‖ ^ 2 / b) b0 ∩ ball z ρz, j n 0 w) ≤ min ε ε₁ := by
      simpa only [mul_one] using hTn
    have hint : IntegrableOn (j n 0) (annulus z (‖y - z‖ ^ 2 / b) b) := hEn.1.mono_set hsubA
    have hle : (∫ w in annulus z (‖y - z‖ ^ 2 / b) b, j n 0 w) ≤ min ε ε₁ := by
      refine le_trans ?_ hTn'
      apply setIntegral_mono_set
      · exact hEn.1.mono_set inter_subset_right
      · filter_upwards [ae_restrict_mem ((isOpen_ball.sdiff isClosed_closedBall).measurableSet.inter
          measurableSet_ball)] with w hw
        exact hκn.nonneg 0 w hw.2
      · exact LE.le.eventuallyLE fun w hw =>
          ⟨⟨ball_subset_ball bb0 hw.1, hw.2⟩, ball_subset_ball bz hw.1⟩
    have hFa : FrameBoundedOn (e n) (annulus z (‖y - z‖ ^ 2 / b) b) 2 K :=
      fun w hw => hFn w (ball_subset_ball bf hw.1)
    have hBa : JetDensityInequalities C 0 (e n) (annulus z (‖y - z‖ ^ 2 / b) b) κ0 (j n) :=
      ((Fact.out : JetInequalitiesRestrictLocalLimit) C 0 κ0 (e n) (j n) (ball z ρz)).1 hκn _ hsubA
        (isOpen_ball.sdiff isClosed_closedBall) 0 le_rfl κ0 le_rfl
    exact hND0 (e n) (j n) z _ b ha b1 hFa hBa hint (hle.trans (min_le_left _ _))
      (hHn' _ b ha bh (hle.trans (min_le_right _ _))) y h2a hyb.le
  have hmem : y ∈ ball z R \ {z} := ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩
  have hlim := le_of_tendsto ((hj 0).tendsto hmem) hev
  rwa [rpow_decay_bound_eq hyz hb] at hlim

end PuncturedLimitDecay
end MonopoleEquations
