import MonopoleEquations.NeckSplicingLimits.RemovableSingularityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PunctureDecayEstimates

theorem exists_sq_norm_le_rpow_of_sq_norm_le_div_pow_four [Fact AnnulusDecayEstimate] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {γ : Fin 4 → W →L[ℝ] W'} (hγ : IsAnticommutingSymbol γ)
    {e : Frame} {z : RealFourSpace} {R1 Kf Kb Kh κ0 M r1 : ℝ} {b : RealFourSpace → W →L[ℝ] W'} {h : RealFourSpace → W'}
    {u : RealFourSpace → W} (he : e.IsSmoothOn (ball z R1)) (hfr : FrameBoundedOn e (ball z R1) 1 Kf)
    (hu : ContDiffOn ℝ ∞ u (ball z R1 \ {z})) (hKb : 0 ≤ Kb) (hKh : 0 ≤ Kh) (hκ0 : 0 ≤ κ0)
    (hb : ∀ x ∈ ball z R1, ‖b x‖ ≤ Kb) (hh : ∀ x ∈ ball z R1, ‖h x‖ ≤ Kh)
    (heq : ∀ x ∈ ball z R1 \ {z}, firstOrderOperatorWithPotential e γ b u x = h x)
    (hlap : ∀ x ∈ ball z R1 \ {z}, ‖sumCovariantDerivSq e (0 : Connection W) u x‖ ≤
      κ0 * (1 + ‖u x‖ + √(iteratedCovariantDerivNormSq e (0 : Connection W) 1 u x)))
    (hR1 : 0 < R1) (hr1 : 0 < r1)
    (h1 : ∀ y, 0 < ‖y - z‖ → ‖y - z‖ ≤ r1 → ‖u y‖ ^ 2 ≤ M / ‖y - z‖ ^ 4) :
    ∃ ρ > 0, ∃ K, ∀ y ∈ ball z ρ \ {z}, ‖u y‖ ^ 2 ≤ K * ‖y - z‖ ^ ((2 : ℝ) - 4) := by
  obtain ⟨ε, b₀, C, hε, hb₀, hC, hdec⟩ := (Fact.out : AnnulusDecayEstimate) Kf
  have h2 := norm_le_sqrt_div_sq_of_sq_le_div_pow_four h1
  set B := Kh + κ0 with hBdef
  have hB : 0 ≤ B := by positivity
  have hq : 0 < ε / (1 + Kb + κ0) := by positivity
  set bb := min (min b₀ 1) (min (R1 / 2) (min r1 (ε / (1 + Kb + κ0)))) with hbb
  have hbb0 : 0 < bb := lt_min (lt_min hb₀ one_pos) (lt_min (by linarith) (lt_min hr1 hq))
  have hbb1 : bb ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hbb2 : bb ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hbb3 : bb ≤ R1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbb4 : bb ≤ r1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbb5 : bb ≤ ε / (1 + Kb + κ0) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbb6 : bb * (1 + Kb + κ0) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hbb5
  refine ⟨bb, hbb0, (C * (√M / bb + B)) ^ 2, ?_⟩
  rintro y ⟨hyb, hyz⟩
  have hr : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  rw [mem_ball, dist_eq_norm] at hyb
  set r := ‖y - z‖ with hrdef
  have hmain : ∀ a, 0 < a → a < r → ‖u y‖ ≤
      C * (√M * (a / r) ^ (1 / 4 : ℝ) + (√M * (r / bb) ^ (7 / 4 : ℝ) + B * r ^ (1 : ℝ))) / r ^ 2 := by
    intro a ha har
    have hab : a < bb := har.trans hyb
    have hsub : annulus z (a / 2) (2 * bb) ⊆ ball z R1 \ {z} := by
      rintro x ⟨hx1, hx2⟩
      refine ⟨ball_subset_ball (by linarith) hx1, ?_⟩
      rintro rfl
      exact hx2 (by rw [mem_closedBall, dist_self]; positivity)
    have hmet : (0 : Connection W).IsMetricOn (annulus z (a / 2) (2 * bb)) :=
      ⟨contDiffOn_const, fun x _ i v w => by simp⟩
    have hy : y ∈ annulus z a bb := ⟨by rw [mem_ball, dist_eq_norm]; exact hyb, by
      rw [mem_closedBall, dist_eq_norm, not_le]; exact har⟩
    have hsm : e.IsSmoothOn (ball z (2 * bb)) :=
      ⟨isOpen_ball, he.contDiffOn.mono (ball_subset_ball (by linarith)),
        fun x hx => he.isInvertible x (ball_subset_ball (by linarith) hx)⟩
    have hdy := hdec W W' γ e (0 : Connection W) u z a bb B 1 √M √M hγ ha hab hbb1 hB one_pos le_rfl hsm
      (fun x hx => hfr x (ball_subset_ball (by linarith) hx)) hmet (hu.mono hsub) ?_ ?_ ?_ y hy
    · exact hdy.trans_eq (by ring)
    · intro x hx
      have hxU : x ∈ ball z R1 \ {z} := hsub ⟨ball_subset_ball (by linarith) hx.1,
        fun h' => hx.2 (closedBall_subset_closedBall (by linarith) h')⟩
      have hx1 := hx.1
      have hx2 := hx.2
      rw [mem_ball, dist_eq_norm] at hx1
      rw [mem_closedBall, dist_eq_norm, not_le] at hx2
      set rx := ‖x - z‖ with hrx
      have hrx0 : 0 < rx := ha.trans hx2
      have hrx1 : rx ≤ 1 := by linarith
      have hKbr : Kb * rx ≤ ε := by nlinarith
      have hκr : κ0 * rx ≤ ε := by nlinarith
      have hκr2 : κ0 * rx ^ 2 ≤ ε := by nlinarith
      constructor
      · rw [firstOrderOperator_zero_conn_eq_sub γ e b h u x (heq x hxU)]
        have hbx : ‖b x (u x)‖ ≤ Kb * ‖u x‖ :=
          ((b x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hb x hxU.1) (norm_nonneg _))
        have h3 := mul_le_div_of_mul_le hrx0 (norm_nonneg (u x)) hKbr
        have h4 : 1 ≤ rx ^ ((1 : ℝ) - 3) := one_le_rpow_of_le_one_of_nonpos hrx0 hrx1 (by norm_num)
        have h5 := hh x hxU.1
        calc ‖h x - b x (u x)‖ ≤ ‖h x‖ + ‖b x (u x)‖ := norm_sub_le _ _
          _ ≤ ε * ‖u x‖ / rx + B * rx ^ ((1 : ℝ) - 3) := by
              have h6 : Kh ≤ B * rx ^ ((1 : ℝ) - 3) := by
                have := mul_le_mul_of_nonneg_left h4 hB
                rw [mul_one] at this
                linarith
              exact (add_le_add (h5.trans h6) (hbx.trans h3)).trans_eq (add_comm _ _)
      · have hl := hlap x hxU
        set s := √(iteratedCovariantDerivNormSq e (0 : Connection W) 1 u x)
        have hs : 0 ≤ s := Real.sqrt_nonneg _
        have h3 := mul_le_div_of_mul_le (pow_pos hrx0 2) (norm_nonneg (u x)) hκr2
        have h3' := mul_le_div_of_mul_le hrx0 hs hκr
        have h4 : 1 ≤ rx ^ ((1 : ℝ) - 4) := one_le_rpow_of_le_one_of_nonpos hrx0 hrx1 (by norm_num)
        calc ‖sumCovariantDerivSq e (0 : Connection W) u x‖ ≤ κ0 * (1 + ‖u x‖ + s) := hl
          _ ≤ ε * ‖u x‖ / rx ^ 2 + ε * s / rx + B * rx ^ ((1 : ℝ) - 4) := by
              have h6 : κ0 ≤ B * rx ^ ((1 : ℝ) - 4) := by
                have := mul_le_mul_of_nonneg_left h4 hB
                rw [mul_one] at this
                linarith
              have h7 : κ0 * (1 + ‖u x‖ + s) = κ0 + κ0 * ‖u x‖ + κ0 * s := by ring
              rw [h7]
              have h8 := add_le_add (add_le_add h6 h3) h3'
              refine h8.trans_eq ?_
              ring
    · intro x hx
      rw [← hx]
      exact h2 x (hx ▸ ha) (by rw [hx]; linarith)
    · intro x hx
      rw [← hx]
      exact h2 x (hx ▸ hbb0) (by rw [hx]; linarith)
  have hlim := le_div_sq_of_forall_small_le hr hmain
  have hrb : (r / bb) ^ (7 / 4 : ℝ) ≤ r / bb := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos hr hbb0) ((div_le_one hbb0).2 hyb.le)
      (show (1 : ℝ) ≤ 7 / 4 by norm_num)
    rwa [Real.rpow_one] at this
  have hfin : ‖u y‖ ≤ C * (√M / bb + B) / r := by
    calc ‖u y‖ ≤ C * (√M * (r / bb) ^ (7 / 4 : ℝ) + B * r ^ (1 : ℝ)) / r ^ 2 := hlim
      _ ≤ C * (√M * (r / bb) + B * r) / r ^ 2 := by
          rw [Real.rpow_one]; gcongr
      _ = C * (√M / bb + B) / r := by field_simp
  rw [rpow_two_sub_four hr]
  calc ‖u y‖ ^ 2 ≤ (C * (√M / bb + B) / r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfin 2
    _ = (C * (√M / bb + B)) ^ 2 * (1 / r ^ 2) := by ring

end PunctureDecayEstimates
end MonopoleEquations
