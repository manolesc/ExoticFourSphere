import MonopoleEquations.BubblingCompactness.JetNormBoundMonotonicity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallJetBounds
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem backgroundJetBound_and_fieldJetBound_of_jetNormSq_le (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (k : ℕ) (y : RealFourSpace) (T κ : ℝ)
    (hT1 : 1 ≤ T) (hTκ : κ ≤ T) (hbg : D.BackgroundJetBound P τ (k + 4) y κ) (hΦ : ‖D.spinor y‖ ≤ κ)
    (hj : ∀ j ≤ k, D.jetNormSq P j y ≤ T ^ (2 * j + 4)) :
    D.BackgroundJetBound P τ (k + 3) y T ∧ D.FieldJetBound P (k + 2) y T ∧
    D.BackgroundJetBound P τ (k + 1 + 3) y (max T (nthRoot (2 * k + 6) (D.jetNormSq P (k + 1) y))) ∧
    D.FieldJetBound P (k + 1 + 2) y (max T (nthRoot (2 * k + 6) (D.jetNormSq P (k + 1) y))) := by
  have hT0 : 0 ≤ T := by linarith
  have hg0 := jetNormSq_nonneg P D (k + 1) y
  have hs0 := nthRoot_nonneg (2 * k + 6) hg0
  have hs := nthRoot_pow (2 * k + 6) (by omega) hg0
  refine ⟨backgroundJetBound_of_le_order P τ (backgroundJetBound_mono P τ hbg hTκ) (by omega),
    fieldJetBound_of_jetNormSq_le P τ D (k + 2) y T hT0 (hΦ.trans hTκ) (fun j hj' => hj j (by omega)),
    backgroundJetBound_of_le_order P τ (backgroundJetBound_mono P τ hbg (hTκ.trans (le_max_left _ _))) (by omega),
    fieldJetBound_of_jetNormSq_le P τ D (k + 1 + 2) y _ (hT0.trans (le_max_left _ _))
      (hΦ.trans (hTκ.trans (le_max_left _ _))) (fun j hj' => ?_)⟩
  rcases Nat.lt_or_ge j (k + 1) with h | h
  · exact (hj j (by omega)).trans (pow_le_pow_left₀ hT0 (le_max_left _ _) _)
  · have : j = k + 1 := by omega
    subst this
    have he : 2 * (k + 1) + 4 = 2 * k + 6 := by ring
    rw [he]
    calc D.jetNormSq P (k + 1) y = _ := hs.symm
      _ ≤ _ := pow_le_pow_left₀ hs0 (le_max_right _ _) _

theorem sq_le_one_add_sqrt_of_pow_eq (g sr : ℝ) (k : ℕ) (hs0 : 0 ≤ sr) (hs : sr ^ (2 * k + 6) = g) :
    sr ^ 2 ≤ 1 + √g := by
  rcases le_total sr 1 with h | h
  · have : sr ^ 2 ≤ 1 := pow_le_one₀ hs0 h
    linarith [Real.sqrt_nonneg g]
  · have h1 : sr ^ 2 ≤ sr ^ (k + 3) := pow_le_pow_right₀ h (by omega)
    have h2 : √g = sr ^ (k + 3) := by
      rw [← hs, show 2 * k + 6 = (k + 3) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
    linarith

theorem max_nthRoot_pow_le (T g : ℝ) (k : ℕ) (hT : 0 ≤ T) (hg : 0 ≤ g) :
    (max T (nthRoot (2 * k + 6) g)) ^ (2 * k + 8) ≤ (T ^ (2 * k + 8) + 2) * (1 + g * √g) := by
  have hs0 : 0 ≤ nthRoot (2 * k + 6) g := nthRoot_nonneg _ hg
  have hs : nthRoot (2 * k + 6) g ^ (2 * k + 6) = g := nthRoot_pow _ (by omega) hg
  have h1 := max_pow_le_pow_add_pow T _ hT hs0 (2 * k + 8)
  have h2 : nthRoot (2 * k + 6) g ^ (2 * k + 8) = g * nthRoot (2 * k + 6) g ^ 2 := by
    rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add, hs]
  have h3 := sq_le_one_add_sqrt_of_pow_eq g _ k hs0 hs
  have hq : 0 ≤ √g := Real.sqrt_nonneg g
  have h4 : g ≤ 1 + g * √g := by
    rcases le_total g 1 with h | h
    · nlinarith [mul_nonneg hg hq]
    · have : 1 ≤ √g := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt h
      nlinarith
  have hTp : 0 ≤ T ^ (2 * k + 8) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hg, mul_nonneg hTp (mul_nonneg hg hq)]

theorem exists_jetNormSq_succ_le_div_norm_sq [Fact GradientInteriorEstimate] [Fact JetNormSqSecondDerivLowerBound] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ)
    (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V) (R : ℝ) (hD : D.OnPuncturedBall P τ R) (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ min 1 (R / 2)) (M T κ : ℝ) (hT1 : 1 ≤ T) (hTκ : κ ≤ T)
    (hκ : D.BackgroundJetBoundOn P τ (k + 4) (ball 0 R \ {0}) κ)
    (hM : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, D.jetNormSq P k y ≤ M)
    (hj : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, ∀ j ≤ k, D.jetNormSq P j y ≤ T ^ (2 * j + 4)) :
    ∃ C, 0 < C ∧ ∀ x ∈ ball (0 : RealFourSpace) (ρ / 2) \ {0}, D.jetNormSq P (k + 1) x ≤ C / ‖x‖ ^ 2 := by
  have hR := hD.radius_pos
  have hU : D.domain = ball 0 R \ {0} := hD.domain_eq
  have hρ1 : ρ ≤ 1 := hρR.trans (min_le_left _ _)
  have hρ2 : ρ ≤ R / 2 := hρR.trans (min_le_right _ _)
  obtain ⟨K, hK⟩ := exists_frameBoundedOn_closedBall D.frame R (R / 2) hD.frame_isSmoothOn (by linarith) 1
  obtain ⟨C1, hC1, hJ1⟩ := (Fact.out : JetNormSqSecondDerivLowerBound) r s V P τ hP k 1 one_pos
  obtain ⟨C2, hC2, hJ2⟩ := (Fact.out : JetNormSqSecondDerivLowerBound) r s V P τ hP (k + 1) 1 one_pos
  obtain ⟨CS, hCS, hShi⟩ := (Fact.out : GradientInteriorEstimate) K M
    (C1 * T ^ (2 * k + 6) + C2 * (T ^ (2 * k + 8) + 2))
  refine ⟨4 * CS, by positivity, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  have hxr : ‖x‖ < ρ / 2 := mem_ball_zero_iff.1 hx.1
  have hball : ball x (‖x‖ / 2) ⊆ ball 0 ρ \ {0} := by
    intro z hz
    have hz' : dist z x < ‖x‖ / 2 := hz
    rw [dist_eq_norm] at hz'
    refine ⟨mem_ball_zero_iff.2 ?_, fun h0 => ?_⟩
    · have := norm_sub_norm_le z x
      linarith
    · rw [mem_singleton_iff.1 h0, zero_sub, norm_neg] at hz'
      linarith
  have hbR' : ball (0 : RealFourSpace) ρ \ {0} ⊆ ball 0 R \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (by linarith))
  have hbU : ball x (‖x‖ / 2) ⊆ D.domain := by rw [hU]; exact hball.trans hbR'
  have hbR : ball x (‖x‖ / 2) ⊆ ball 0 R := fun z hz => (hbR' (hball hz)).1
  have hbK : ball x (‖x‖ / 2) ⊆ closedBall 0 (R / 2) := fun z hz =>
    ball_subset_closedBall (ball_subset_ball hρ2 (hball hz).1)
  have heq : CS / (‖x‖ / 2) ^ 2 = 4 * CS / ‖x‖ ^ 2 := by field_simp; ring
  refine le_trans (hShi D.frame (D.jetNormSq P k) (D.jetNormSq P (k + 1)) (D.jetNormSq P (k + 1 + 1)) x (‖x‖ / 2)
    (by positivity) (by linarith) (isSmoothOn_mono hD.frame_isSmoothOn isOpen_ball hbR) (frameBoundedOn_mono hK hbK le_rfl)
    ((hJ1 D hD.isSmooth).1.mono hbU) ((hJ2 D hD.isSmooth).1.mono hbU) (fun y hy => ?_)) heq.le
  have hy0 := hball hy
  have hyU := hbU hy
  have hyR := hbR' hy0
  obtain ⟨hbgT, hjetT, hbg', hjet'⟩ :=
    backgroundJetBound_and_fieldJetBound_of_jetNormSq_le P τ D k y T κ hT1 hTκ (hκ y hyR).1 (hκ y hyR).2 (hj y hy0)
  have hA := (hJ1 D hD.isSmooth).2 y hyU
  have hB := (hJ2 D hD.isSmooth).2 y hyU
  have hLa := (hA.2 T hbgT hjetT).1
  have hLb := (hB.2 _ hbg' hjet').1
  have e : 2 * (k + 1) + 6 = 2 * k + 8 := by ring
  rw [e] at hLb
  have hg0 := jetNormSq_nonneg P D (k + 1) y
  have htp := max_nthRoot_pow_le T (D.jetNormSq P (k + 1) y) k (by linarith) hg0
  have hq := Real.sqrt_nonneg (D.jetNormSq P (k + 1) y)
  have hgq : 0 ≤ 1 + D.jetNormSq P (k + 1) y * √(D.jetNormSq P (k + 1) y) := by positivity
  have hT6 : 0 ≤ T ^ (2 * k + 6) := by positivity
  have hT8 : 0 ≤ T ^ (2 * k + 8) := by positivity
  refine ⟨jetNormSq_nonneg P D k y, hM y hy0, hg0, jetNormSq_nonneg P D (k + 1 + 1) y, ?_, ?_, hA.1, hB.1⟩
  · have : 0 ≤ C2 * (T ^ (2 * k + 8) + 2) := by positivity
    linarith
  · have h5 := mul_le_mul_of_nonneg_left htp hC2.le
    have h6 : 0 ≤ C1 * T ^ (2 * k + 6) * (1 + D.jetNormSq P (k + 1) y * √(D.jetNormSq P (k + 1) y)) :=
      by positivity
    nlinarith

end PuncturedBallJetBounds
end MonopoleEquations
