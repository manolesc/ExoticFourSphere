import MonopoleEquations.BubblingCompactness.JetNormBoundMonotonicity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallJetBounds
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_integral_punctured_ball_le (f : RealFourSpace → ℝ) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hf : IntegrableOn f (ball 0 R \ {0})) :
    ∃ b, 0 < b ∧ b ≤ R ∧ ∫ y in ball (0 : RealFourSpace) b \ {0}, f y ≤ ε := by
  set s : ℕ → Set RealFourSpace := fun n => ball 0 (R / (n + 1)) \ {0} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => measurableSet_ball.diff (measurableSet_singleton 0)
  have hanti : Antitone s := by
    intro m n hmn
    apply sdiff_subset_sdiff_left
    apply ball_subset_ball
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
  have hfi : ∃ n, IntegrableOn f (s n) := ⟨0, by simpa [s] using hf⟩
  have hT := tendsto_setIntegral_of_antitone hsm hanti hfi
  have hI : ⋂ n, s n = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hy : y = 0
    · exact ⟨0, fun h => h.2 hy⟩
    · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
      obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖y‖)
      refine ⟨n, fun h => ?_⟩
      have h1 := mem_ball_zero_iff.1 h.1
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
  rw [hI, Measure.restrict_empty, integral_zero_measure] at hT
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds hε)).exists
  refine ⟨R / (n + 1), by positivity, div_le_self hR.le (by linarith [n.cast_nonneg (α := ℝ)]), hn.le⟩

theorem annulus_subset_punctured_ball {a b : ℝ} (ha : 0 < a) : annulus (0 : RealFourSpace) a b ⊆ ball 0 b \ {0} := by
  rintro y ⟨hy1, hy2⟩
  refine ⟨hy1, fun h => hy2 ?_⟩
  rw [mem_singleton_iff.1 h]
  exact mem_closedBall_self ha.le

theorem mul_add_rpow_div_rpow_four_eq {a b n C δ : ℝ} (hb : 0 < b) (hn : 0 < n) (ha : a / n = n / b) :
    C * ((a / n) ^ δ + (n / b) ^ δ) / n ^ 4 = 2 * C / b ^ δ * n ^ (δ - 4) := by
  rw [ha, Real.div_rpow hn.le hb.le, Real.rpow_sub hn]
  have h4 : n ^ (4 : ℝ) = n ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast n 4
  rw [h4]
  have := Real.rpow_pos_of_pos hb δ
  have := Real.rpow_pos_of_pos hn δ
  field_simp
  ring

theorem exists_jetNormSq_zero_le_of_onPuncturedBall [Fact NeckJetPowerDecay] [Fact RemovablePointSingularitySqNorm] [Fact JetNormSqSecondDerivLowerBound] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V) (R : ℝ)
    (hD : D.OnPuncturedBall P τ R) : ∃ ρ, 0 < ρ ∧ ∃ M, ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, D.jetNormSq P 0 y ≤ M := by
  have hR := hD.radius_pos
  have hU : D.domain = ball 0 R \ {0} := hD.domain_eq
  obtain ⟨K, hK⟩ := exists_frameBoundedOn_closedBall D.frame R (R / 2) hD.frame_isSmoothOn (by linarith) 2
  obtain ⟨κ, hκ⟩ := hD.exists_backgroundJetBoundOn 3
  obtain ⟨ε, δ, hε, hδ, hδ1, hN⟩ := (Fact.out : NeckJetPowerDecay) r s V P τ hP K κ
  obtain ⟨C, hC, hN0⟩ := hN 0
  have hR1p : 0 < min 1 (R / 2) := lt_min one_pos (by linarith)
  have hR1a : min 1 (R / 2) ≤ 1 := min_le_left _ _
  have hR1b : min 1 (R / 2) ≤ R / 2 := min_le_right _ _
  have hfin : IntegrableOn (D.jetNormSq P 0) (ball 0 (min 1 (R / 2)) \ {0}) :=
    hD.integrableOn_jetNormSq.mono_set (sdiff_subset_sdiff_left (ball_subset_ball (by linarith)))
  obtain ⟨b, hb, hbR, hbint⟩ := exists_integral_punctured_ball_le (D.jetNormSq P 0) _ ε hR1p hε hfin
  have hdec : ∀ y ∈ ball (0 : RealFourSpace) (b / 2) \ {0},
      D.jetNormSq P 0 y ≤ 2 * C / b ^ δ * ‖y‖ ^ (δ - 4) := by
    rintro y ⟨hy1, hy2⟩
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy2
    have hyb : ‖y‖ < b / 2 := mem_ball_zero_iff.1 hy1
    have ha : 0 < ‖y‖ ^ 2 / b := by positivity
    have hsub' : annulus (0 : RealFourSpace) (‖y‖ ^ 2 / b) b ⊆ ball 0 R \ {0} :=
      (annulus_subset_punctured_ball ha).trans (sdiff_subset_sdiff_left (ball_subset_ball (by linarith)))
    have hsub : annulus (0 : RealFourSpace) (‖y‖ ^ 2 / b) b ⊆ D.domain := by rw [hU]; exact hsub'
    have hEn : D.energy P (annulus (0 : RealFourSpace) (‖y‖ ^ 2 / b) b) ≤ ε := by
      unfold LocalConfiguration.energy
      refine le_trans (setIntegral_mono_set
        (hfin.mono_set (sdiff_subset_sdiff_left (ball_subset_ball hbR)))
        (ae_of_all _ fun z => jetNormSq_nonneg P D 0 z) (annulus_subset_punctured_ball ha).eventuallyLE) hbint
    have h := hN0 D 0 (‖y‖ ^ 2 / b) b hD.isSmooth ha (by linarith) hsub
      (isSmoothOn_mono hD.frame_isSmoothOn isOpen_ball (ball_subset_ball (by linarith)))
      (frameBoundedOn_mono hK (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        le_rfl)
      (backgroundJetBoundOn_mono P τ hκ hsub' le_rfl) (hD.integrableOn_jetNormSq.mono_set hsub') hEn y
      (by rw [sub_zero, mul_div_assoc', div_le_iff₀ hb]; nlinarith)
      (by rw [sub_zero]; exact hyb.le)
    simp only [sub_zero, mul_zero, zero_add] at h
    rwa [mul_add_rpow_div_rpow_four_eq hb hn (by field_simp)] at h
  obtain ⟨CB, hCB, hJB⟩ := (Fact.out : JetNormSqSecondDerivLowerBound) r s V P τ hP 0 (δ / 4) (by positivity)
  have hJ := hJB D hD.isSmooth
  have hK0p : 0 ≤ 2 * C / b ^ δ := by positivity
  have hbd : ∀ y ∈ ball (0 : RealFourSpace) (b / 2) \ {0}, 0 ≤ D.jetNormSq P 0 y ∧ 0 ≤ D.jetNormSq P 1 y ∧
      D.jetNormSq P 0 y ≤ (2 * C / b ^ δ + CB * (κ ^ 6 + √(2 * C / b ^ δ))) * ‖y‖ ^ (2 * (δ / 2) - 4) ∧
      frameGradientSq D.frame (D.jetNormSq P 0) y ≤ 4 * D.jetNormSq P 0 y * D.jetNormSq P 1 y ∧
      (2 - δ / 2 / 2) * D.jetNormSq P 1 y -
        (2 * C / b ^ δ + CB * (κ ^ 6 + √(2 * C / b ^ δ))) * ‖y‖ ^ (δ / 2 - 2) *
          (1 + D.jetNormSq P 0 y) ≤ frameSumSecondDeriv D.frame (D.jetNormSq P 0) y := by
    intro y hy
    have hyR : y ∈ ball (0 : RealFourSpace) R \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball (by linarith)) hy
    have hyU : y ∈ D.domain := by rw [hU]; exact hyR
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have hn1 : ‖y‖ ≤ 1 := by have := mem_ball_zero_iff.1 hy.1; linarith
    have hf0 := jetNormSq_nonneg P D 0 y
    have hfd := hdec y hy
    have hE1 : 1 ≤ ‖y‖ ^ (δ / 2 - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn hn1 (by linarith)
    have hκ0 : 0 ≤ κ := (hκ y hyR).1.nonneg
    obtain ⟨hgr, hlap⟩ := hJ.2 y hyU
    have hsr0 : 0 ≤ nthRoot 4 (D.jetNormSq P 0 y) := nthRoot_nonneg 4 hf0
    have hsr4 : nthRoot 4 (D.jetNormSq P 0 y) ^ 4 = D.jetNormSq P 0 y := nthRoot_pow 4 (by norm_num) hf0
    have hBg : D.BackgroundJetBound P τ (0 + 3) y (max κ (nthRoot 4 (D.jetNormSq P 0 y))) :=
      backgroundJetBound_mono P τ (hκ y hyR).1 (le_max_left _ _)
    have hJet : D.FieldJetBound P (0 + 2) y (max κ (nthRoot 4 (D.jetNormSq P 0 y))) :=
      fieldJetBound_of_jetNormSq_le P τ D 2 y _ (le_trans hκ0 (le_max_left _ _))
        ((hκ y hyR).2.trans (le_max_left _ _)) (fun j hj => by
          have : j = 0 := by omega
          subst this
          calc D.jetNormSq P 0 y = nthRoot 4 (D.jetNormSq P 0 y) ^ 4 := hsr4.symm
            _ ≤ _ := pow_le_pow_left₀ hsr0 (le_max_right _ _) _)
    have hL : (2 - δ / 4) * D.jetNormSq P 1 y - CB * (max κ (nthRoot 4 (D.jetNormSq P 0 y))) ^ 6 ≤
        frameSumSecondDeriv D.frame (D.jetNormSq P 0) y := (hlap _ hBg hJet).1
    set f := D.jetNormSq P 0 y with hfdef
    set sr := nthRoot 4 f
    set t := max κ sr
    set K0 := 2 * C / b ^ δ
    set E := ‖y‖ ^ (δ / 2 - 2) with hEdef
    have ht6 : t ^ 6 ≤ κ ^ 6 + f * sr ^ 2 := by
      have := max_pow_le_pow_add_pow κ sr hκ0 hsr0 6
      have h64 : sr ^ 6 = f * sr ^ 2 := by rw [← hsr4]; ring
      linarith
    have hs2 : sr ^ 2 ≤ √K0 * E := by
      have hsq : (√K0 * E) ^ 2 = K0 * ‖y‖ ^ (δ - 4) := by
        rw [mul_pow, Real.sq_sqrt hK0p, hEdef, ← Real.rpow_mul_natCast hn.le]
        congr 2; push_cast; ring
      have h1 : (sr ^ 2) ^ 2 ≤ (√K0 * E) ^ 2 := by
        rw [hsq, ← pow_mul]; norm_num; rw [hsr4]; exact hfd
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    have hsk : 0 ≤ √K0 := Real.sqrt_nonneg _
    have h6 : 0 ≤ κ ^ 6 := by positivity
    have hE0 : 0 ≤ E := by linarith
    have hX : 0 ≤ CB * (κ ^ 6 + √K0) := by positivity
    refine ⟨hf0, jetNormSq_nonneg P D 1 y, ?_, hgr, ?_⟩
    · have hexp : (2 * (δ / 2) - 4) = δ - 4 := by ring
      rw [hexp]
      refine le_trans hfd (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hδ4 : (2 - δ / 2 / 2) = 2 - δ / 4 := by ring
      rw [hδ4]
      have hkey : CB * t ^ 6 ≤ (K0 + CB * (κ ^ 6 + √K0)) * E * (1 + f) := by
        have s1 : t ^ 6 ≤ κ ^ 6 + f * (√K0 * E) :=
          ht6.trans (by nlinarith [mul_le_mul_of_nonneg_left hs2 hf0])
        have h1 : 0 ≤ κ ^ 6 * (E - 1) := mul_nonneg h6 (by linarith)
        have h2 : 0 ≤ κ ^ 6 * E * f := by positivity
        have h3 : 0 ≤ √K0 * E := by positivity
        have s2 : κ ^ 6 + f * (√K0 * E) ≤ (κ ^ 6 + √K0) * E * (1 + f) := by nlinarith
        have h4 : 0 ≤ K0 * E * (1 + f) := by positivity
        have s3 : CB * t ^ 6 ≤ CB * ((κ ^ 6 + √K0) * E * (1 + f)) :=
          mul_le_mul_of_nonneg_left (s1.trans s2) hCB.le
        nlinarith
      linarith
  obtain ⟨ρ, M, hρ, hM⟩ := (Fact.out : RemovablePointSingularitySqNorm) D.frame (D.jetNormSq P 0) (D.jetNormSq P 1) (b / 2)
    (2 * C / b ^ δ + CB * (κ ^ 6 + √(2 * C / b ^ δ))) (δ / 2) (by positivity) (by positivity)
    (by linarith) (isSmoothOn_mono hD.frame_isSmoothOn isOpen_ball (ball_subset_ball (by linarith)))
    (hJ.1.mono (by rw [hU]; exact sdiff_subset_sdiff_left (ball_subset_ball (by linarith)))) hbd
  exact ⟨ρ, hρ, M, hM⟩

end PuncturedBallJetBounds
end MonopoleEquations
