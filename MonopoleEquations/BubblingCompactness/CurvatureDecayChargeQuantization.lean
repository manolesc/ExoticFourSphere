import MonopoleEquations.BubblingCompactness.TopologicalChargeDensityIntegrability
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

variable {r s : ℕ}

theorem norm_iteratedCovariantDerivAlong_fieldStrength_le [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact FieldStrengthPullbackNaturality] [Fact NegInvPullbackIsConformal]
    [Fact CurvatureGaugeCovariant] (A A₁ : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s) (hA : ContDiff ℝ ∞ A)
    (hA₁ : ContDiff ℝ ∞ A₁) (hg : IsClutchingMap g)
    (hAg : ∀ y, y ≠ 0 → A y = gaugeTransform Frame.flat g (negInvPullbackPotential A₁) y) (I : List (Fin 4)) :
    ∃ C : ℝ, ∀ i j y, ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection A) I (fun x => fieldStrength Frame.flat A x i j) y‖ ≤
      C / (1 + ‖y‖) ^ (4 + I.length) := by
  choose C hC using fun i j => exists_norm_covDeriv_fieldStrength_le_div_pow A A₁ g hA hA₁ hg hAg I i j
  refine ⟨∑ i, ∑ j, |C i j|, fun i j y =>
    le_trans (hC i j y) (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  calc C i j ≤ |C i j| := le_abs_self _
    _ ≤ ∑ j', |C i j'| := Finset.single_le_sum (f := fun j' => |C i j'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |C i' j'| := Finset.single_le_sum (f := fun i' => ∑ j', |C i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem exists_int_integral_flatTopologicalChargeDensity [Fact PuncturedBallCharacteristicIntegralNearInteger] (f : GaugeFactor r s) (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (C₀ : ℝ)
    (hC : ∀ i j y, ‖fieldStrength Frame.flat A y i j‖ ≤ C₀ / (1 + ‖y‖) ^ 4)
    (hint : Integrable (flatTopologicalChargeDensity f A)) :
    ∃ n : ℤ, (f.isRight → n = 0) ∧ ∫ y, flatTopologicalChargeDensity f A y = 8 * Real.pi ^ 2 * n := by
  obtain ⟨C, ε, hC0, hε, hE⟩ := (Fact.out : PuncturedBallCharacteristicIntegralNearInteger) r s
  set K := |C₀| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set ρ₀ := 16 * K / ε + 1 with hρ₀d
  have hρ₀ : 1 ≤ ρ₀ := by
    have : 0 ≤ 16 * K / ε := by positivity
    linarith
  let ρ : ℕ → ℝ := fun N => N + ρ₀
  have hρ1 : ∀ N, 1 ≤ ρ N := fun N => by
    have := N.cast_nonneg (α := ℝ); simp only [ρ]; linarith
  have hρpos : ∀ N, 0 < ρ N := fun N => lt_of_lt_of_le one_pos (hρ1 N)
  have hstep : ∀ N, ∃ n : ℤ, (f.isRight → n = 0) ∧
      |(∫ x in ball (0 : RealFourSpace) (ρ N), flatTopologicalChargeDensity f A x) - 8 * Real.pi ^ 2 * n| ≤
        C * (16 * K / ρ N ^ 2) ^ 2 := by
    intro N
    have hδ : 16 * K / ρ N ^ 2 ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h0 : ρ₀ ≤ ρ N := by
        have := N.cast_nonneg (α := ℝ); simp only [ρ]; linarith
      have h1 : ρ₀ ≤ ρ N ^ 2 := by nlinarith [hρ1 N]
      have h2 : 16 * K ≤ ε * ρ₀ := by
        rw [hρ₀d, mul_add, mul_div_cancel₀ _ hε.ne']; linarith
      nlinarith
    have hcurv : ∀ x ∈ annulus (0 : RealFourSpace) (ρ N / 2) (2 * ρ N), ∀ a b,
        ‖fieldStrength Frame.flat A x a b‖ ≤ (16 * K / ρ N ^ 2) / ρ N ^ 2 := by
      intro x hx a b
      have hx1 : ρ N / 2 < ‖x‖ := by
        have := hx.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
      have hp := hρpos N
      calc ‖fieldStrength Frame.flat A x a b‖ ≤ C₀ / (1 + ‖x‖) ^ 4 := hC a b x
        _ ≤ K / (1 + ‖x‖) ^ 4 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ K / (ρ N / 2) ^ 4 := div_le_div_of_nonneg_left hK0 (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 4)
        _ = (16 * K / ρ N ^ 2) / ρ N ^ 2 := by field_simp; ring
    obtain ⟨n, hn, hb⟩ := hE Empty A 0 (ρ N) (16 * K / ρ N ^ 2) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim) (hρpos N) hδ (fun j => j.elim) (fun j => j.elim)
      (fun i => i.elim) hA.contDiffOn hcurv (fun j => j.elim) f
    refine ⟨n, hn, ?_⟩
    simp only [Set.iUnion_of_empty, Set.sdiff_empty, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at hb
    exact hb
  choose n hn hb using hstep
  set L := ∫ y, flatTopologicalChargeDensity f A y with hL
  have hlim1 : Tendsto (fun N => ∫ x in ball (0 : RealFourSpace) (ρ N), flatTopologicalChargeDensity f A x) atTop (𝓝 L) := by
    have hmono : Monotone fun N : ℕ => ball (0 : RealFourSpace) (ρ N) := fun a b hab =>
      ball_subset_ball (by simp only [ρ]; have := (Nat.cast_le (α := ℝ)).2 hab; linarith)
    have hU : (⋃ N, ball (0 : RealFourSpace) (ρ N)) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine ⟨N, mem_ball_zero_iff.2 ?_⟩
      simp only [ρ]; linarith
    have h := tendsto_setIntegral_of_monotone (μ := volume) (f := flatTopologicalChargeDensity f A)
      (fun N => measurableSet_ball) hmono (by rw [hU]; exact hint.integrableOn)
    rwa [hU, setIntegral_univ] at h
  have hlim2 : Tendsto (fun N => C * (16 * K / ρ N ^ 2) ^ 2) atTop (𝓝 0) := by
    have hρt : Tendsto ρ atTop atTop :=
      tendsto_atTop_add_const_right _ ρ₀ tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N => 16 * K / ρ N ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hρt)
    have h2 := (h1.pow 2).const_mul C
    simpa using h2
  have hd : Tendsto (fun N => (∫ x in ball (0 : RealFourSpace) (ρ N), flatTopologicalChargeDensity f A x) - 8 * Real.pi ^ 2 * n N)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact hb N) hlim2
  have hlim3 : Tendsto (fun N => 8 * Real.pi ^ 2 * (n N : ℝ)) atTop (𝓝 L) := by
    have h := hlim1.sub hd
    simp only [sub_zero, sub_sub_cancel] at h
    exact h
  have hpi : (8 * Real.pi ^ 2) ≠ 0 := by positivity
  by_cases hR : f.isRight
  · have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
      refine hlim3.congr fun N => ?_
      rw [hn N hR]; simp
    have : L = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
    exact ⟨0, fun _ => rfl, by rw [this]; simp⟩
  · have hlim4 : Tendsto (fun N => (n N : ℝ)) atTop (𝓝 (L / (8 * Real.pi ^ 2))) := by
      have h := hlim3.div_const (8 * Real.pi ^ 2)
      simp only [mul_div_cancel_left₀ _ hpi] at h
      exact h
    have hcl : IsClosed (range (Int.cast : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    obtain ⟨k, hk⟩ := hcl.mem_of_tendsto hlim4 (Eventually.of_forall fun N => ⟨n N, rfl⟩)
    refine ⟨k, fun h => absurd h hR, ?_⟩
    rw [hk]; field_simp

end FieldStrengthDecayAtInfinity

open FieldStrengthDecayAtInfinity in
theorem curvatureDecayAndChargeQuantization [Fact NegInvPullbackIsConformal] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact TopologicalChargeDensityFormulas] : CurvatureDecayAndChargeQuantization := by
  intro r s A A₁ g hA hA₁ hg hAg
  have hdec := fun I => norm_iteratedCovariantDerivAlong_fieldStrength_le A A₁ g hA hA₁ hg hAg I
  obtain ⟨C₀, hC₀⟩ := hdec []
  have hC : ∀ i j y, ‖fieldStrength Frame.flat A y i j‖ ≤ C₀ / (1 + ‖y‖) ^ 4 := fun i j y => hC₀ i j y
  have hi := integrable_flatFieldStrengthNormSq A hA C₀ hC
  have hcw : ∀ f : GaugeFactor r s, ∃ n : ℤ, (f.isRight → n = 0) ∧ ∫ y, flatTopologicalChargeDensity f A y = 8 * Real.pi ^ 2 * n :=
    fun f => exists_int_integral_flatTopologicalChargeDensity f A hA C₀ hC (integrable_flatTopologicalChargeDensity f A hA hi)
  refine ⟨hdec, hi, hcw, fun hP => ?_⟩
  choose n hn hint using hcw
  refine ⟨fun f => (-(n f)).toNat, fun f hR => by simp [hn f hR], fun f => ?_⟩
  have hpt : ∀ y, factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) = -flatTopologicalChargeDensity f A y := fun y => by
    have h := ((Fact.out (p := TopologicalChargeDensityFormulas)) f (fieldStrength Frame.flat A y) (fun i j => fieldStrength_apply_swap A y i j)).1
    have h0 : selfDualComponents _ (fieldStrength Frame.flat A y) = 0 := hP y
    rw [flatTopologicalChargeDensity, h, h0]
    simp [factorNormSq, factorInner, antiSelfDualFieldStrength]
  have heq : ∫ y, factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) = -(8 * Real.pi ^ 2 * n f) := by
    simp_rw [hpt]; rw [integral_neg, hint f]
  have hnn : 0 ≤ ∫ y, factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) := integral_nonneg fun y => (factorNormSq_nonneg_and_le f _).1
  have hn0 : 0 ≤ -(n f) := by
    rw [heq] at hnn
    have hp : 0 < 8 * Real.pi ^ 2 := by positivity
    have : (n f : ℝ) ≤ 0 := by
      by_contra hc; push Not at hc; have := mul_pos hp hc; linarith
    have : n f ≤ 0 := by exact_mod_cast this
    omega
  rw [heq]
  have : (((-(n f)).toNat : ℕ) : ℝ) = -(n f : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]; push_cast; ring
  rw [this]; ring

instance instFactDecayAtInfinity
    [Fact NegInvPullbackIsConformal] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact TopologicalChargeDensityFormulas] : Fact CurvatureDecayAndChargeQuantization := ⟨curvatureDecayAndChargeQuantization⟩

end MonopoleEquations
