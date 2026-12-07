import MonopoleEquations.BubblingCompactness.AnnulusEstimateArithmetic
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open AnnulusIntegralEstimates

theorem coupledSystemHoleFilling [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] [Fact AnnulusCurvatureEnergyBoundByEndCurvature]
    [Fact BoundedSectionEnergyEstimate] [Fact AnnulusDecayEstimate] : CoupledSystemHoleFilling := by
  intro r s K κ C
  obtain ⟨εR, CR, hεR, hCR, hEps⟩ := (Fact.out : SmallEnergyRegularity) K C
  obtain ⟨CH, hCH, hHR⟩ := (Fact.out : HigherJetRegularity) K C 1
  obtain ⟨εE, CE, hεE, hCE0, hCE⟩ := (Fact.out : AnnulusCurvatureEnergyBoundByEndCurvature) r s K
  obtain ⟨CP, hCP, hPsi⟩ := (Fact.out : BoundedSectionEnergyEstimate) K
  obtain ⟨εD, bD, CD, hεD, hbD, hCD, hChi⟩ := (Fact.out : AnnulusDecayEstimate) K
  have hrestrict : JetInequalitiesRestrictLocalLimit := Fact.out
  have hk2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have hk6 : 0 ≤ κ ^ 6 := by positivity
  set L : ℝ := 32 ^ 4 * (CR + 1) * (κ ^ 2 + 1) * (κ ^ 6 + 1) with hL
  have hL0 : 0 < L := by positivity
  set η : ℝ := min (εE ^ 2) (εD ^ 2) / 2 with hη
  have hη0 : 0 < η := div_pos (lt_min (by positivity) (by positivity)) two_pos
  have hηE : η ≤ εE ^ 2 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hηD : η ≤ εD ^ 2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set ε : ℝ := min (min εR εE) (η / L) with hεdef
  set b₀ : ℝ := min (min 1 bD) (min (η / L) (εD / (|κ| + 1))) with hb₀def
  have hε0 : 0 < ε := lt_min (lt_min hεR hεE) (div_pos hη0 hL0)
  have hb₀0 : 0 < b₀ := lt_min (lt_min one_pos hbD) (lt_min (div_pos hη0 hL0) (by positivity))
  have hεR' : ε ≤ εR := (min_le_left _ _).trans (min_le_left _ _)
  have hεE' : ε ≤ εE := (min_le_left _ _).trans (min_le_right _ _)
  have hεL : L * ε ≤ η := by
    have : ε ≤ η / L := min_le_right _ _
    rw [le_div_iff₀ hL0] at this; linarith
  have hb₀1 : b₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hbD' : b₀ ≤ bD := (min_le_left _ _).trans (min_le_right _ _)
  have hbL : L * b₀ ≤ η := by
    have : b₀ ≤ η / L := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hL0] at this; linarith
  have hbκ : (|κ| + 1) * b₀ ≤ εD := by
    have : b₀ ≤ εD / (|κ| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have c1 : 32 ^ 4 * CR * κ ^ 6 ≤ L := by
    calc 32 ^ 4 * CR * κ ^ 6 = 32 ^ 4 * CR * 1 * κ ^ 6 := by ring
      _ ≤ L := by rw [hL]; gcongr <;> linarith
  have c2 : 32 ^ 4 * CR ≤ L := by
    calc 32 ^ 4 * CR = 32 ^ 4 * CR * 1 * 1 := by ring
      _ ≤ L := by rw [hL]; gcongr <;> linarith
  have c3 : 256 * CR * κ ^ 2 * κ ^ 6 ≤ L := by
    calc 256 * CR * κ ^ 2 * κ ^ 6 ≤ 32 ^ 4 * CR * κ ^ 2 * κ ^ 6 := by gcongr; norm_num
      _ ≤ L := by rw [hL]; gcongr <;> linarith
  have c4 : 256 * CR * κ ^ 2 ≤ L := by
    calc 256 * CR * κ ^ 2 = 256 * CR * κ ^ 2 * 1 := by ring
      _ ≤ 32 ^ 4 * CR * κ ^ 2 * 1 := by gcongr; norm_num
      _ ≤ L := by rw [hL]; gcongr <;> linarith
  have hsm : 32 ^ 4 * CR * (κ ^ 6 * b₀ + ε) ≤ εE ^ 2 := by
    have d1 : 32 ^ 4 * CR * κ ^ 6 * b₀ ≤ L * b₀ := mul_le_mul_of_nonneg_right c1 hb₀0.le
    have d2 : 32 ^ 4 * CR * ε ≤ L * ε := mul_le_mul_of_nonneg_right c2 hε0.le
    linarith
  set M : ℝ := 256 * CR * (κ ^ 6 * b₀ + ε) with hMdef
  set H : ℝ := CH * (κ + 2 * M + 1) ^ 4 * (κ + 2 * M + 1 + 8) ^ 2 with hHdef
  set B : ℝ := κ * (1 + √M + √H) with hBdef
  have hM0 : 0 ≤ M := by positivity
  have hκ2M : κ ^ 2 * M ≤ εD ^ 2 := by
    have d1 : 256 * CR * κ ^ 2 * κ ^ 6 * b₀ ≤ L * b₀ := mul_le_mul_of_nonneg_right c3 hb₀0.le
    have d2 : 256 * CR * κ ^ 2 * ε ≤ L * ε := mul_le_mul_of_nonneg_right c4 hε0.le
    have : κ ^ 2 * M = 256 * CR * κ ^ 2 * κ ^ 6 * b₀ + 256 * CR * κ ^ 2 * ε := by
      rw [hMdef]; ring
    linarith
  refine ⟨ε, b₀, CE * 32 ^ 4 * CR * (1 + 2 * κ ^ 6) + CE * κ ^ 2 +
    CP * κ ^ 2 * (4 + 512 * volumeUnitBall + ε) + 3 * CD ^ 2 * volumeUnitBall * (1024 * CR * (1 + 2 * κ ^ 6) + 2 * B ^ 2),
    hε0, hb₀0, ?_⟩
  intro W W' W'' _ _ _ _ _ _ γ e A Γ ψ Γ' χ j z a b hγ ha hb he hK hsys hint hsmall
  intro a' b' h1 h2 h3
  have hκ : 0 ≤ κ := hsys.jetDensityInequalities.scale_nonneg
  have hκM : κ * √M ≤ εD := by
    calc κ * √M = √(κ ^ 2 * M) := by
          rw [Real.sqrt_mul hk2, Real.sqrt_sq hκ]
      _ ≤ √(εD ^ 2) := Real.sqrt_le_sqrt hκ2M
      _ = εD := Real.sqrt_sq hεD.le
  have hκb : κ * b₀ ≤ εD := by
    have : κ * b₀ ≤ (|κ| + 1) * b₀ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self κ]) hb₀0.le
    linarith
  have ha' : 0 < a' := by linarith
  have hb' : 0 < b' := by linarith
  have hnn : ∀ y ∈ annulus z a b, 0 ≤ j 0 y := fun y hy => hsys.jetDensityInequalities.nonneg 0 y hy
  have hS1 : annulus z (a' / 16) a' ⊆ annulus z a b := annulus_subset_annulus h1 (by linarith)
  have hS2 : annulus z b' (16 * b') ⊆ annulus z a b := annulus_subset_annulus (by linarith) h3
  have E1n : 0 ≤ ∫ y in annulus z (a' / 16) a', j 0 y :=
    setIntegral_nonneg (measurableSet_annulus _ _ _) fun y hy => hnn y (hS1 hy)
  have E2n : 0 ≤ ∫ y in annulus z b' (16 * b'), j 0 y :=
    setIntegral_nonneg (measurableSet_annulus _ _ _) fun y hy => hnn y (hS2 hy)
  have hmain := integral_energy_annulus_le hrestrict hEps hHR hCE hPsi hChi hεE hCR.le hCH.le hCP.le hCD hεR' hεE'
    hε0.le hsm hMdef hHdef hκM hκb hbD' hb₀1 hγ hb he hK hsys hint hsmall ha' h1 h2 h3
  have hfin := le_mul_add_add_mul_of_le E1n E2n hb' (by linarith) hCE0.le hCR.le hCP.le hε0.le
    (show 0 ≤ B by positivity) hmain
  rw [Real.rpow_one]
  linarith

instance instFactPunctureEstimates
    [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] [Fact AnnulusCurvatureEnergyBoundByEndCurvature] [Fact BoundedSectionEnergyEstimate]
    [Fact AnnulusDecayEstimate] : Fact CoupledSystemHoleFilling := ⟨coupledSystemHoleFilling⟩

end MonopoleEquations
