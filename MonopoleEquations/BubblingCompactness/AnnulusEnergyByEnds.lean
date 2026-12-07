import MonopoleEquations.BubblingCompactness.AnnulusEnergyAdjacentAnnuli
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open AnnulusChargeEstimates

theorem annulusEnergyBound_of_regularity [Fact FieldEpsilonRegularity] [Fact SpinorAnnulusEnergyBound] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] :
    AnnulusJetEnergyBoundByEnds := by
  intro r s V _ _ _ P τ hP K κ
  obtain ⟨εR, CR, hεR, hCR, hEps⟩ := (Fact.out : FieldEpsilonRegularity) r s V P τ hP K
  obtain ⟨CΦ, hCΦ, hPhi⟩ := (Fact.out : SpinorAnnulusEnergyBound) r s V P τ hP K κ
  obtain ⟨CE, εE, hCE, hεE, hEnds⟩ := (Fact.out : PuncturedBallCharacteristicIntegralNearInteger) r s
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = 4096 * K ^ 4 * CR := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * K ^ 4 := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = 3 * (1 + momentMapBound P τ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨vol, hvol⟩ : ∃ vol : ℝ, vol = volume.real (ball (0 : RealFourSpace) 1) := ⟨_, rfl⟩
  have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have hvol₀ : 0 ≤ vol := by rw [hvol]; exact measureReal_nonneg
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 = min (εE ^ 2) (1 / (CE + 1)) := ⟨_, rfl⟩
  have ht0pos : 0 < t0 := by rw [ht0]; exact lt_min (by positivity) (by positivity)
  have ht0a : t0 ≤ εE ^ 2 := by rw [ht0]; exact min_le_left _ _
  have ht0b : t0 * (CE + 1) ≤ 1 := by
    have : t0 ≤ 1 / (CE + 1) := by rw [ht0]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℝ, b0 = min 1 (t0 / (2 * (M0 * κ ^ 6 + 1))) := ⟨_, rfl⟩
  have hb0pos : 0 < b0 := by rw [hb0]; exact lt_min one_pos (by positivity)
  have hb0t : b0 * (2 * (M0 * κ ^ 6 + 1)) ≤ t0 := by
    have : b0 ≤ t0 / (2 * (M0 * κ ^ 6 + 1)) := by rw [hb0]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min εR 1) (min (t0 / (2 * (M0 + 1))) (1 / (Kc + 1))) :=
    ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]; exact lt_min (lt_min hεR one_pos) (lt_min (by positivity) (by positivity))
  have hεR' : ε ≤ εR := by rw [hε]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := by rw [hε]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεt : ε * (2 * (M0 + 1)) ≤ t0 := by
    have : ε ≤ t0 / (2 * (M0 + 1)) := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hεK : ε * (Kc + 1) ≤ 1 := by
    have : ε ≤ 1 / (Kc + 1) := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hcard0 : (0 : ℝ) ≤ Fintype.card (GaugeFactor r s) := by positivity
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = Kc * Fintype.card (GaugeFactor r s) * CE * M0 := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = Kc * (2 * Kc * Cp * κ ^ 4) * 256 * vol +
      Kc * Fintype.card (GaugeFactor r s) * CE * M0 * 2 * κ ^ 6 + 4 * CΦ := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  refine ⟨ε, Ca + Cb + 1 / b0 + 1, hεpos, by positivity, ?_⟩
  intro D z a b hok ha hab hb hU he hK hbg hint hEW
  have hb0' : 0 < b := ha.trans_le hab
  have hE0 : 0 ≤ D.energy P (annulus z (a / 16) a) + D.energy P (annulus z b (16 * b)) :=
    add_nonneg (energy_nonneg P D _) (energy_nonneg P D _)
  by_cases hbb : b0 < b
  · have h1 : D.energy P (annulus z a b) ≤ ε :=
      (energy_le_energy_of_subset P D hint (annulus_subset_annulus (by linarith) (by linarith))).trans hEW
    have h4 : 1 ≤ b / b0 := (one_le_div hb0pos).2 hbb.le
    have h5 : b / b0 ≤ (Ca + Cb + 1 / b0 + 1) * b := by
      rw [div_eq_mul_one_div b b0, mul_comm b]
      exact mul_le_mul_of_nonneg_right (by linarith) hb0'.le
    have h6 := mul_nonneg (by positivity : (0 : ℝ) ≤ Ca + Cb + 1 / b0 + 1) hE0
    linarith
  · push_neg at hbb
    have hb6 : b ^ 6 ≤ b := pow_le_of_le_one hb0'.le (by linarith) (by norm_num)
    have hκ6 : 0 ≤ M0 * κ ^ 6 := by positivity
    have hX : M0 * (κ ^ 6 * b ^ 6 + ε) ≤ t0 := by
      have := mul_le_mul_of_nonneg_left (hb6.trans hbb) hκ6
      nlinarith
    have hs1 : M0 * (κ ^ 6 * b ^ 6 + ε) ≤ εE ^ 2 := hX.trans ht0a
    have hs2 : CE * (M0 * (κ ^ 6 * b ^ 6 + ε)) < 1 := by
      have := mul_le_mul_of_nonneg_left hX hCE.le
      nlinarith
    have hs3 : Kc * ε < 1 := by nlinarith
    have hmc := energy_annulus_le_energy_adjacent_annuli (Fact.out : FieldStrengthPullbackNaturality) P τ hEps hCR hPhi hEnds hCE hεE hM0 hKc hCp hvol
      D z a b hok ha hab hb hU he hK hbg hint hEW hεR' hε1 hs1 hs2 hs3
    rw [← hCb, ← hCa] at hmc
    have hib : 0 ≤ 1 / b0 := by positivity
    have h7 := mul_le_mul_of_nonneg_right (by linarith : Ca ≤ Ca + Cb + 1 / b0 + 1) hE0
    have h8 := mul_le_mul_of_nonneg_right (by linarith : Cb ≤ Ca + Cb + 1 / b0 + 1) hb0'.le
    linarith

instance instFactAnnulusEnergyBound
    [Fact FieldEpsilonRegularity] [Fact SpinorAnnulusEnergyBound] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] : Fact AnnulusJetEnergyBoundByEnds :=
  ⟨annulusEnergyBound_of_regularity⟩

end MonopoleEquations
