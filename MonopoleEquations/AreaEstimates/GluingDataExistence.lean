import MonopoleEquations.AreaEstimates.DepthParameterBounds
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.GluingParameterBounds
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem normalizedScale_smooth_odd_periodic (P : LengthIndependentData) (hG : IsNeckCoordinate P.profile P.profileInv) (hN : NeckRescalingFamilyProperties) (L : ℝ) (hl : 10 < P.baseModulus)
    (hL : 1000 * P.baseModulus ≤ L) :
    ContDiff ℝ ∞ (P.normalizedScale L) ∧ (∀ s, 0 < deriv (P.normalizedScale L) s) ∧ (∀ s, P.normalizedScale L (-s) = -P.normalizedScale L s) ∧
    (∀ s, P.normalizedScale L (s + L) = P.normalizedScale L s + 1) ∧ (∀ s, |s| ≤ 1 → |P.normalizedScale L s| ≤ 1 / 8) ∧
    ∀ s, |s - L / 2| ≤ L / 100 → |P.normalizedScale L s - 1 / 2| ≤ 1 / 8 := by
  have hl0 : 0 < P.baseModulus := by linarith
  have hLp : 0 < L := by linarith
  have hmin : min L P.baseModulus = P.baseModulus := min_eq_right (by linarith)
  obtain ⟨-, hP, -, -, hcl⟩ := hN P.profile P.profileInv hG
  have hc := (hcl L P.baseModulus hLp hl0).2.1
  have hSS : P.normalizedScale L = fun x => periodicNeckRescale P.profile P.profileInv L P.baseModulus x / P.baseModulus := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSS]
    have hf : ContDiff ℝ ∞ (fun x : ℝ => (((L, P.baseModulus) : ℝ × ℝ), x)) := contDiff_const.prodMk contDiff_id
    have := hP.contDiffOn_map.comp_contDiff hf (fun x => ⟨⟨hLp, hl0⟩, trivial⟩)
    exact this.div_const _
  · intro s
    rw [hSS, deriv_div_const]
    exact div_pos (hc s).2.2.2.1 hl0
  · intro s
    rw [hSS]; simp only
    rw [(hc s).2.2.2.2.2.1, neg_div]
  · intro s
    rw [hSS]; simp only
    have := (hc s).2.2.2.2.2.2.1 1
    simp only [Int.cast_one, one_mul] at this
    rw [this, add_div, div_self hl0.ne']
  · intro s hs
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨-, -, -, -, -, -, -, hfix, -, hPR, -⟩ := hc s
    rw [hSS]; simp only
    rw [hPR (by rw [hmin]; linarith) (by rw [hmin]; linarith), hfix (by rw [hmin]; linarith),
      abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    linarith
  · intro s hs
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨-, -, -, -, -, -, -, -, -, hPR, hhalf⟩ := hc s
    rw [hSS]; simp only
    rw [hPR (by rw [hmin]; linarith) (by rw [hmin]; linarith)]
    have h1 := hhalf (by linarith) (by linarith) (by linarith)
    have h2 : |s / L - 1 / 2| ≤ 1 / 100 := by
      rw [show s / L - 1 / 2 = (s - L / 2) / L by field_simp, abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
      linarith
    linarith

theorem eventuallyExistsGluingData [Fact NeckRescalingFamilyProperties] : EventuallyExistsGluingData := by
  intro P hstd hpc
  have hok := hstd.isAdmissible
  have hl := two_thousand_le_baseModulus P hok
  have hA := two_hundred_pi_le_collarLength P hok
  have hp := Real.pi_pos
  filter_upwards [eventually_ge_atTop (1000 * (P.baseModulus + P.collarLength P.baseBound)), eventually_ge_atTop (1000 * P.constants.parameters.neckLength)]
    with L h1 h2
  obtain ⟨s1, s2, s3, s4, s5, s₆⟩ :=
    normalizedScale_smooth_odd_periodic P hok.isNeckCoordinate (Fact.out : NeckRescalingFamilyProperties) L (by linarith) (by nlinarith)
  exact ⟨⟨P.constants.parameters, L, P.twists, P.normalizedScale L, s1, s2, s3, s4, s5, s₆⟩, rfl, ⟨hstd, ⟨hpc, h2⟩, rfl, rfl, rfl, h1⟩⟩

end MonopoleEquations.GluingParameterBounds

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem eventuallyExistsGluingData_holds [Fact NeckRescalingFamilyProperties] : EventuallyExistsGluingData := MonopoleEquations.GluingParameterBounds.eventuallyExistsGluingData
instance instFactEventuallyExistsGluingData [Fact NeckRescalingFamilyProperties] : Fact EventuallyExistsGluingData := ⟨eventuallyExistsGluingData_holds⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
