import MonopoleEquations.BubblingCompactness.ChargeDensityAsDivergence
open scoped ContDiff Topology
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace TopologicalCurrentDivergence
variable {r s : ℕ}

theorem setIntegral_flatTopologicalChargeDensity_sub_eq_zero (Ω K : Set RealFourSpace) (A A' : GaugePotential r s) (f : GaugeFactor r s) (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hA' : ContDiffOn ℝ ∞ A' Ω) (hE : EqOn A A' (Ω \ K)) :
    ∫ x in Ω, (flatTopologicalChargeDensity f A x - flatTopologicalChargeDensity f A' x) = 0 := by
  classical
  have h2 : ∀ B : GaugePotential r s, ContDiffOn ℝ ∞ B Ω → ∀ y ∈ Ω, ContDiffAt ℝ 2 B y := fun B hB y hy =>
    (hB.contDiffAt (hΩ.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  let G : Fin 4 → RealFourSpace → ℝ := fun i y => if y ∈ Ω then factorCurrent f A i y - factorCurrent f A' i y else 0
  have hl1 : ∀ y ∈ Ω, ∀ i, G i =ᶠ[𝓝 y] fun z => factorCurrent f A i z - factorCurrent f A' i z := fun y hy i =>
    Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => by
      show (if z ∈ Ω then factorCurrent f A i z - factorCurrent f A' i z else 0) = _
      rw [if_pos hz]
  have hO : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  have hc0 : ∀ z ∈ Ω \ K, ∀ i, factorCurrent f A i z = factorCurrent f A' i z := fun z hz i =>
    factorCurrent_congr_of_eventuallyEq f A A' z (Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw => hE hw) i
  have hl2 : ∀ y ∉ K, ∀ i, G i =ᶠ[𝓝 y] fun _ => 0 := fun y hy i =>
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by
      by_cases hzΩ : z ∈ Ω
      · show (if z ∈ Ω then factorCurrent f A i z - factorCurrent f A' i z else 0) = 0
        rw [if_pos hzΩ, hc0 z ⟨hzΩ, hz⟩ i, sub_self]
      · show (if z ∈ Ω then factorCurrent f A i z - factorCurrent f A' i z else 0) = 0
        rw [if_neg hzΩ]
  have hGs : ∀ i, ContDiff ℝ 1 (G i) := fun i => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ Ω
    · exact ((factorCurrent_contDiffAt f A y (h2 A hA y hy) i).sub
        (factorCurrent_contDiffAt f A' y (h2 A' hA' y hy) i)).congr_of_eventuallyEq (hl1 y hy i)
    · exact contDiffAt_const.congr_of_eventuallyEq (hl2 y (fun h => hy (hKΩ h)) i)
  have hGc : ∀ i, HasCompactSupport (G i) := fun i =>
    HasCompactSupport.intro hK fun y hy => (hl2 y hy i).eq_of_nhds
  have hdiv : ∀ y, 2 * ∑ i, partialDeriv (G i) i y = if y ∈ Ω then flatTopologicalChargeDensity f A y - flatTopologicalChargeDensity f A' y else 0 := by
    intro y
    by_cases hy : y ∈ Ω
    · rw [if_pos hy, flatTopologicalChargeDensity_eq_sum_partialDeriv f A y (h2 A hA y hy), flatTopologicalChargeDensity_eq_sum_partialDeriv f A' y (h2 A' hA' y hy), ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold partialDeriv
      rw [(hl1 y hy i).fderiv_eq, fderiv_fun_sub
        ((factorCurrent_contDiffAt f A y (h2 A hA y hy) i).differentiableAt (by norm_num))
        ((factorCurrent_contDiffAt f A' y (h2 A' hA' y hy) i).differentiableAt (by norm_num))]
      rfl
    · rw [if_neg hy]
      have : ∀ i, partialDeriv (G i) i y = 0 := fun i => by
        unfold partialDeriv; rw [(hl2 y (fun h => hy (hKΩ h)) i).fderiv_eq]; simp
      simp [this]
  have e1 : ∫ x in Ω, (flatTopologicalChargeDensity f A x - flatTopologicalChargeDensity f A' x) = ∫ x in Ω, 2 * ∑ i, partialDeriv (G i) i x :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx => by rw [hdiv x, if_pos hx]
  have e2 : ∫ x in Ω, 2 * ∑ i, partialDeriv (G i) i x = ∫ x, 2 * ∑ i, partialDeriv (G i) i x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hdiv x, if_neg hx]
  rw [e1, e2, integral_const_mul, integral_finsetSum _ fun i _ => integrable_partialDeriv _ (hGs i) (hGc i) i]
  rw [Finset.sum_eq_zero fun i _ => integral_partialDeriv_eq_zero _ (hGs i) (hGc i) i, mul_zero]

end TopologicalCurrentDivergence

theorem flatChargeInvariantUnderCompactVariation : FlatChargeInvariantUnderCompactVariation := fun _ _ Ω K A A' f hΩ hK hKΩ hA hA' hE =>
  TopologicalCurrentDivergence.setIntegral_flatTopologicalChargeDensity_sub_eq_zero Ω K A A' f hΩ hK hKΩ hA hA' hE

instance instFactFlatChargeInvariantUnderCompactVariation : Fact FlatChargeInvariantUnderCompactVariation := ⟨flatChargeInvariantUnderCompactVariation⟩

end MonopoleEquations
