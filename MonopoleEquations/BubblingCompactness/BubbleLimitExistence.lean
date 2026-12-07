import MonopoleEquations.BubblingCompactness.EnergyDensityIntegralConvergence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open EnergyDensityLimit in
theorem bubbleLimitExists_of_finiteAtoms_of_decay [Fact BubbleLimitExtendsAcrossInfinity] [Fact EnergyMeasureFiniteAtoms] [Fact CurvatureDecayAndChargeQuantization] : BubbleLimitWithEnergyAtoms := by
  intro r s V _ _ _ P τ hP ι l D S E hok he hjet hpunct hbd
  have hSo : IsOpen ((↑S : Set RealFourSpace)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hfP : ∀ y ∉ (↑S : Set RealFourSpace), Tendsto (fun n => ‖selfDualFieldStrength (D n).frame (D n).potential y‖) l (𝓝 0) := by
    intro y _
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hbd (‖y‖ + 1) (ε / 2) (half_pos hε)] with n hn
    have := hn.1 y (by rw [mem_ball_zero_iff]; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  have hQ : ∀ Q ⊆ (↑S : Set RealFourSpace)ᶜ, IsCompact Q →
      ∀ᶠ n in (l : Filter ι), (∫ y in Q, (D n).fieldStrengthNormSq y) ≤ E := by
    intro Q _ hQc
    obtain ⟨R, hR⟩ := hQc.isBounded.subset_ball 0
    exact (eventually_integrableOn_and_integral_le hok hbd hR).mono fun n hn => hn.2
  obtain ⟨u, A, A₁, Φ', g, hA, hΦ', hA₁, hg, hG, hasd, hcomp, hEA⟩ :=
    (Fact.out : BubbleLimitExtendsAcrossInfinity) r s V P τ hP ι l D (↑S) E S.finite_toSet
      (fun x _ => hok x (mem_univ x)) (tendstoSmoothLocally_mono he hSo (subset_univ _)) hjet hpunct hfP hQ
  obtain ⟨-, hint, -, hq⟩ := (Fact.out : CurvatureDecayAndChargeQuantization) r s A A₁ g hA hA₁ hg hcomp
  obtain ⟨μ, -, hμ⟩ := hq hasd
  have hball : ∀ z ∈ S, z ∈ (univ : Set RealFourSpace) ∧
      ∃ R κ E', BoundedEnergyOnBall (l : Filter ι) D z R Frame.flat κ E' := by
    intro z _
    obtain ⟨ρ, hρ, hρev⟩ := hok z (mem_univ z)
    have hsub : ball z ρ ⊆ ball (0 : RealFourSpace) (‖z‖ + ρ) := by
      intro y hy
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ < ‖z‖ + ρ := by linarith
    refine ⟨mem_univ z, ρ, 1, E, ⟨hρ, flat_isSmoothOn _ isOpen_ball,
      tendstoSmoothLocally_mono he isOpen_ball (subset_univ _), ?_⟩⟩
    filter_upwards [hρev, hbd (‖z‖ + ρ) 1 one_pos, eventually_integrableOn_and_integral_le hok hbd hsub] with n h1 h2 h3
    exact ⟨h1, fun y hy => h2.1 y (hsub hy), h3.1, h3.2⟩
  have hG' : ConvergesAfterGauge P (l : Filter ι) D u ⟨univ \ ↑S, Frame.flat, A, Φ'⟩ := by
    rw [← compl_eq_univ_diff]; exact hG
  obtain ⟨m, -, hconc, hmeas⟩ := (Fact.out : EnergyMeasureFiniteAtoms) r s V P τ hP ι l D u univ S Frame.flat A
    Φ' (flat_isSmoothOn _ isOpen_univ) hA.contDiffOn hG' hball
  have hcM : ∀ f, Continuous fun y => factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) := fun f =>
    continuousOn_univ.1 (continuousOn_factorNormSq_antiSelfDualFieldStrength f (flat_isSmoothOn _ isOpen_univ) hA.contDiffOn)
  have hcen : Continuous (antiSelfDualEnergyDensity Frame.flat A) := by
    have : antiSelfDualEnergyDensity Frame.flat A = fun y => ∑ f, factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) := funext (antiSelfDualEnergyDensity_eq_sum_factorNormSq _ _)
    rw [this]; exact continuous_finsetSum _ fun f _ => hcM f
  have hen : Integrable (antiSelfDualEnergyDensity Frame.flat A) := by
    refine hint.mono' hcen.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (antiSelfDualEnergyDensity_nonneg _ _ _)]
    exact antiSelfDualEnergyDensity_flat_le A y
  have hIf : ∀ f, Integrable fun y => factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) := fun f =>
    hint.mono' (hcM f).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (factorNormSq_nonneg _ _)]; exact factorNormSq_antiSelfDualFieldStrength_flat_le f A y)
  refine ⟨⟨g, A, A₁⟩, u, Φ', m, μ, ⟨hg, hA, hA₁, hcomp, hasd⟩, hΦ', hG, hen, ?_, ?_, hconc, ?_⟩
  · show ∫ y, antiSelfDualEnergyDensity Frame.flat A y ≤ E
    exact (integral_mono hen hint fun y => antiSelfDualEnergyDensity_flat_le A y).trans hEA
  · show ∫ y, antiSelfDualEnergyDensity Frame.flat A y = _
    simp_rw [antiSelfDualEnergyDensity_eq_sum_factorNormSq]
    rw [integral_finset_sum _ (fun f _ => hIf f)]
    simp_rw [hμ]
    rw [← Finset.mul_sum]
  · intro φ hφ hs
    have hper : ∀ f, Tendsto (fun n => ∫ y, φ y * factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y)) l
        (𝓝 ((∫ y, φ y * (factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) * Frame.flat.volumeDensity y)) +
          ∑ z ∈ S, 8 * Real.pi ^ 2 * m z f * φ z)) := by
      intro f
      have hsa : HasCompactSupport fun y => |φ y| := hs.comp_left (g := abs) abs_zero
      have h1 := (hmeas φ hφ hs (subset_univ _) f).2
      have h2 := (hmeas (fun y => |φ y|) hφ.abs hsa (subset_univ _) f).2
      refine tendsto_integral_mul_of_tendstoUniformlyOn_one (h := fun n y => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y))
        (v := fun n y => (D n).frame.volumeDensity y) ?_ ?_ (tendstoUniformlyOn_volumeDensity_one he hs) h1 h2
      · filter_upwards [eventually_continuousOn_energyDensities hok hs] with n hn
        exact ⟨integrable_mul_of_hasCompactSupport hφ hs (hn.2.1 f), integrable_mul_of_hasCompactSupport hφ hs ((hn.2.1 f).mul hn.2.2),
          integrable_abs_mul_of_hasCompactSupport hφ hs ((hn.2.1 f).mul hn.2.2)⟩
      · exact Eventually.of_forall fun n y => factorNormSq_nonneg _ _
    have hsum := tendsto_finset_sum Finset.univ (fun f _ => hper f)
    have hlim : (∑ f, ((∫ y, φ y * (factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) * Frame.flat.volumeDensity y)) +
        ∑ z ∈ S, 8 * Real.pi ^ 2 * (m z f : ℝ) * φ z)) =
        (∫ y, φ y * antiSelfDualEnergyDensity Frame.flat A y) +
          ∑ z ∈ S, (8 * Real.pi ^ 2 * ∑ f, (m z f : ℝ)) * φ z := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [volumeDensity_flat, mul_one]
        rw [← integral_finset_sum _ (fun f _ => integrable_mul_of_hasCompactSupport hφ hs (hcM f).continuousOn)]
        congr 1; ext y
        rw [← Finset.mul_sum, ← antiSelfDualEnergyDensity_eq_sum_factorNormSq]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    show Tendsto _ (l : Filter ι) (𝓝 ((∫ y, φ y * antiSelfDualEnergyDensity Frame.flat A y) +
      ∑ z ∈ S, (8 * Real.pi ^ 2 * ∑ f, (m z f : ℝ)) * φ z))
    rw [← hlim]
    refine hsum.congr' ?_
    filter_upwards [eventually_continuousOn_energyDensities hok hs] with n hn
    rw [← integral_finset_sum _ (fun f _ => integrable_mul_of_hasCompactSupport hφ hs (hn.2.1 f))]
    congr 1; ext y
    rw [← Finset.mul_sum, ← antiSelfDualEnergyDensity_eq_sum_factorNormSq]

instance instFactExistsTwoChartConnectionLimit
    [Fact BubbleLimitExtendsAcrossInfinity] [Fact EnergyMeasureFiniteAtoms] [Fact CurvatureDecayAndChargeQuantization] : Fact BubbleLimitWithEnergyAtoms := ⟨bubbleLimitExists_of_finiteAtoms_of_decay⟩

end MonopoleEquations
