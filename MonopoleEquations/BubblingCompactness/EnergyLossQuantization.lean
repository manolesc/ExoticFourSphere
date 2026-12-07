import MonopoleEquations.BubblingCompactness.FactorEnergyAtomQuantization
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

theorem energyLossQuantized_of_ingredients [Fact LimitMeasureSingleAtom] [Fact GaugeInvariantsConverge] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] [Fact EquationsPassToSmoothLimit]
    [Fact TendstoSmoothLocallyProperties] [Fact TopologicalChargeDensityFormulas] : EnergyLossQuantizedInBall := by
  intro r s V _ _ _ P τ hP ι l D g z R e' κ E A' Φ' hB hA' hG
  choose k mM hkR hmM hP1 hM1 hW using fun f =>
    exists_atom_tendsto_integral_factorNormSq P τ hP l D g z R e' κ E A' Φ' hB hA' hG f
  refine ⟨k, hkR, ?_, fun φ hφ K hK hKc hφ0 f => ?_⟩
  · intro hk0 ε hε
    have hR := hB.radius_pos
    have he' := hB.frame_isSmoothOn
    have hm0 : ∀ f, mM f = 0 := fun f => by rw [hmM f, hk0 f]; simp
    obtain ⟨hvol, -⟩ := tendstoSmoothLocally_volumeDensity_and_coframe P hP l (ball z R) (fun n => (D n).frame) e' he' hB.tendsto_frame
    have hρ0 : 0 < R / 2 := by positivity
    have hK0 : IsCompact (closedBall z (R / 2)) := isCompact_closedBall z (R / 2)
    have hK0U : closedBall z (R / 2) ⊆ ball z R := closedBall_subset_ball (by linarith)
    have hv' := continuousOn_volumeDensity he'
    obtain ⟨x1, hx1, hmin⟩ := hK0.exists_isMinOn ⟨z, mem_closedBall_self hρ0.le⟩ (hv'.mono hK0U)
    set c := e'.volumeDensity x1 / 2 with hcdef
    have hc : 0 < c := by have := volumeDensity_pos he' (hK0U hx1); positivity
    have hvn : ∀ᶠ n in (l : Filter ι), ∀ x ∈ closedBall z (R / 2), c ≤ (D n).frame.volumeDensity x := by
      filter_upwards [eventually_norm_sub_lt_of_tendstoUniformlyOn (tendstoUniformlyOn_of_tendstoSmoothLocally hvol hK0U hK0) hc] with n hn x hx
      have h1 := hn x hx
      rw [Real.norm_eq_abs, abs_lt] at h1
      have h2 : e'.volumeDensity x1 ≤ e'.volumeDensity x := hmin hx
      linarith
    obtain ⟨Cv, -, hCv⟩ := exists_abs_le_of_continuousOn_isCompact hK0 (hv'.mono hK0U)
    choose CP hCP0 hCP using fun f : GaugeFactor r s => exists_abs_le_of_continuousOn_isCompact hK0 ((continuousOn_factorNormSq_selfDualFieldStrength f he' hA').mono hK0U)
    choose CM hCM0 hCM using fun f : GaugeFactor r s => exists_abs_le_of_continuousOn_isCompact hK0 ((continuousOn_factorNormSq_antiSelfDualFieldStrength f he' hA').mono hK0U)
    set Ct := ∑ f, (CP f * Cv + CM f * Cv) * unitBallVolume with hCt
    obtain ⟨ρ, hρ, -, hCρ⟩ := exists_radius_mul_sq_le_and_mul_pow_four_le (ρ0 := R / 2) (B := 0) (K := Ct) hρ0 hε
      (by positivity : 0 < c * ε / 2)
    have hρR : ρ ∈ Ioo 0 R := ⟨hρ.1, by linarith [hρ.2]⟩
    have hbK : ball z ρ ⊆ closedBall z (R / 2) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le)
    have hlim := tendsto_finsetSum Finset.univ fun f _ => (hP1 f ρ hρR).add (hM1 f ρ hρR)
    set L := ∑ f ∈ Finset.univ, ((∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y) +
      ((∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y) + mM f)) with hLdef
    have hL : L ≤ c * ε / 2 := by
      refine le_trans ?_ hCρ
      rw [hLdef, hCt, Finset.sum_mul]
      refine Finset.sum_le_sum fun f _ => ?_
      rw [hm0 f, add_zero]
      have a1 : |∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y| ≤ CP f * Cv * (ρ ^ 4 * unitBallVolume) :=
        abs_integral_ball_le hρ.1.le fun y hy => by
        rw [abs_mul]; exact mul_le_mul (hCP f y (hbK hy)) (hCv y (hbK hy)) (abs_nonneg _) (hCP0 f)
      have a2 : |∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y| ≤ CM f * Cv * (ρ ^ 4 * unitBallVolume) :=
        abs_integral_ball_le hρ.1.le fun y hy => by
        rw [abs_mul]; exact mul_le_mul (hCM f y (hbK hy)) (hCv y (hbK hy)) (abs_nonneg _) (hCM0 f)
      have b1 := le_abs_self (∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y)
      have b2 := le_abs_self (∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y)
      linarith
    have hev := hlim.eventually_lt_const (show L < L + c * ε / 2 by have := mul_pos hc hε; linarith)
    refine ⟨ρ, hρR, ?_⟩
    filter_upwards [hev, hvn, hB.eventually_isSmooth_and_bounded] with n hn hvn' hok
    have hen : (D n).frame.IsSmoothOn (ball z R) := hok.1.frame_isSmoothOn
    have hAn : ContDiffOn ℝ ∞ (D n).potential (ball z R) := hok.1.potential_contDiffOn
    have hcb : closedBall z ρ ⊆ ball z R := closedBall_subset_ball (by linarith [hρ.2])
    have hi : ∀ w : RealFourSpace → ℝ, ContinuousOn w (ball z R) →
        IntegrableOn (fun y => w y * (D n).frame.volumeDensity y) (ball z ρ) := fun w hw =>
      (((hw.mul (continuousOn_volumeDensity hen)).mono hcb).integrableOn_compact (isCompact_closedBall z ρ)).mono_set
        ball_subset_closedBall
    have hiP := fun f => hi _ (continuousOn_factorNormSq_selfDualFieldStrength f hen hAn)
    have hiM := fun f => hi _ (continuousOn_factorNormSq_antiSelfDualFieldStrength f hen hAn)
    have hsum : (∫ y in ball z ρ, ∑ f, (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y +
        factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)) =
        ∑ f, ((∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) +
          ∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) := by
      have h := integral_finsetSum (μ := volume.restrict (ball z ρ)) Finset.univ
        (f := fun f y => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y +
          factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) (fun f _ => (hiP f).add (hiM f))
      beta_reduce at h
      rw [h]
      exact Finset.sum_congr rfl fun f _ => integral_add (hiP f) (hiM f)
    have hint2 : IntegrableOn (fun y => ∑ f, (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y +
        factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)) (ball z ρ) :=
      integrable_finsetSum _ fun f _ => (hiP f).add (hiM f)
    have hFi : IntegrableOn (D n).fieldStrengthNormSq (ball z ρ) :=
      hok.2.2.1.mono_set (ball_subset_ball (by linarith [hρ.2]))
    calc (∫ y in ball z ρ, (D n).fieldStrengthNormSq y)
        ≤ ∫ y in ball z ρ, c⁻¹ * ∑ f, (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y +
            factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) := by
          refine setIntegral_mono_on hFi (hint2.const_mul _) measurableSet_ball fun y hy => ?_
          have hy' := hvn' y (hbK hy)
          show ∑ i, ∑ j, ‖fieldStrength (D n).frame (D n).potential y i j‖ ^ 2 ≤ _
          rw [sum_norm_sq_fieldStrength_eq_sum_factorNormSq, Finset.mul_sum]
          refine Finset.sum_le_sum fun f _ => ?_
          have h0 : 0 ≤ factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) + factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) :=
            add_nonneg (factorNormSq_nonneg _ _) (factorNormSq_nonneg _ _)
          have h1 : 1 ≤ c⁻¹ * (D n).frame.volumeDensity y := by
            rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hy'
          calc factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) + factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y)
              ≤ (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) + factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y)) *
                  (c⁻¹ * (D n).frame.volumeDensity y) := le_mul_of_one_le_right h0 h1
            _ = _ := by ring
      _ = c⁻¹ * ∑ f, ((∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) +
            ∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) := by
          rw [integral_const_mul, hsum]
      _ ≤ c⁻¹ * (c * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
          have hn' : ∑ f, ((∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) +
              ∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y) < L + c * ε / 2 := hn
          linarith
      _ = ε := by field_simp
  · obtain ⟨h1, h2⟩ := hW f φ hφ K hK hKc hφ0
    refine ⟨h1, ?_⟩
    rw [hmM f] at h2
    exact h2

end EnergyAtomQuantization

theorem energyLossQuantized [Fact LimitMeasureSingleAtom] [Fact GaugeInvariantsConverge] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] [Fact EquationsPassToSmoothLimit]
    [Fact TendstoSmoothLocallyProperties] [Fact TopologicalChargeDensityFormulas] : EnergyLossQuantizedInBall := EnergyAtomQuantization.energyLossQuantized_of_ingredients

instance instFactEnergyLossQuantized
    [Fact LimitMeasureSingleAtom] [Fact GaugeInvariantsConverge] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] [Fact EquationsPassToSmoothLimit]
    [Fact TendstoSmoothLocallyProperties] [Fact TopologicalChargeDensityFormulas] : Fact EnergyLossQuantizedInBall := ⟨energyLossQuantized⟩

end MonopoleEquations
