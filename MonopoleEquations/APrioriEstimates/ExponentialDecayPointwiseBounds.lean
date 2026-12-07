import MonopoleEquations.APrioriEstimates.ExponentialDecayCurrentFamilies
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ExponentialDecayWeight
open CutoffFieldDivergence

theorem pointwise_bounds_of_depth_region {K cs C C' t t' ε R τ f θ k ph ph' l p μ : ℝ} (hK : 0 < K) (hC' : 0 < C')
    (hcs : ∀ u, |deriv smoothTransition u| ≤ cs) (ht' : 0 < t') (ht1 : t ≤ 1) (e1 : (K + cs + 1) * t' = t) (hεt : ε ≤ t)
    (hθ : 0 ≤ θ) (hk : 0 ≤ k) (hph : 0 ≤ ph) (hl : 1 ≤ l) (hp : 0 ≤ p) (hμ0 : 0 ≤ μ) (hμ : μ ≤ K * p)
    (hin : τ ≤ R → |f| ≤ C ∧ θ ≤ C' ∧ k ≤ C' ∧ ph ≤ C' ∧ k ≤ ε ∧ ph' ≤ 2 * ε)
    (hout : R - 3 ≤ τ → (t' ^ 2)⁻¹ * (1 + θ ^ 2 + k ^ 2 + ph) ≤ l ^ 2) :
    θ * μ ≤ C' * (stepCutoff (R - 2) τ * μ) + t * (l * p) ∧ k * p ≤ t * (l * p) ∧
    θ ^ 2 + k ^ 2 + ph ≤ (2 * C' ^ 2 + C' + 1) * l ^ 2 ∧
    (stepCutoff (R - 2) τ = 0 ∨ (Real.exp (-f / 2) ≤ Real.exp (C / 2) ∧
      (Real.exp (C / 2))⁻¹ ≤ Real.exp (-f / 2) ∧ k ≤ ε ∧ ph' ≤ 2 * ε)) ∧
    |deriv smoothTransition (R - 2 + 1 - τ)| * p ≤ t * (l * p) := by
  have hcs0 : 0 ≤ cs := (abs_nonneg _).trans (hcs 0)
  have hlp : 0 ≤ l * p := by positivity
  have a1 : K * t' ≤ t := by nlinarith
  have a2 : cs * t' ≤ t := by nlinarith
  have a3 : t' ≤ t := by nlinarith
  have ht : 0 ≤ t := by linarith
  have ho := fun h => one_le_mul_and_le_mul_of_inv_sq_mul_le_sq ht' (a3.trans ht1) hph hl (hout h)
  have hc0 := stepCutoff_nonneg (R - 2) τ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total τ (R - 2) with h | h
    · rw [stepCutoff_eq_one h, one_mul]
      have := mul_le_mul_of_nonneg_right (hin (by linarith)).2.1 hμ0
      linarith [mul_nonneg ht hlp]
    · have b1 : θ * μ ≤ t' * l * (K * p) := mul_le_mul (ho (by linarith)).2.1 hμ hμ0 (by positivity)
      have b2 := mul_le_mul_of_nonneg_right a1 hlp
      have b3 : 0 ≤ C' * (stepCutoff (R - 2) τ * μ) := by positivity
      linarith
  · rcases le_total τ R with h | h
    · exact mul_le_mul ((hin h).2.2.2.2.1.trans hεt) (le_mul_of_one_le_left hp hl) hp ht
    · have b1 := mul_le_mul_of_nonneg_right (ho (by linarith)).2.2.1 hp
      have b2 := mul_le_mul_of_nonneg_right a3 hlp
      linarith
  · have l2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
    rcases le_total τ R with h | h
    · obtain ⟨-, b1, b2, b3, -⟩ := hin h
      have c1 := pow_le_pow_left₀ hθ b1 2
      have c2 := pow_le_pow_left₀ hk b2 2
      have c3 := le_mul_of_one_le_right (show 0 ≤ 2 * C' ^ 2 + C' + 1 by positivity) l2
      linarith
    · have b1 := (ho (by linarith)).2.2.2
      have : 0 ≤ (2 * C' ^ 2 + C') * l ^ 2 := by positivity
      linarith
  · rcases le_total τ R with h | h
    · obtain ⟨b0, -, -, -, b4, b5⟩ := hin h
      rw [abs_le] at b0
      refine Or.inr ⟨Real.exp_le_exp.2 (by linarith [b0.1]), ?_, b4, b5⟩
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith [b0.2])
    · exact Or.inl (stepCutoff_eq_zero (by linarith))
  · rcases le_total τ (R - 2) with h | h
    · rw [deriv_smoothTransition_eq_zero (Or.inr (by linarith)), abs_zero, zero_mul]; positivity
    · have b1 : |deriv smoothTransition (R - 2 + 1 - τ)| * p ≤ cs * (t' * l * p) :=
        mul_le_mul (hcs _) (le_mul_of_one_le_left hp (ho (by linarith)).1) hp hcs0
      have b2 := mul_le_mul_of_nonneg_right a2 hlp
      linarith

set_option maxHeartbeats 800000 in
theorem exists_weighted_normSq_le_divergence_terms [Fact DivergenceCurrentCoercivity] [Fact SelfDualCurrentDivergenceBound] [Fact NormSqDivCovariantDerivLowerBound] [Fact ChartBoundsImplyCurvatureBounds] [Fact SeedAndUnitaryGaugeReduction] [Fact AtlasPropertiesHold]
    [Fact ScalarIdentities] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (C : ℝ) :
    ∃ δ₁ > 0, ∃ m0 > 0, ∃ L > 0, ∃ K₁ Λ s : ℝ, ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω Y : Set X) (ζ : X → ℝ) (R W ε v : ℝ), S.QuantitativeControl Ω Y ζ C R W ε v →
    0 ≤ ε → ∀ (j δ₀ : ℝ) lam c α φ, ε ≤ δ₁ → S.IsCouplingBoost lam j R K₁ → S.IsUnitaryGaugeSolutionOnPositive c lam δ₀ δ₁ α φ →
    ∀ u ud : ℝ → ℝ, (∀ t, HasDerivAt u (ud t) t) → (∀ t, 0 ≤ u t) → (∀ t, R ≤ t → ud t = 0) →
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, m0 * (u (𝒜.localize S.depth a x) ^ 2 * S.unitaryGaugeNormSqDensity α φ a x) ≤
      -divergenceSmul S.metric.frameGeometry (fun p => u (S.depth p) ^ 2) (sourceCurrentFamily α φ) a x +
      Λ * divergenceSmul S.metric.frameGeometry (fun p => (u (S.depth p) * stepCutoff (R - 2) (S.depth p)) ^ 2) (nonlinearCurrentFamily S α φ) a x +
      s * divergenceSmul S.metric.frameGeometry (fun p => u (S.depth p) ^ 2) (gradNormSqFamily S φ) a x +
      L * (ud (𝒜.localize S.depth a x) ^ 2 * ‖φ a x‖ ^ 2 +
        (u (𝒜.localize S.depth a x) * stepCutoff (R - 2) (𝒜.localize S.depth a x) * ε) ^ 2) := by
  obtain ⟨δ1, hδ1, m1, hm1, K1, hK1, hD⟩ := (Fact.out : DivergenceCurrentCoercivity)
  obtain ⟨δ2, hδ2, m2, hm2, K2, hK2, hW⟩ := (Fact.out : SelfDualCurrentDivergenceBound)
  obtain ⟨δ3, hδ3, m3, hm3, K3, hK3, hP⟩ := (Fact.out : NormSqDivCovariantDerivLowerBound)
  obtain ⟨C', hC', hQ⟩ := (Fact.out : ChartBoundsImplyCurvatureBounds) C
  obtain ⟨cs, hcs0, hcs⟩ := exists_abs_deriv_smoothTransition_le
  have hE := Real.exp_pos (C / 2)
  obtain ⟨Λ, -, s, -, t, ht, m0, hm0, L, hL, ht1, hfin⟩ := exists_linear_combination_coercive hm1
    (show 0 < m2 * (Real.exp (C / 2))⁻¹ by positivity) hm3 (show 0 < K1 * (C' + 2) by positivity)
    (show 0 < 6 * K2 * Real.exp (C / 2) by positivity)
    (show 0 < K3 * (2 * C' ^ 2 + C' + 1) + 4 by positivity)
  obtain ⟨t', ht', e1⟩ : ∃ t' > 0, (K1 + cs + 1) * t' = t :=
    ⟨t / (K1 + cs + 1), by positivity, by field_simp⟩
  obtain ⟨δ, hδ, d1, d2, d3, d4⟩ : ∃ δ > 0, δ ≤ δ1 ∧ δ ≤ δ2 ∧ δ ≤ δ3 ∧ δ ≤ t :=
    ⟨min (min δ1 δ2) (min δ3 t), by positivity, by simp, by simp, by simp, by simp⟩
  refine ⟨δ, hδ, m0, hm0, L, hL, (t' ^ 2)⁻¹, Λ, s, ?_⟩
  intro X _ _ _ _ _ _ 𝒜 B S Ω Y ζ R W ε v hA hε j δ₀ lam c α φ hεδ hl hz u ud hu hu0 huR a x hx
  have hs := hz.isUnitaryGaugeSolution a
  have hle := hz.norm_le a x hx
  obtain ⟨D1, D2, D3⟩ := (hD _ _ _ _ _ _ hs).2 x hx (hle.trans d1)
  obtain ⟨W1, W2⟩ := (hW _ _ _ _ _ _ hs).2 x hx (hle.trans d2)
  have P1 := hP _ _ _ _ _ _ hs x hx (hle.trans d3)
  have hgrad := norm_covariantDeriv_norm_sq_le hs.isUnitaryGauge hx
  have hl1 := hs.one_le_lam x hx
  have hμ0 : 0 ≤ polarizedMomentMapJKNorm (φ a x) := Real.sqrt_nonneg _
  obtain ⟨H1, H2, H3, H4, H5⟩ := pointwise_bounds_of_depth_region (R := R) (τ := 𝒜.localize S.depth a x) hK1 hC' hcs ht' ht1 e1
    (hεδ.trans d4) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hl1 (norm_nonneg _) hμ0 D2
    (bounds_of_depth_pos_of_depth_le hC' hA (fun h => ⟨(hQ S hA.qualitative a x hx.1 h).2.1, fun h' =>
      ⟨((hQ S hA.qualitative a x hx.1 h).2.2.2 h').1, ((hQ S hA.qualitative a x hx.1 h).2.2.2 h').2.1⟩⟩) hx)
    (fun h => hl.bound_le_sq a x ⟨hx.1, h⟩)
  set τ := 𝒜.localize S.depth a x with hτ
  have hc0 := stepCutoff_nonneg (R - 2) τ
  have hc1 := stepCutoff_le_one (R - 2) τ
  have g1 := norm_covariantDeriv_comp_depth_le S hA.qualitative.contMDiff_depth hA.norm_deriv_depth_le_one (u := fun t => u t ^ 2) (u' := 2 * u τ * ud τ) hx
    (((hu τ).pow 2).congr_deriv (by simp)) ((le_total R τ).imp (fun h => by rw [huR τ h, mul_zero]) id)
  have g2 := norm_covariantDeriv_comp_depth_le S hA.qualitative.contMDiff_depth hA.norm_deriv_depth_le_one (u := fun t => (u t * stepCutoff (R - 2) t) ^ 2)
    (u' := 2 * (u τ * stepCutoff (R - 2) τ) * (ud τ * stepCutoff (R - 2) τ + u τ * -deriv smoothTransition (R - 2 + 1 - τ))) hx
    ((((hu τ).mul (hasDerivAt_stepCutoff (R - 2) τ)).pow 2).congr_deriv (by simp))
    ((le_total R τ).imp (fun h => by rw [stepCutoff_eq_zero (by linarith)]; simp) id)
  have b1 : |2 * u τ * ud τ| = 2 * u τ * |ud τ| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (hu0 τ))]
  have b2 : |2 * (u τ * stepCutoff (R - 2) τ) * (ud τ * stepCutoff (R - 2) τ + u τ * -deriv smoothTransition (R - 2 + 1 - τ))| ≤
      2 * u τ * stepCutoff (R - 2) τ * (|ud τ| + u τ * |deriv smoothTransition (R - 2 + 1 - τ)|) := by
    have := hu0 τ
    rw [abs_mul, abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))) (by positivity)
    · rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_right (abs_nonneg _) hc1
    · rw [abs_mul, abs_of_nonneg this, abs_neg]
  have hb : 0 ≤ 2 * u τ * |ud τ| := b1 ▸ abs_nonneg _
  rw [b1] at g1
  have sD := weighted_source_estimate (B := ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x‖) hK1 hC' ht.le (norm_nonneg _)
    (norm_nonneg _) hμ0 hc0 (hu0 τ) (abs_nonneg _) D3
    ((g1 _).trans (mul_le_mul_of_nonneg_left D1 hb)) H1 H2
  have sP := weighted_gradNormSq_estimate hm3 hK3 (by positivity) (norm_nonneg _) (norm_nonneg _) (hu0 τ) (abs_nonneg _) P1
    ((g1 _).trans (mul_le_mul_of_nonneg_left hgrad hb)) H3
  have sW := weighted_nonlinear_estimate hm2 hK2 hE ht1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hl1 hc0 hc1 (hu0 τ)
    (abs_nonneg _) (abs_nonneg _) (Real.exp_pos _).le hε (hεδ.trans d4) (hle.trans d4) W2
    ((g2 _).trans (mul_le_mul b2 W1 (norm_nonneg _) ((abs_nonneg _).trans b2))) H4 H5
  have fin := hfin _ _ _ _ _ _ _ _ _ (mul_nonneg (hu0 τ) (norm_nonneg _))
    (mul_nonneg (hu0 τ) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) sD sW sP
  rw [mul_pow |ud τ|, sq_abs] at fin
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hm0.le) fin
  have : ‖φ a x‖ ^ 2 ≤ (𝒜.localize lam a x * ‖φ a x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hl1) 2
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (u τ))
  simp only [ConformalStructureData.unitaryGaugeNormSqDensity]
  linarith

end ExponentialDecayWeight
end MonopoleEquations
