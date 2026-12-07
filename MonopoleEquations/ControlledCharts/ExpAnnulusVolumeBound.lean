import MonopoleEquations.ControlledCharts.ToricCellPotential
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

def expAnnulus (M : ℝ) : Set ℂ := {z | Real.exp (-M) < ‖z‖ ∧ ‖z‖ < Real.exp M}

def invNormSqIndicator (M : ℝ) (z : ℂ) : ℝ≥0∞ := (expAnnulus M).indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) z

theorem measurableSet_expAnnulus (M : ℝ) : MeasurableSet (expAnnulus M) :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

theorem measurable_invNormSqIndicator (M : ℝ) : Measurable (invNormSqIndicator M) :=
  ((measurable_norm.pow_const 2).inv.ennreal_ofReal).indicator (measurableSet_expAnnulus M)

theorem lintegral_invNormSqIndicator_le [hPI : Fact LIntegralProductFormulas] (M : ℝ) (hM : 0 ≤ M) :
    ∫⁻ z, invNormSqIndicator M z ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * π) := by
  set h : ℝ → ℝ≥0∞ := (Ioo (Real.exp (-M)) (Real.exp M)).indicator (fun r => ENNReal.ofReal r⁻¹) with hh
  have hmh : Measurable h := (measurable_inv.ennreal_ofReal).indicator measurableSet_Ioo
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have step1 : ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • invNormSqIndicator M (Complex.polarCoord.symm p) ≤
      ∫⁻ p in Complex.polarCoord.target, h p.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2 := by
    apply setLIntegral_mono ((hmh.comp measurable_fst).mul measurable_const)
    intro p hp
    show ENNReal.ofReal p.1 • invNormSqIndicator M (Complex.polarCoord.symm p) ≤ h p.1 * 1
    rw [Complex.polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases H : Real.exp (-M) < p.1 ∧ p.1 < Real.exp M
    · have hm1 : Complex.polarCoord.symm p ∈ expAnnulus M := by
        show Real.exp (-M) < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < Real.exp M
        rw [hn]; exact H
      have hm2 : p.1 ∈ Ioo (Real.exp (-M)) (Real.exp M) := H
      rw [invNormSqIndicator, Set.indicator_of_mem hm1, hh, Set.indicator_of_mem hm2, hn, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_mul hp1.le]
      apply le_of_eq; congr 1; field_simp
    · have hm1 : Complex.polarCoord.symm p ∉ expAnnulus M := by
        intro hm; apply H
        have hm' : Real.exp (-M) < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < Real.exp M := hm
        rw [hn] at hm'; exact hm'
      rw [invNormSqIndicator, Set.indicator_of_notMem hm1, smul_eq_mul, mul_zero]
      exact zero_le
  refine step1.trans ?_
  rw [Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hmh.aemeasurable measurable_const.aemeasurable]
  have e2 : ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) = ENNReal.ofReal (2 * π) := by
    rw [setLIntegral_const, one_mul, Real.volume_Ioo]; congr 1; ring
  rw [e2]
  gcongr
  calc ∫⁻ r in Ioi 0, h r ≤ ∫⁻ r, h r := setLIntegral_le_lintegral _ _
    _ = ∫⁻ r in Ioo (Real.exp (-M)) (Real.exp M), ENNReal.ofReal r⁻¹ := lintegral_indicator measurableSet_Ioo _
    _ ≤ ∫⁻ r in Icc (Real.exp (-M)) (Real.exp M), ENNReal.ofReal (1 / r) := by
        simp only [one_div]; exact lintegral_mono_set Ioo_subset_Icc_self
    _ = ENNReal.ofReal (Real.log (Real.exp M / Real.exp (-M))) :=
        hPI.out.lintegral_Icc_inv _ _ (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith))
    _ = ENNReal.ofReal (2 * M) := by
        rw [← Real.exp_sub, Real.log_exp]; congr 1; ring

theorem exists_selfInteractionTerm_add_farInteractionTerm_le [hP : Fact ProfileFunctionProperties] (A : ℝ) (hA : 1 ≤ A) : ∃ Kb : ℝ, ∀ L l₀ l₁ : ℝ, 0 < L → L / 2 ≤ l₀ →
    L / 2 ≤ l₁ → (2 * L + 2 * A)⁻¹ * (A + l₀ + l₁) < 4 / 5 →
    selfInteractionTerm A (2 * L + 2 * A)⁻¹ l₀ + selfInteractionTerm A (2 * L + 2 * A)⁻¹ l₁ + farInteractionTerm A (2 * L + 2 * A)⁻¹ (l₀ + l₁) ≤
      Kb - 4 * Real.log L := by
  obtain ⟨Mr, hMr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4 / 5)).exists_bound_of_continuousOn (f := regularizedLogSincProfile)
    (fun y hy => ((hP.out.regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩).self_of_nhds.continuousAt).continuousWithinAt)
  obtain ⟨Mk, hMk⟩ := (isCompact_Icc (a := (1 / 5 : ℝ)) (b := 1)).exists_bound_of_continuousOn (f := logSincProfile)
    (fun y hy => ((hP.out.profile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩).self_of_nhds.continuousAt).continuousWithinAt)
  refine ⟨4 * Real.log (2 * A) + 4 * Mr + 2 * Mk, fun L l₀ l₁ hL h0 h1 ht => ?_⟩
  set t := (2 * L + 2 * A)⁻¹ with ht_def
  have tpos : 0 < t := by rw [ht_def]; positivity
  have hrk : ∀ y, 0 ≤ y → y ≤ 4 / 5 → |regularizedLogSincProfile y| ≤ Mr := fun y a b => by
    have := hMr y ⟨a, b⟩; rwa [Real.norm_eq_abs] at this
  have hkf : ∀ y, 1 / 5 ≤ y → y ≤ 1 → |logSincProfile y| ≤ Mk := fun y a b => by
    have := hMk y ⟨a, b⟩; rwa [Real.norm_eq_abs] at this
  have q1 : t * A ≤ t * (A + l₀ + l₁) := by nlinarith
  have q2 : t * (A + l₀) ≤ t * (A + l₀ + l₁) := by nlinarith
  have q3 : t * (A + l₁) ≤ t * (A + l₀ + l₁) := by nlinarith
  have p0 : 0 ≤ t * A := by positivity
  have p1 : 0 ≤ t * (A + l₀) := mul_nonneg tpos.le (by linarith)
  have p2 : 0 ≤ t * (A + l₁) := mul_nonneg tpos.le (by linarith)
  have r0 := abs_le.mp (hrk (t * A) p0 (by linarith))
  have r1 := abs_le.mp (hrk (t * (A + l₀)) p1 (by linarith))
  have r2 := abs_le.mp (hrk (t * (A + l₁)) p2 (by linarith))
  have k0 := abs_le.mp (hkf (1 - t * A) (by linarith) (by linarith))
  have k1 := abs_le.mp (hkf (1 - t * (A + (l₀ + l₁))) (by rw [← add_assoc]; linarith) (by
    have : 0 ≤ t * (A + (l₀ + l₁)) := mul_nonneg tpos.le (by linarith)
    linarith))
  have hlog : ∀ l, L / 2 ≤ l → Real.log L - Real.log (2 * A) ≤ Real.log ((A + l) / A) := fun l hl => by
    rw [← Real.log_div hL.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have g0 := hlog l₀ h0
  have g1 := hlog l₁ h1
  simp only [selfInteractionTerm, farInteractionTerm]
  linarith

theorem exists_lintegral_volumeDensity_endDomain_le [Fact ProfileFunctionProperties] [hPI : Fact LIntegralProductFormulas] [hLO : Fact OrthogonalComplexStructureFacts] (c : ConstantChoice) (hA : 1 ≤ c.lengthOffset) :
    ∃ Kb : ℝ, ∀ (g : GluingData) (Cf : ℝ), 1 ≤ g.depth → (∀ x ∈ realFourSpaceToComplexPair ⁻¹' g.endDomain, potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) x ≤ Cf) →
      ∫⁻ x in realFourSpaceToComplexPair ⁻¹' g.endDomain, ENNReal.ofReal ((potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x) ≤
        ENNReal.ofReal (Real.exp (Cf + Kb) * 4) := by
  obtain ⟨Kb, hKb⟩ := exists_selfInteractionTerm_add_farInteractionTerm_le c.lengthOffset hA
  refine ⟨Kb, fun g Cf hL hpot => ?_⟩
  have hLpos : 0 < g.depth := by linarith
  obtain ⟨Le, -, hLs⟩ := hLO.out.exists_continuousLinearEquiv_complexPair
  have hmC : Measurable realFourSpaceToComplexPair := by rw [← hLs]; exact Le.symm.continuous.measurable
  set M := g.depth / 25 with hM
  set K := Real.exp (Cf + Kb) * (g.depth ^ 4)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hexp2 : ∀ z : ℂ, z ≠ 0 → Real.exp (-2 * logNorm z) = (‖z‖ ^ 2)⁻¹ := fun z hz => by
    have : -2 * logNorm z = -Real.log (‖z‖ ^ 2) := by rw [Real.log_pow, logNorm]; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  have hann : ∀ z : ℂ, z ≠ 0 → |logNorm z| < M → invNormSqIndicator M z = ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := fun z hz h => by
    have hm : z ∈ expAnnulus M := by
      have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
      have e : Real.exp (logNorm z) = ‖z‖ := Real.exp_log hz'
      obtain ⟨h1, h2⟩ := abs_lt.mp h
      show Real.exp (-M) < ‖z‖ ∧ ‖z‖ < Real.exp M
      rw [← e]; exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩
    rw [invNormSqIndicator, Set.indicator_of_mem hm]
  have point : ∀ x ∈ realFourSpaceToComplexPair ⁻¹' g.endDomain, ENNReal.ofReal ((potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x) ≤
      ENNReal.ofReal K * (invNormSqIndicator M (realFourSpaceToComplexPair x).1 * invNormSqIndicator M (realFourSpaceToComplexPair x).2) := by
    intro x hx
    have hκ : realFourSpaceToComplexPair x ∈ g.endDomain := hx
    obtain ⟨b1, b2⟩ := abs_logNorm_lt_of_mem_endDomain g hLpos _ hκ
    have n1 : (realFourSpaceToComplexPair x).1 ≠ 0 := hκ.1
    have n2 : (realFourSpaceToComplexPair x).2 ≠ 0 := hκ.2.1
    obtain ⟨-, -, -, -, -, hAdm⟩ := admissibleToricParams_cellDepths c g hA hLpos _ b1.le b2.le
    have a1 := abs_lt.mp b1
    have a2 := abs_lt.mp b2
    have hR := hKb g.depth (cellDepths g (realFourSpaceToComplexPair x) 0) (cellDepths g (realFourSpaceToComplexPair x) 1) hLpos (by rw [cellDepths_zero]; linarith)
      (by rw [cellDepths_one]; linarith) hAdm
    have hv : (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x ≤ Real.exp (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) x + cellPotential c g (realFourSpaceToComplexPair x)) := by
      have e : potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) x + cellPotential c g (realFourSpaceToComplexPair x) = Real.log ((potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x) := by
        simp only [potentialLogVolume, Function.comp_apply]; ring
      rw [e]
      have h0 : 0 ≤ (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x := inv_nonneg.2 (abs_nonneg _)
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simp
      · exact (Real.exp_log h).ge
    have hu : potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) x + cellPotential c g (realFourSpaceToComplexPair x) ≤
        (Cf + Kb) + -4 * Real.log g.depth + -2 * logNorm (realFourSpaceToComplexPair x).1 + -2 * logNorm (realFourSpaceToComplexPair x).2 := by
      have := hpot x hx
      simp only [cellPotential] at hR ⊢
      rw [show scaleParameter c g.depth = (2 * g.depth + 2 * c.lengthOffset)⁻¹ from rfl]
      linarith
    have e4 : Real.exp (-4 * Real.log g.depth) = (g.depth ^ 4)⁻¹ := by
      have : -4 * Real.log g.depth = -Real.log (g.depth ^ 4) := by rw [Real.log_pow]; push_cast; ring
      rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    have hv2 : (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x ≤ K * ((‖(realFourSpaceToComplexPair x).1‖ ^ 2)⁻¹ * (‖(realFourSpaceToComplexPair x).2‖ ^ 2)⁻¹) := by
      refine hv.trans ((Real.exp_le_exp.2 hu).trans (le_of_eq ?_))
      rw [Real.exp_add, Real.exp_add, Real.exp_add, e4, hexp2 _ n1, hexp2 _ n2, hK]; ring
    rw [hann _ n1 b1, hann _ n2 b2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal hv2
  have hmeas : Measurable fun x : RealFourSpace => ENNReal.ofReal K * (invNormSqIndicator M (realFourSpaceToComplexPair x).1 * invNormSqIndicator M (realFourSpaceToComplexPair x).2) :=
    measurable_const.mul (((measurable_invNormSqIndicator M).comp (measurable_fst.comp hmC)).mul
      ((measurable_invNormSqIndicator M).comp (measurable_snd.comp hmC)))
  have hint : ∫⁻ z, invNormSqIndicator M z ≤ ENNReal.ofReal (2 * M * (2 * π)) := by
    rw [ENNReal.ofReal_mul (by positivity)]; exact lintegral_invNormSqIndicator_le M (by positivity)
  calc ∫⁻ x in realFourSpaceToComplexPair ⁻¹' g.endDomain, ENNReal.ofReal ((potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x)
      ≤ ∫⁻ x in realFourSpaceToComplexPair ⁻¹' g.endDomain, ENNReal.ofReal K * (invNormSqIndicator M (realFourSpaceToComplexPair x).1 * invNormSqIndicator M (realFourSpaceToComplexPair x).2) :=
        setLIntegral_mono hmeas point
    _ ≤ ∫⁻ x, ENNReal.ofReal K * (invNormSqIndicator M (realFourSpaceToComplexPair x).1 * invNormSqIndicator M (realFourSpaceToComplexPair x).2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal K * ∫⁻ x, invNormSqIndicator M (realFourSpaceToComplexPair x).1 * invNormSqIndicator M (realFourSpaceToComplexPair x).2 :=
        lintegral_const_mul _ (((measurable_invNormSqIndicator M).comp (measurable_fst.comp hmC)).mul
          ((measurable_invNormSqIndicator M).comp (measurable_snd.comp hmC)))
    _ = ENNReal.ofReal K * ((∫⁻ z, invNormSqIndicator M z) * ∫⁻ z, invNormSqIndicator M z) := by
        rw [hPI.out.lintegral_complexPair_mul_eq_mul _ _ (measurable_invNormSqIndicator M) (measurable_invNormSqIndicator M)]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (2 * M * (2 * π)) * ENNReal.ofReal (2 * M * (2 * π))) := by
        gcongr
    _ = ENNReal.ofReal (K * ((2 * M * (2 * π)) * (2 * M * (2 * π)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
    _ ≤ ENNReal.ofReal (Real.exp (Cf + Kb) * 4) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hK, hM, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [inv_mul_le_iff₀ (by positivity)]
        have hpi := Real.pi_le_four
        have hL2 : g.depth ^ 2 ≤ g.depth ^ 4 := pow_le_pow_right₀ hL (by norm_num)
        have : (2 * (g.depth / 25) * (2 * π)) * (2 * (g.depth / 25) * (2 * π)) = (16 * π ^ 2 / 625) * g.depth ^ 2 := by ring
        rw [this]
        have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
        nlinarith [sq_nonneg g.depth]

end CellToricPotential
end MonopoleEquations
