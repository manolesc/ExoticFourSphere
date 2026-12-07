import MonopoleEquations.ControlledCharts.MonomialChart
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

def toricPotential (A r t l₁ l₂ : ℝ) (x : RealFourSpace) : ℝ := 2 * Real.log (A + l₁) + 2 * Real.log (A + l₂) +
  selfInteractionTerm A t (l₁ - 1 * r * (A + l₁) * x 0) + selfInteractionTerm A t (l₂ - 1 * r * (A + l₂) * x 2) +
  farInteractionTerm A t ((l₁ - 1 * r * (A + l₁) * x 0) + (l₂ - 1 * r * (A + l₂) * x 2))

def AdmissibleToricParams (A t l₁ l₂ : ℝ) : Prop := 0 ≤ t ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ t * (A + l₁) < 4 / 5 ∧ t * (A + l₂) < 4 / 5 ∧
  t * (A + l₁ + l₂) < 4 / 5

theorem cellDepths_zero (g : GluingData) (κ : ComplexTwoSpace) : cellDepths g κ 0 = 2 * g.depth / 3 - logNorm κ.2 := by simp [cellDepths]
theorem cellDepths_one (g : GluingData) (κ : ComplexTwoSpace) : cellDepths g κ 1 = 2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2 := by simp [cellDepths]

theorem abs_logNorm_le_of_scaledLogNormRadius_le (g : GluingData) (hL : 0 < g.depth) (κ : ComplexTwoSpace) (M : ℝ) (h : g.scaledLogNormRadius κ ≤ M) :
    |logNorm κ.1| ≤ M * (g.depth / 1000) ∧ |logNorm κ.2| ≤ M * (g.depth / 1000) := by
  have hq : (0 : ℝ) < g.depth / 1000 := by positivity
  have e1 : |g.scaledLogNorm κ.1| ≤ g.scaledLogNormRadius κ := by
    simpa [GluingData.scaledLogNormRadius, Real.norm_eq_abs] using norm_fst_le ((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)
  have e2 : |g.scaledLogNorm κ.2| ≤ g.scaledLogNormRadius κ := by
    simpa [GluingData.scaledLogNormRadius, Real.norm_eq_abs] using norm_snd_le ((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)
  have k : ∀ z : ℂ, |logNorm z| = |g.scaledLogNorm z| * (g.depth / 1000) := fun z => by
    rw [GluingData.scaledLogNorm, GluingData.heightUnit, abs_div, abs_of_pos hq]; field_simp
  rw [k, k]
  exact ⟨mul_le_mul_of_nonneg_right (e1.trans h) hq.le, mul_le_mul_of_nonneg_right (e2.trans h) hq.le⟩

theorem abs_logNorm_lt_of_mem_endDomain (g : GluingData) (hL : 0 < g.depth) (κ : ComplexTwoSpace) (h : κ ∈ g.endDomain) :
    |logNorm κ.1| < g.depth / 25 ∧ |logNorm κ.2| < g.depth / 25 := by
  obtain ⟨-, -, h⟩ := h
  have hq : (0 : ℝ) < g.depth / 1000 := by positivity
  have e1 : |g.scaledLogNorm κ.1| ≤ g.scaledLogNormRadius κ := by
    simpa [GluingData.scaledLogNormRadius, Real.norm_eq_abs] using norm_fst_le ((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)
  have e2 : |g.scaledLogNorm κ.2| ≤ g.scaledLogNormRadius κ := by
    simpa [GluingData.scaledLogNormRadius, Real.norm_eq_abs] using norm_snd_le ((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)
  have k : ∀ z : ℂ, |logNorm z| = |g.scaledLogNorm z| * (g.depth / 1000) := fun z => by
    rw [GluingData.scaledLogNorm, GluingData.heightUnit, abs_div, abs_of_pos hq]; field_simp
  rw [k, k]
  have : g.depth / 25 = 40 * (g.depth / 1000) := by ring
  rw [this]
  exact ⟨mul_lt_mul_of_pos_right (e1.trans_lt h) hq, mul_lt_mul_of_pos_right (e2.trans_lt h) hq⟩

theorem admissibleToricParams_cellDepths (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hL : 0 < g.depth) (κ : ComplexTwoSpace)
    (h1 : |logNorm κ.1| ≤ g.depth / 25) (h2 : |logNorm κ.2| ≤ g.depth / 25) :
    AdmissibleToricParams c.lengthOffset (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) := by
  rw [cellDepths_zero, cellDepths_one]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have hp : 0 < 2 * g.depth + 2 * c.lengthOffset := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scaleParameter]; positivity
  · linarith
  · linarith
  · rw [scaleParameter, inv_mul_lt_iff₀ hp]; linarith
  · rw [scaleParameter, inv_mul_lt_iff₀ hp]; linarith
  · rw [scaleParameter, inv_mul_lt_iff₀ hp]; linarith

theorem cellPotential_eq (c : ConstantChoice) (g : GluingData) : cellPotential c g = fun κ => -2 * logNorm κ.1 - 2 * logNorm κ.2 +
    selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (2 * g.depth / 3 - logNorm κ.2) + selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2) +
    farInteractionTerm c.lengthOffset (scaleParameter c g.depth) ((2 * g.depth / 3 - logNorm κ.2) + (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2)) := by
  funext κ; simp only [cellPotential, cellDepths_zero, cellDepths_one]

theorem contDiffAt_logNorm_fst (κ : ComplexTwoSpace) (h : κ.1 ≠ 0) : ContDiffAt ℝ ∞ (fun κ : ComplexTwoSpace => logNorm κ.1) κ := by
  show ContDiffAt ℝ ∞ (Real.log ∘ (fun z : ℂ => ‖z‖) ∘ Prod.fst) κ
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h)).comp κ ((contDiffAt_norm ℝ h).comp κ contDiffAt_fst)

theorem contDiffAt_logNorm_snd (κ : ComplexTwoSpace) (h : κ.2 ≠ 0) : ContDiffAt ℝ ∞ (fun κ : ComplexTwoSpace => logNorm κ.2) κ := by
  show ContDiffAt ℝ ∞ (Real.log ∘ (fun z : ℂ => ‖z‖) ∘ Prod.snd) κ
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h)).comp κ ((contDiffAt_norm ℝ h).comp κ contDiffAt_snd)

theorem contDiffAt_cellPotential_of_mem_endDomain [Fact ProfileFunctionProperties] (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hL : 0 < g.depth) (κ : ComplexTwoSpace) (hκ : κ ∈ g.endDomain) :
    ContDiffAt ℝ ∞ (cellPotential c g) κ := by
  have hP := (Fact.out : ProfileFunctionProperties)
  have ⟨h1, h2, _⟩ := hκ
  obtain ⟨b1, b2⟩ := abs_logNorm_lt_of_mem_endDomain g hL κ hκ
  obtain ⟨ht, hl0, hl1, ha0, ha1, ha2⟩ := admissibleToricParams_cellDepths c g hA hL κ b1.le b2.le
  simp only [cellDepths_zero, cellDepths_one] at hl0 hl1 ha0 ha1 ha2
  have hA0 : 0 < c.lengthOffset := by linarith
  rw [cellPotential_eq]
  have a1 := contDiffAt_logNorm_fst κ h1
  have a2 := contDiffAt_logNorm_snd κ h2
  have G0 := ((hP.inv_sq_le_deriv_deriv_ownTerm c.lengthOffset (scaleParameter c g.depth) (2 * g.depth / 3 - logNorm κ.2) hA0 ht (by linarith) (by linarith)).1).self_of_nhds
  have G1 := ((hP.inv_sq_le_deriv_deriv_ownTerm c.lengthOffset (scaleParameter c g.depth) (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2) hA0 ht (by linarith)
    (by linarith)).1).self_of_nhds
  have F0 := ((hP.deriv_deriv_farTerm_nonneg c.lengthOffset (scaleParameter c g.depth) ((2 * g.depth / 3 - logNorm κ.2) + (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2)) ht
    (by linarith) (by rw [← add_assoc]; linarith)).1).self_of_nhds
  have g0 : ContDiffAt ℝ ∞ (fun κ : ComplexTwoSpace => selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (2 * g.depth / 3 - logNorm κ.2)) κ :=
    G0.comp (f := fun κ : ComplexTwoSpace => 2 * g.depth / 3 - logNorm κ.2) κ (contDiffAt_const.sub a2)
  have g1 : ContDiffAt ℝ ∞ (fun κ : ComplexTwoSpace => selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2)) κ :=
    G1.comp (f := fun κ : ComplexTwoSpace => 2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2) κ ((contDiffAt_const.sub (contDiffAt_const.mul a1)).add a2)
  have f0 : ContDiffAt ℝ ∞ (fun κ : ComplexTwoSpace =>
      farInteractionTerm c.lengthOffset (scaleParameter c g.depth) ((2 * g.depth / 3 - logNorm κ.2) + (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2))) κ :=
    F0.comp (f := fun κ : ComplexTwoSpace => (2 * g.depth / 3 - logNorm κ.2) + (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2)) κ
      ((contDiffAt_const.sub a2).add ((contDiffAt_const.sub (contDiffAt_const.mul a1)).add a2))
  exact ((((contDiffAt_const.mul a1).sub (contDiffAt_const.mul a2)).add g0).add g1).add f0

theorem isOpen_endDomain (g : GluingData) (hL : 0 < g.depth) : IsOpen g.endDomain := by
  have e : g.endDomain = (Prod.fst ⁻¹' {(0 : ℂ)}ᶜ ∩ Prod.snd ⁻¹' {(0 : ℂ)}ᶜ) ∩ g.scaledLogNormRadius ⁻¹' Iio 40 := by
    ext κ; simp [GluingData.endDomain, and_assoc]
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_
    ((isOpen_compl_singleton.preimage continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd))
    isOpen_Iio
  intro κ hκ
  apply ContinuousAt.continuousWithinAt
  show ContinuousAt (fun κ : ComplexTwoSpace => ‖((logNorm κ.1 / g.heightUnit, logNorm κ.2 / g.heightUnit) : ℝ × ℝ)‖) κ
  exact (((contDiffAt_logNorm_fst κ hκ.1).continuousAt.div_const _).prodMk ((contDiffAt_logNorm_snd κ hκ.2).continuousAt.div_const _)).norm

theorem isSmoothNear_cellPotential_of_mem_endDomain [Fact ProfileFunctionProperties] (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hL : 0 < g.depth) (κ : ComplexTwoSpace) (hκ : κ ∈ g.endDomain) :
    IsSmoothNear (cellPotential c g) κ := by
  filter_upwards [(isOpen_endDomain g hL).mem_nhds hκ] with y hy
  exact contDiffAt_cellPotential_of_mem_endDomain c g hA hL y hy

theorem pullbackPotential_cellPotential_monomialChart_eq_of_eq [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (hr : 0 < c.radius) (κ : ComplexTwoSpace) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0)
    (ha : 0 < c.lengthOffset + cellDepths g κ 0) (hb : 0 < c.lengthOffset + cellDepths g κ 1) (a b : ℝ) (ea : a = c.radius * (c.lengthOffset + cellDepths g κ 0))
    (eb : b = c.radius * (c.lengthOffset + cellDepths g κ 1)) (x : RealFourSpace) :
    volumeFormPullback (cellPotential c g) (monomialChart a b κ) (realFourSpaceToComplexPair x) =
      toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) x + 2 * Real.log (c.radius ^ 2 / 2) := by
  have hLj := (Fact.out : LogAbsDetFDerivPullbackProperties)
  have hap : 0 < a := ea ▸ mul_pos hr ha
  have hbp : 0 < b := eb ▸ mul_pos hr hb
  have hhol := isHolomorphicWithSignAt_monomialChart a b κ hap hbp h1 h2 (realFourSpaceToComplexPair x)
  have hlj : logAbsDetFDeriv (monomialChart a b κ) (realFourSpaceToComplexPair x) = 2 * logNorm (complexDerivDet (monomialChart a b κ) (realFourSpaceToComplexPair x)) :=
    ((hLj.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 _ hhol).2.2.2 rfl).1
  have n1 := monomialChart_fst_ne_zero a b κ h1 (realFourSpaceToComplexPair x)
  have n2 := monomialChart_snd_ne_zero a b κ h2 (realFourSpaceToComplexPair x)
  have hc : logNorm (complexDerivDet (monomialChart a b κ) (realFourSpaceToComplexPair x)) = Real.log (a * b / 2) + logNorm (monomialChart a b κ (realFourSpaceToComplexPair x)).1 +
      logNorm (monomialChart a b κ (realFourSpaceToComplexPair x)).2 := by
    rw [complexDerivDet_monomialChart]
    simp only [logNorm, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < a * b / 2)]
    rw [Real.log_mul (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 n1)) (norm_ne_zero_iff.2 n2),
      Real.log_mul (by positivity) (norm_ne_zero_iff.2 n1)]
  have hlog : Real.log (a * b / 2) = Real.log (c.radius ^ 2 / 2) + Real.log (c.lengthOffset + cellDepths g κ 0) +
      Real.log (c.lengthOffset + cellDepths g κ 1) := by
    have : a * b / 2 = (c.radius ^ 2 / 2) * (c.lengthOffset + cellDepths g κ 0) * (c.lengthOffset + cellDepths g κ 1) := by rw [ea, eb]; ring
    rw [this, Real.log_mul (by positivity) hb.ne', Real.log_mul (by positivity) ha.ne']
  have e1 := logNorm_monomialChart_fst a b κ h1 x
  have e2 := logNorm_monomialChart_snd a b κ h2 x
  have k0 : cellDepths g (monomialChart a b κ (realFourSpaceToComplexPair x)) 0 = cellDepths g κ 0 - 1 * c.radius * (c.lengthOffset + cellDepths g κ 0) * x 0 := by
    rw [cellDepths_zero g (monomialChart a b κ (realFourSpaceToComplexPair x)), e2, ea, cellDepths_zero g κ]; ring
  have k1 : cellDepths g (monomialChart a b κ (realFourSpaceToComplexPair x)) 1 = cellDepths g κ 1 - 1 * c.radius * (c.lengthOffset + cellDepths g κ 1) * x 2 := by
    rw [cellDepths_one g (monomialChart a b κ (realFourSpaceToComplexPair x)), e1, e2, ea, eb, cellDepths_zero, cellDepths_one]; ring
  show cellPotential c g (monomialChart a b κ (realFourSpaceToComplexPair x)) + logAbsDetFDeriv (monomialChart a b κ) (realFourSpaceToComplexPair x) = _
  rw [hlj, hc, hlog]
  simp only [cellPotential, toricPotential]
  rw [k0, k1]
  ring

theorem pullbackPotential_cellPotential_monomialChart_eq [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (hr : 0 < c.radius) (κ : ComplexTwoSpace) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0)
    (ha : 0 < c.lengthOffset + cellDepths g κ 0) (hb : 0 < c.lengthOffset + cellDepths g κ 1) (x : RealFourSpace) :
    volumeFormPullback (cellPotential c g) (monomialChart (c.radius * (c.lengthOffset + cellDepths g κ 0)) (c.radius * (c.lengthOffset + cellDepths g κ 1)) κ) (realFourSpaceToComplexPair x) =
      toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) x + 2 * Real.log (c.radius ^ 2 / 2) :=
  pullbackPotential_cellPotential_monomialChart_eq_of_eq c g hr κ h1 h2 ha hb _ _ rfl rfl x

end CellToricPotential
end MonopoleEquations
