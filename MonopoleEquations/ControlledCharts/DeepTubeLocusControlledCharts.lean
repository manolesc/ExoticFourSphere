import MonopoleEquations.ControlledCharts.TubeCoordChangeDeviation
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact MultiplicityCalculus]

theorem isControlledHolomorphicChart_of_mem_deepLocus (c : ConstantChoice) (L : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (K : Set ℂ)
    {β₀ CM δT δE CE ε₀I CI ε₀N CN Cf : ℝ}
    (hp : p ∈ c.deepLocus D) (hpK : p.2 ∈ K) (hu : tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c L)) (hraw0 : 0 ≤ tubeLogWeight c.initialDepth D p)
    (hA1 : 1 ≤ c.lengthOffset) (hr0 : 0 < c.radius) (hr1 : c.radius ≤ 1 / 10 ^ 6) (hs1nn : 0 ≤ c.initialDepth) (hs30 : 0 ≤ c.terminalDepth)
    (hβ0 : 0 < β₀) (hβ1 : β₀ ≤ 1) (hCM1 : 1 ≤ CM) (hCE : 0 ≤ CE)
    (hfactor : ∀ q : ComplexTwoSpace, ‖q.1‖ < δT → q.2 ∈ cthickening (2 * β₀) K → TubeChartFactorsAt c.parameters q)
    (hEB : ∀ (p : ComplexTwoSpace) (α β : ℝ), p.2 ∈ K → 0 ≤ α → 0 ≤ β → β ≤ 2 * β₀ / 2 → β ≤ 1 →
      ‖p.1‖ * Real.exp (2 * α) ≤ δE →
      IsSmoothWithDerivBound 20 (ball 0 2) (tubeCoordChangeDeviation c.parameters ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) (CE * (1 + (1 + α) ^ 20 * ‖p.1‖ * Real.exp (2 * α))) ∧
      ((∀ w ∈ cthickening (2 * β₀) K, tubeCoordChangeDeviation c.parameters (0, w) = 0) →
        IsSmoothWithDerivBound 20 (ball 0 2) (tubeCoordChangeDeviation c.parameters ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) (CE * ((1 + α) ^ 20 * ‖p.1‖ * Real.exp (2 * α)))))
    (hPsi0 : ∀ w ∈ cthickening (2 * β₀) K, tubeCoordChangeDeviation c.parameters (0, w) = 0)
    (hIN : InverseNearIdentityConstants ε₀I CI) (hNM : NearIdentityPullbackBounds CM ε₀N CN)
    (mbU : IsSmoothWithDerivBound 18 (ball 0 2) (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀) ∘ realFourSpaceToComplexPair) CM)
    (mbR : IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x))) -
      Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) CM)
    (mbN : ∀ j, IsSmoothWithDerivBound 13 (ball 0 2)
      (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x)).2)) CM)
    (mbP : ∀ x ∈ ball (0 : RealFourSpace) 2,
      (∀ v, CM⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀) ∘ realFourSpaceToComplexPair) x v, v⟫) ∧
      scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x) ∈ c.deepLocus D ∧
      tubeChart c.parameters D (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x)) ∈ c.enlargedRegion (scaleParameter c L) ∧
      c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x)) ∧
      ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x)))) x‖ ≤
        1 / (2 * 10 ^ 5) ∧
      ∀ j, ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β₀ (realFourSpaceToComplexPair x)).2)) x‖ ≤
        1 / (2 * 10 ^ 5))
    (hMI : ∀ q ∈ c.deepLocus D, c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D q → volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) q = c.tubeModelPotential (scaleParameter c L) D q)
    (hLA2 : ∀ q ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D q) = tubeLogWeight c.initialDepth D q ∧
      (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D q) = c.neighbourDepth D j q.2) ∧
      ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D q) = 0)
    (hdom : ∀ q ∈ c.deepLocus D, q ∈ tubeDomain c.parameters D) (hinj : InjOn (tubeChart c.parameters D) (tubeDomain c.parameters D))
    (hloc : ∀ q ∈ tubeDomain c.parameters D, IsSmoothLocalDiffeomorphAt (tubeChart c.parameters D) q)
    (hsmM : ∀ z ∈ c.enlargedRegion (scaleParameter c L), IsSmoothNear (c.potential (scaleParameter c L)) z)
    (hsmT : ∀ q ∈ c.deepLocus D, tubeChart c.parameters D q ∈ c.enlargedRegion (scaleParameter c L) → IsSmoothNear (c.tubeModelPotential (scaleParameter c L) D) q)
    (g1 : Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4)) ≤ δE)
    (g2 : 3 * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4))) < δT)
    (g3 : CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4))) ≤ β₀ / 2)
    (hCEbound : CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4))) ≤ 1)
    (g5 : 4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4))))
      ≤ ε₀I)
    (g6 : CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant *
      Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4))))) ≤ ε₀N)
    (g7 : CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant *
      Real.exp (-((c.lengthOffset + tubeLogWeight c.initialDepth D p) / 4))))) ≤ 1)
    (hbL : 1 ≤ errorZoneDepth L) (hbCM : Real.exp CM ≤ 2 * errorZoneDepth L)
    (hCc : max CN (12 ! * 2 ^ 12 * CM + 2 * CM + 3) ≤ Cf)
    (hKf : CN * CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹)) * CE * 12 ! * smoothStepDerivBound * (compositionDerivBound CM + 1) ^ 12 *
      Real.exp (c.lengthOffset / 2) * polyExpBoundConstant ≤ Cf)
    (hP0 : 0 ≤ ∏ E, (c.lengthOffset + c.depth E (tubeChart c.parameters D p))) :
    ∃ Φ, IsControlledHolomorphicChart c L (tubeChart c.parameters D p) Φ Cf (Cf * Real.exp (-(errorZoneDepth L / 4))) := by
  have hp1 := norm_fst_le_exp_neg_tubeLogWeight c D p hs1nn hp.1 hraw0
  have hP := mul_exp_radius_le_exp_mul_exp_neg (A := c.lengthOffset) hr0 hr1 (by linarith) hraw0 hp1 (norm_nonneg _)
  have hCN1 : 1 ≤ CN := hNM.2.1
  have hCI : 0 ≤ CI := hIN.2.1
  have hCc1 : 1 ≤ max CN (12 ! * 2 ^ 12 * CM + 2 * CM + 3) := hCN1.trans (le_max_left _ _)
  have hCf0 : 0 < Cf := by linarith
  have hraw1 : 1 ≤ c.lengthOffset + tubeLogWeight c.initialDepth D p := by linarith
  set a := c.lengthOffset + tubeLogWeight c.initialDepth D p with ha
  clear_value a
  set α := c.radius * a with hα
  clear_value α
  set ML := 4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) with hML
  clear_value ML
  set Z := Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4)) with hZ
  clear_value Z
  have hML0 : 0 ≤ ML := by rw [hML]; positivity
  have hαpos : 0 < α := by rw [hα]; exact mul_pos hr0 (by linarith)
  have hαa : α ≤ a := by
    have h1 : c.radius ≤ 1 := hr1.trans (by norm_num)
    rw [hα]
    calc c.radius * a ≤ 1 * a := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = a := one_mul a
  have hαA : c.radius * c.lengthOffset ≤ α := by rw [hα]; exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have hx0 : 0 ≤ ‖p.1‖ * Real.exp (2 * α) := by positivity
  have h1a : (1 + α) ^ 20 ≤ (1 + a) ^ 32 := by
    calc (1 + α) ^ 20 ≤ (1 + a) ^ 20 := pow_le_pow_left₀ (by linarith) (by linarith) 20
      _ ≤ (1 + a) ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPZ : (1 + α) ^ 20 * (‖p.1‖ * Real.exp (2 * α)) ≤ Z := by
    have hpe := one_add_pow_mul_exp_le a (by linarith)
    calc (1 + α) ^ 20 * (‖p.1‖ * Real.exp (2 * α))
        ≤ (1 + a) ^ 32 * (Real.exp (c.lengthOffset / 2) * Real.exp (-(49 / 100 * a))) :=
          mul_le_mul h1a hP hx0 (by positivity)
      _ = Real.exp (c.lengthOffset / 2) * ((1 + a) ^ 32 * Real.exp (-(49 / 100 * a))) := by ring
      _ ≤ Real.exp (c.lengthOffset / 2) * (polyExpBoundConstant * Real.exp (-(a / 4))) :=
          mul_le_mul_of_nonneg_left hpe (Real.exp_pos _).le
      _ = Z := by rw [hZ]; ring
  have hPZ' : ‖p.1‖ * Real.exp (2 * α) ≤ Z := by
    refine le_trans ?_ hPZ
    have h1 : 1 ≤ (1 + α) ^ 20 := one_le_pow₀ (by linarith)
    calc ‖p.1‖ * Real.exp (2 * α) = 1 * (‖p.1‖ * Real.exp (2 * α)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hx0
  have hEBi := (hEB p α β₀ hpK hαpos.le hβ0.le (by linarith) hβ1 (hPZ'.trans g1)).2 hPsi0
  set η := CE * ((1 + α) ^ 20 * ‖p.1‖ * Real.exp (2 * α)) with hη
  clear_value η
  have hηZ : η ≤ CE * Z := by
    rw [hη, mul_assoc ((1 + α) ^ 20)]; exact mul_le_mul_of_nonneg_left hPZ hCE
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hq : 4 * (α⁻¹ + β₀⁻¹) ≤ ML := by
    rw [hML]
    have : α⁻¹ ≤ (c.radius * c.lengthOffset)⁻¹ := inv_anti₀ (by positivity) hαA
    linarith
  have hq0 : 0 ≤ 4 * (α⁻¹ + β₀⁻¹) := by positivity
  have hsm : 4 * (α⁻¹ + β₀⁻¹) * η ≤ ε₀I := (mul_le_mul hq hηZ hη0 hML0).trans g5
  have h3P : 3 * (‖p.1‖ * Real.exp (2 * α)) < δT :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPZ' (by norm_num)) g2
  obtain ⟨G, PhE, hG0, hGk, hGm, hheq, hhol⟩ := exists_rightInverse_scaledChartCorrection c.parameters D p K (cthickening (2 * β₀) K) hαpos hβ0 hp.1 hpK
    le_rfl hfactor h3P hEBi (hηZ.trans g3) (hηZ.trans hCEbound) hIN hsm
  set εG := CI * (4 * (α⁻¹ + β₀⁻¹) * η) with hεG
  clear_value εG
  have hεG0 : 0 ≤ εG := by rw [hεG]; positivity
  have hεGZ : εG ≤ CI * (ML * (CE * Z)) := by
    rw [hεG]; exact mul_le_mul_of_nonneg_left (mul_le_mul hq hηZ hη0 hML0) hCI
  have hInst : ScaledTubeChartData c L D p α β₀ G PhE εG CM := by
    subst hα ha
    exact ⟨hαpos, hβ0, hp.1, hG0, hGk, hεG0, hεGZ.trans g7, fun y hy => (hGm y hy).1, fun y hy => (hGm y hy).2,
      hheq, hhol, hCM1, mbU, mbR, mbN, mbP, hMI, hLA2, hdom, hinj, hloc, hsmM, hsmT,
      hA1, fun j w => smoothRamp_nonneg hs1nn, hbCM, hαa, hs30⟩
  refine ⟨faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β₀, ?_⟩
  rcases hInst.modelBlendWeight_eq_zero_or_errorZoneDepth_le with hb0 | hba
  · have hch := hInst.isControlledHolomorphicChart hNM (hεGZ.trans g6) le_rfl (isSmoothWithDerivBound_zero_of_eq_zero _ hb0)
    refine isControlledHolomorphicChart_mono hch hCc (by linarith) ?_ hP0
    rw [mul_zero]; positivity
  · have hW0 : 0 ≤ switchDerivBound CM (c.lengthOffset + tubeLogWeight c.initialDepth D p) := by unfold switchDerivBound; have := norm_iteratedFDeriv_smoothStep_le.1; positivity
    have hch := hInst.isControlledHolomorphicChart hNM (hεGZ.trans g6) hW0 (hInst.isSmoothWithDerivBound_modelBlendWeight hbL)
    refine isControlledHolomorphicChart_mono hch hCc (by linarith) ?_ hP0
    rw [← ha] at hba
    have hK2 : 0 ≤ compositionDerivBound CM := by unfold compositionDerivBound innerDerivBound; positivity
    have hfb := mul_derivBound_le_mul_exp_neg_quarter CN CI ML CE (compositionDerivBound CM) a α (‖p.1‖ * Real.exp (2 * α)) c.lengthOffset (4 * (α⁻¹ + β₀⁻¹))
      (by linarith) hCI hCE hK2 (by linarith) hαpos.le hαa hx0 hP hq0 hq
    have e : CN * εG * switchDerivBound CM (c.lengthOffset + tubeLogWeight c.initialDepth D p) =
        CN * (CI * (4 * (α⁻¹ + β₀⁻¹) * (CE * ((1 + α) ^ 20 * (‖p.1‖ * Real.exp (2 * α)))))) *
          (12 ! * smoothStepDerivBound * (a * compositionDerivBound CM + 1) ^ 12) := by
      rw [hεG, hη, switchDerivBound, ← ha]; ring
    rw [e]
    refine hfb.trans ?_
    have h1 : Real.exp (-(a / 4)) ≤ Real.exp (-(errorZoneDepth L / 4)) := Real.exp_le_exp.2 (by linarith)
    exact mul_le_mul hKf h1 (Real.exp_pos _).le hCf0.le

end MonopoleEquations.TubeChartEstimates
