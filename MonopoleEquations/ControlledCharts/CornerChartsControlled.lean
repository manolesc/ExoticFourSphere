import MonopoleEquations.ControlledCharts.EventuallyEqSmoothnessBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isControlledHolomorphicChart_cornerChart [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact MultiplicityCalculus]
    (c : ConstantChoice) (hc : CornerChartHypotheses c) (CT Kb Gb : ℝ) (hCT : 1 ≤ CT) (hKb0 : 0 ≤ Kb) (hGb0 : 0 ≤ Gb)
    (hTor : ∀ (t l₁ l₂ m₁ m₂ : ℝ) (b : Bool), 0 ≤ t → 0 ≤ l₁ → 0 ≤ l₂ → m₁ ∈ Icc (1 : ℝ) 2 →
      m₂ ∈ Icc (1 : ℝ) 2 → t * (c.lengthOffset + l₁) < 4 / 5 → t * (c.lengthOffset + l₂) < 4 / 5 → (b → t * (c.lengthOffset + l₁ + l₂) < 4 / 5) →
      IsSmoothWithDerivBound 18 (ball 0 2) (toricPotential c.lengthOffset c.radius t l₁ l₂ m₁ m₂ b) CT ∧
        ∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, CT⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (toricPotential c.lengthOffset c.radius t l₁ l₂ m₁ m₂ b) x v, v⟫)
    (κ : TubeFace → Fin 3 → ℝ)
    (hκ : ∀ (D : TubeFace) (j : Fin 3), ∀ (t : ℝ) (z : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      c.terminalDepth + 1 ≤ -(faceMultiplicity D * logNorm z.1) → c.terminalDepth + 1 ≤ -(neighborFaceMultiplicity D j * logNorm z.2) →
      volumeFormPullback (c.potential t) (cornerChart c.parameters D j) z = κ D j - 2 * logNorm z.1 - 2 * logNorm z.2 + selfInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) +
        selfInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2)) + if cornerInTriangle D j then farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1) + -(neighborFaceMultiplicity D j * logNorm z.2))
          else farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) + farInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2)))
    (hKb : ∀ D j, |κ D j + 4 * Real.log c.radius| ≤ Kb)
    (hGb : ∀ (b : Bool) (i : Fin 4), ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j ≤ 12,
      ‖iteratedFDeriv ℝ j (logBoxDepth (if b then 2 else 1) c.radius i) x‖ ≤ Gb)
    (L : ℝ) (hL : 0 < L)
    (hoz : ∀ u ∈ c.enlargedRegion (scaleParameter c L), (∀ D, 2 * errorZoneDepth L < c.depth D u → AnalyticAt ℂ (tubeChart c.parameters D) (tubeChartInv c.parameters D u)) →
      c.gluedStructureMap L (complexPairToRealFourSpace u) = 1 ∧ c.gluedMetricOperator L (complexPairToRealFourSpace u) = complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∧
        (complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators → c.gluedLogVolume L (complexPairToRealFourSpace u) = potentialLogVolume (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u)))
    (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (hp : DeepCornerPoint c D j z) (hu : cornerChart c.parameters D j z ∈ c.potentialDomain (scaleParameter c L)) :
    IsControlledHolomorphicChart c L (cornerChart c.parameters D j z) (cornerExpChart c D j z) (9 + CT + Kb + Gb) 0 := by
  have ht : 0 ≤ scaleParameter c L := by unfold scaleParameter; apply inv_nonneg.2; linarith [hc.admissibleConstants.one_le_lengthOffset]
  have h0 := hp.cornerChart_depths_at_center hc
  have hA := hc.admissibleConstants.one_le_lengthOffset; have hs1 := hc.admissibleConstants.one_le_initialDepth; have hs3 := hc.terminalDepth_nonneg
  have hl1 : 0 ≤ -(faceMultiplicity D * logNorm z.1) := by linarith [hp.lt_neg_faceMultiplicity_mul_logNorm_fst]
  have hl2 : 0 ≤ -(neighborFaceMultiplicity D j * logNorm z.2) := by linarith [hp.lt_neg_neighborFaceMultiplicity_mul_logNorm_snd]
  have hlu1 : c.depth D (cornerChart c.parameters D j z) = -(faceMultiplicity D * logNorm z.1) := h0.2.1
  have hlu2 : c.depth (neighborFace D j) (cornerChart c.parameters D j z) = -(neighborFaceMultiplicity D j * logNorm z.2) := h0.2.2.1
  obtain ⟨hT1, hT2⟩ := hTor (scaleParameter c L) _ _ (faceMultiplicity D) (neighborFaceMultiplicity D j) (cornerInTriangle D j) ht hl1 hl2 ⟨(one_le_faceMultiplicity_and_le_two D).1, (one_le_faceMultiplicity_and_le_two D).2⟩
    ⟨(one_le_neighborFaceMultiplicity_and_le_two D j).1, (one_le_neighborFaceMultiplicity_and_le_two D j).2⟩ (by rw [← hlu1]; exact (hu.2 D).1)
    (by rw [← hlu2]; exact (hu.2 (neighborFace D j)).1) (fun hb => by rw [← hlu1, ← hlu2]; exact (hu.2 D).2 j hb)
  have hpb : ∀ y ∈ ball (0 : RealFourSpace) 1, (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) y =
      toricPotential c.lengthOffset c.radius (scaleParameter c L) (-(faceMultiplicity D * logNorm z.1)) (-(neighborFaceMultiplicity D j * logNorm z.2)) (faceMultiplicity D) (neighborFaceMultiplicity D j) (cornerInTriangle D j) y +
        (κ D j + 4 * Real.log c.radius) :=
    fun y hy => hp.pullbackPotential_cornerExpChart_eq_toricPotential hc (κ D j) (hκ D j) (scaleParameter c L) y (mem_ball_zero_iff.1 hy)
  have hev : ∀ x ∈ ball (0 : RealFourSpace) 1, (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) =ᶠ[𝓝 x] fun y =>
      toricPotential c.lengthOffset c.radius (scaleParameter c L) (-(faceMultiplicity D * logNorm z.1)) (-(neighborFaceMultiplicity D j * logNorm z.2)) (faceMultiplicity D) (neighborFaceMultiplicity D j) (cornerInTriangle D j) y +
        (κ D j + 4 * Real.log c.radius) := fun x hx => eventually_nhds_of_forall_mem_ball hx hpb
  have hb12 : ball (0 : RealFourSpace) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hsm : ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) x := fun x hx =>
    isSmoothNear_congr_of_eventuallyEq (eventually_nhds_of_forall_mem_ball hx fun y hy => ((hT1 y (hb12 hy)).1.self_of_nhds).add contDiffAt_const) (hev x hx)
  have hlev : ∀ x ∈ ball (0 : RealFourSpace) 1, complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) x =
      complexSecondDeriv (toricPotential c.lengthOffset c.radius (scaleParameter c L) (-(faceMultiplicity D * logNorm z.1)) (-(neighborFaceMultiplicity D j * logNorm z.2)) (faceMultiplicity D) (neighborFaceMultiplicity D j) (cornerInTriangle D j)) x := by
    intro x hx
    rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq (hev x hx)).eq_of_nhds, complexSecondDeriv_add_const]
  have hCpos : 0 < CT := by linarith
  have hpos : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ v, (9 + CT + Kb + Gb)⁻¹ * ‖v‖ ^ 2 ≤
      ⟪complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) x v, v⟫ := by
    intro x hx v
    rw [hlev x hx]
    refine le_trans ?_ (hT2 x (hb12 hx) v)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hCpos (by linarith)) (sq_nonneg _)
  refine ⟨?_, ?_, ?_, hpos, ?_, ?_, ?_⟩
  · show cornerChart c.parameters D j (scaledExpChart c D j z 0) = cornerChart c.parameters D j z
    unfold scaledExpChart; rw [diagonalExpChart_zero]
  · intro x hx
    have hx1 := mem_ball_zero_iff.1 hx
    rcases hp.isHolomorphicWithSignAt_cornerExpChart hc x hx1 with ⟨-, h1, h2⟩ | ⟨h, -⟩
    · exact ⟨h1, h2, hp.cornerExpChart_mem_enlargedRegion hc _ ht hu x hx1⟩
    · norm_num at h
  · intro x hx
    refine ⟨hsm x hx, fun i hi => ?_⟩
    rw [((hev x hx).iteratedFDeriv ℝ i).eq_of_nhds]
    refine (norm_iteratedFDeriv_add_const_le _ _ i x).trans ?_
    have := (hT1 x (hb12 hx)).2 i (by omega)
    have := hKb D j
    linarith
  · intro D'
    have hm1 : faceMultiplicity D = if isVertical D then 2 else 1 := rfl
    have hm2 : neighborFaceMultiplicity D j = if isVertical (neighborFace D j) then 2 else 1 := rfl
    have hx2 : ∀ y ∈ ball (0 : RealFourSpace) 1, ‖y‖ < 2 := fun y hy => by have := mem_ball_zero_iff.1 hy; linarith
    have hgl : ∀ (m : ℝ) (i : Fin 4), 0 ≤ m → m ≤ 2 → ∀ y ∈ ball (0 : RealFourSpace) 1,
        ContDiffAt ℝ ∞ (logBoxDepth m c.radius i) y ∧ ‖fderiv ℝ (logBoxDepth m c.radius i) y‖ ≤ 1 / 10 ^ 5 := fun m i h0 h2 y hy =>
      ⟨contDiffAt_logBoxDepth m c.radius i y (by have := half_le_one_sub_mul_mul_apply m c.radius i y h0 h2 hc.radius_pos.le hc.radius_le (hx2 y hy); linarith),
        norm_fderiv_logBoxDepth_le m c.radius i y h0 h2 hc.radius_pos.le hc.radius_le (hx2 y hy)⟩
    have hmD0 : 0 ≤ faceMultiplicity D := by linarith [(one_le_faceMultiplicity_and_le_two D).1]
    have hm20 : 0 ≤ neighborFaceMultiplicity D j := by linarith [(one_le_neighborFaceMultiplicity_and_le_two D j).1]
    by_cases h1 : D' = D
    · refine isSmoothNear_and_norm_fderiv_le_of_sub_const_eq (logDepth c D' ∘ realMapOfComplexPairMap (cornerExpChart c D j z)) (logBoxDepth (faceMultiplicity D) c.radius 0) (logDepth c D' (complexPairToRealFourSpace (cornerChart c.parameters D j z))) _
        (fun y hy => ?_) (fun y hy => (hgl _ 0 hmD0 (one_le_faceMultiplicity_and_le_two D).2 y hy).1)
        (fun y hy => (hgl _ 0 hmD0 (one_le_faceMultiplicity_and_le_two D).2 y hy).2) (fun y hy i hi => ?_)
      · have := hp.logDepth_cornerExpChart_sub_logDepth_cornerChart hc y (mem_ball_zero_iff.1 hy) D'; rw [if_pos h1] at this; exact this
      · rw [hm1]; exact (hGb (isVertical D) 0 y hy i hi).trans (by linarith)
    · by_cases h2 : D' = neighborFace D j
      · refine isSmoothNear_and_norm_fderiv_le_of_sub_const_eq (logDepth c D' ∘ realMapOfComplexPairMap (cornerExpChart c D j z)) (logBoxDepth (neighborFaceMultiplicity D j) c.radius 2) (logDepth c D' (complexPairToRealFourSpace (cornerChart c.parameters D j z))) _
          (fun y hy => ?_) (fun y hy => (hgl _ 2 hm20 (one_le_neighborFaceMultiplicity_and_le_two D j).2 y hy).1)
          (fun y hy => (hgl _ 2 hm20 (one_le_neighborFaceMultiplicity_and_le_two D j).2 y hy).2) (fun y hy i hi => ?_)
        · have := hp.logDepth_cornerExpChart_sub_logDepth_cornerChart hc y (mem_ball_zero_iff.1 hy) D'; rw [if_neg h1, if_pos h2] at this; exact this
        · rw [hm2]; exact (hGb (isVertical (neighborFace D j)) 2 y hy i hi).trans (by linarith)
      · refine isSmoothNear_and_norm_fderiv_le_of_sub_const_eq (logDepth c D' ∘ realMapOfComplexPairMap (cornerExpChart c D j z)) (fun _ => 0) (logDepth c D' (complexPairToRealFourSpace (cornerChart c.parameters D j z))) _
          (fun y hy => ?_) (fun y _ => contDiffAt_const) (fun y _ => by simp) (fun y _ i _ => ?_)
        · have := hp.logDepth_cornerExpChart_sub_logDepth_cornerChart hc y (mem_ball_zero_iff.1 hy) D'; rw [if_neg h1, if_neg h2] at this; exact this
        · rw [iteratedFDeriv_fun_zero]; simp; linarith
  · obtain ⟨n, hn, hnb⟩ := hp.exists_multiplicityLe_cornerExpChart_ball hc
    refine ⟨n, hn, hnb.trans ?_⟩
    have hnn : ∀ E, 1 ≤ c.lengthOffset + c.depth E (cornerChart c.parameters D j z) := fun E => by
      have := ((hc.admissibleConstants.depth_spec E).1 _ hu.1).2.1; linarith
    have hprod := mul_le_prod_of_one_le (fun E => c.lengthOffset + c.depth E (cornerChart c.parameters D j z)) hnn D (neighborFace D j) (hc.cornerCoordinates_spec D j).2.2.2.1
    have e1 : firstExpScale c D z = c.lengthOffset + c.depth D (cornerChart c.parameters D j z) := by rw [hlu1]; rfl
    have e2 : secondExpScale c D j z = c.lengthOffset + c.depth (neighborFace D j) (cornerChart c.parameters D j z) := by rw [hlu2]; rfl
    rw [e1, e2]
    have h3 := hnn D; have h4 := hnn (neighborFace D j)
    have hP : 0 ≤ ∏ E, (c.lengthOffset + c.depth E (cornerChart c.parameters D j z)) := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 9)
    have := mul_le_mul_of_nonneg_right (by linarith : (9 : ℝ) ≤ 9 + CT + Kb + Gb) hP
    linarith
  · intro x hx θ' H'
    have key : ∀ y ∈ ball (0 : RealFourSpace) 1, θ' y = 1 ∧ H' y = complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) y ∧
        c.gluedLogVolume L (realMapOfComplexPairMap (cornerExpChart c D j z) y) = potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) y ∧
        complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) y ∈ posDefComplexLinearOperators := by
      intro y hy
      have hy1 := mem_ball_zero_iff.1 hy
      have hhol := hp.isHolomorphicWithSignAt_cornerExpChart hc y hy1
      obtain ⟨hloc, -, -, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 _ hhol
      obtain ⟨-, -, hinv⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ hloc
      rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hinv
      have hreg := hp.cornerExpChart_mem_enlargedRegion hc _ ht hu y hy1
      have hoy := hoz _ hreg (fun E hE => hp.analyticAt_tubeChart_tubeChartInv_cornerExpChart hc y hy1 E (by
        have : 0 ≤ errorZoneDepth L := Real.rpow_nonneg hL.le _
        intro h0; rw [h0] at hE; linarith))
      obtain ⟨-, hlevpb, -, hiff, hpotF⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) (cornerExpChart c D j z) 1 (realFourSpaceToComplexPair y)
        hhol (isSmoothNear_apply_pair_of_isSmoothNear ((hc.admissibleConstants.isOpen_potentialDomain_and_smooth _ ht).2.2.2 _ hreg))
      rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hlevpb hiff hpotF
      have hR : realMapOfComplexPairMap (cornerExpChart c D j z) y = complexPairToRealFourSpace (cornerExpChart c D j z (realFourSpaceToComplexPair y)) := rfl
      have hHP : complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (cornerExpChart c D j z) ∘ realFourSpaceToComplexPair) y ∈ posDefComplexLinearOperators := by
        apply ((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ y (hsm y hy)).1.1
        intro v hv
        have h1 := hpos y hy v
        have h2 : 0 < (9 + CT + Kb + Gb)⁻¹ * ‖v‖ ^ 2 :=
          mul_pos (inv_pos.2 (by linarith)) (pow_pos (norm_pos_iff.2 hv) 2)
        linarith
      refine ⟨?_, ?_, ?_, hHP⟩
      · show (fderiv ℝ (realMapOfComplexPairMap (cornerExpChart c D j z)) y).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap (cornerExpChart c D j z) y) ∘L
          fderiv ℝ (realMapOfComplexPairMap (cornerExpChart c D j z)) y = 1
        rw [hR, hoy.1]
        ext1 v
        simp [hinv.inverse_apply_self]
      · show adjointConj (fderiv ℝ (realMapOfComplexPairMap (cornerExpChart c D j z)) y) (c.gluedMetricOperator L (realMapOfComplexPairMap (cornerExpChart c D j z) y)) = _
        rw [hR, hoy.2.1]; exact hlevpb.symm
      · rw [hR]
        exact (hoy.2.2 (hiff.1 hHP)).trans (hpotF (hiff.1 hHP)).symm
    refine ⟨isSmoothNear_congr_of_eventuallyEq (f := fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (Eventually.of_forall fun _ => contDiffAt_const)
      (eventually_nhds_of_forall_mem_ball hx fun y hy => (key y hy).1),
      isSmoothNear_congr_of_eventuallyEq ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (hsm x hx)) (eventually_nhds_of_forall_mem_ball hx fun y hy => (key y hy).2.1),
      isSmoothNear_congr_of_eventuallyEq (((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ x (hsm x hx)).2 (key x hx).2.2.2).2.2
        (eventually_nhds_of_forall_mem_ball hx fun y hy => (key y hy).2.2.1), fun i hi => ⟨?_, ?_, ?_⟩⟩
    · exact norm_iteratedFDeriv_le_zero_of_eventuallyEq_zero (eventually_nhds_of_forall_mem_ball hx fun y hy => by rw [(key y hy).1, sub_self]) i
    · exact norm_iteratedFDeriv_le_zero_of_eventuallyEq_zero (eventually_nhds_of_forall_mem_ball hx fun y hy => by rw [(key y hy).2.1, sub_self]) i
    · exact norm_iteratedFDeriv_le_zero_of_eventuallyEq_zero (eventually_nhds_of_forall_mem_ball hx fun y hy => by rw [(key y hy).2.2.1, sub_self]) i

end MonopoleEquations.CornerChartEstimates

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CornerChartEstimates

theorem isControlledHolomorphicChart_cornerCharts [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact MultiplicityCalculus] [Fact DepthFunctionProperties]
    [Fact TubeDepthProperties] [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] [Fact CornerChartProperties] [Fact CornerToricForm] [Fact TubeChartProperties] [Fact ToricPotentialBoundedStrictlyPsh] : ExistsChartDeepInTwoFaces := by
  filter_upwards [eventually_cornerChartHypotheses, gluedStructureEqOffErrorZone_holds] with c hc hoz
  obtain ⟨CT, hCT, hTor⟩ := (Fact.out : ToricPotentialBoundedStrictlyPsh) c.lengthOffset c.radius hc.admissibleConstants.one_le_lengthOffset hc.radius_pos hc.radius_le
  choose κ hκ using hc.pullbackPotential_cornerChart_eq
  have hg : ∀ (b : Bool) (i : Fin 4), ∃ C, 0 ≤ C ∧ ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j ≤ 12,
      ‖iteratedFDeriv ℝ j (logBoxDepth (if b then 2 else 1) c.radius i) x‖ ≤ C := fun b i =>
    exists_norm_iteratedFDeriv_logBoxDepth_le _ _ _ (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) hc.radius_pos.le hc.radius_le 12
  choose Cg hCg0 hCg using hg
  have hGb0 : 0 ≤ ∑ b, ∑ i, Cg b i := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => hCg0 b i
  have hKb0 : 0 ≤ ∑ D, ∑ j, |κ D j + 4 * Real.log c.radius| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * (c.terminalDepth + c.lengthOffset + 2 * c.initialDepth + 5), 9 + CT + (∑ D, ∑ j, |κ D j + 4 * Real.log c.radius|) +
    ∑ b, ∑ i, Cg b i, by linarith, ?_⟩
  filter_upwards [hoz, eventually_gt_atTop 0] with L hL hL0
  intro D j u hu hS1 hS2
  have hA := hc.admissibleConstants.one_le_lengthOffset; have hs1 := hc.admissibleConstants.one_le_initialDepth; have hs3 := hc.terminalDepth_nonneg
  obtain ⟨hla1, hla2, -⟩ := hc.admissibleConstants.depth_spec D
  obtain ⟨p, hpD, hpu⟩ := (hla1 u hu.1).2.2.1 (by linarith)
  obtain ⟨hlD, hlnb, -⟩ := hla2 p hpD
  rw [hpu] at hlD hlnb
  have hbig : 2 * (c.terminalDepth + c.lengthOffset + 2 * c.initialDepth + 5) < endDepth D j p.2 := by
    apply lt_of_lt_smoothRamp c.initialDepth _ _ (by linarith)
    have e : c.neighbourDepth D j p.2 = smoothRamp c.initialDepth (endDepth D j p.2) := rfl
    rw [← e, ← hlnb j]; exact hS2
  obtain ⟨z, hz1, hz2, hzp, hraw, hbd⟩ := (hc.cornerCoordinates_spec D j).2.1 p hpD (by linarith)
  have hp : DeepCornerPoint c D j z := ⟨hz1, hz2, by rw [← hraw, ← hlD]; exact hS1, by rw [← hbd]; exact hbig⟩
  have huz : cornerChart c.parameters D j z = u := by
    show tubeChart c.parameters D (cornerCoordinates D j z) = u
    rw [hzp, hpu]
  rw [← huz] at hu ⊢
  refine ⟨cornerExpChart c D j z, isControlledHolomorphicChart_cornerChart c hc CT _ _ hCT hKb0 hGb0 hTor κ hκ ?_ ?_ L hL0 hL D j z hp hu⟩
  · intro D j
    exact (Finset.single_le_sum (f := fun j => |κ D j + 4 * Real.log c.radius|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun D => ∑ j, |κ D j + 4 * Real.log c.radius|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ D))
  · intro b i x hx j hj
    exact (hCg b i x hx j hj).trans ((Finset.single_le_sum (f := fun i => Cg b i) (fun i _ => hCg0 b i)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun b => ∑ i, Cg b i)
        (fun b _ => Finset.sum_nonneg fun i _ => hCg0 b i) (Finset.mem_univ b)))

instance instFactExistsChartDeepInTwoFaces
    [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact MultiplicityCalculus] [Fact DepthFunctionProperties]
    [Fact TubeDepthProperties] [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] [Fact CornerChartProperties] [Fact CornerToricForm] [Fact TubeChartProperties] [Fact ToricPotentialBoundedStrictlyPsh] :
    Fact ExistsChartDeepInTwoFaces := ⟨isControlledHolomorphicChart_cornerCharts⟩

instance instFactGluedStructureEqOffErrorZone
    [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact DepthFunctionProperties] [Fact TubeDepthProperties]
    [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] : Fact GluedStructureEqOffErrorZone := ⟨gluedStructureEqOffErrorZone_holds⟩

end MonopoleEquations.BubbleGluing
