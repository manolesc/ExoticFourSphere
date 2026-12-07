import MonopoleEquations.ThinTubeGluing.JetNormVolumeDensityBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace KernelCoverL2Bound
open GluedKernelCutoff

theorem normalizedIntegral_sq_norm_le_of_deformationOperator_eq_zero [Fact DeformationOperatorCalculus] [Fact DeformationOperatorContinuousInBackground] [Fact PerturbedInteriorEstimate] [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorDeckEquivariance]
    (R : ℝ) (N₀ : RealFourSpace → MatterSpace → EquationSpace) (zc : RealFourSpace → FieldSpace) (Λ : RealFourSpace → FieldSpace →L[ℝ] GaugeAlgebra) (hR : 2 ≤ R)
    (hN₀ : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2)
    (hN₀e : ∀ x, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N₀ x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N₀ x v))
    (hzc : ContDiff ℝ ∞ zc) (hΛ : ContDiff ℝ ∞ Λ) :
    ∃ θ₁ > 0, ∃ C, 0 ≤ C ∧ ∀ (L : DeckLattice) (ρ : ℝ) (N : RealFourSpace → MatterSpace → EquationSpace) (c' q w : RealFourSpace → FieldSpace) (h h' : GaugeAmbientAlgebra 2 2),
      R + 3 < ρ → IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N → IsCloseToModel 1 θ₁ (R + 3) N₀ L branchedCoverMetric.orthonormalFrame N → ContDiffOn ℝ ∞ c' (tube ρ) →
      EqOn c' zc (tube (R + 3)) → h ∈ unitary (GaugeAmbientAlgebra 2 2) → ContDiffOn ℝ ∞ q (tube ρ) → IsDeckEquivariantField L ρ h q →
      h' ∈ unitary (GaugeAmbientAlgebra 2 2) → ContDiffOn ℝ ∞ w (tube ρ) → IsDeckEquivariantField L ρ h' w →
      (∀ x ∈ tube ρ, deformationOperator branchedCoverMetric.orthonormalFrame N c' q x = 0) →
      (∀ x ∈ tube (R + 3), ‖w x‖ = ‖q x - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c' (fun u => Λ u (q u)) x‖) →
      L.normalizedIntegral 0 (R + 1) (fun x => ‖w x‖ ^ 2) ≤ C * L.normalizedIntegral 0 (R + 2) (fun x => ‖q x‖ ^ 2) := by
  have hCA : CoverCoordinateDeckProperties := Fact.out
  have hOp : DeformationOperatorCalculus := Fact.out
  have hwf : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := hCA.1
  have hsR0 : ∀ x, 0 ≤ threeHalvesRadius x := fun x => (hCA.2.2.2.2.2.1 x).2.1
  have hnest : CompactNesting (box 1 (R + 1)) (box 2 (R + 2)) (tube (R + 3)) :=
    (hCA.2.2.2.2.2.2.2.2.2.2.2.1 1 (R + 1)).2.2 2 (R + 2) (R + 3) (by norm_num) (by linarith) (by linarith)
  have hKU : box 1 (R + 1) ⊆ tube (R + 3) := hnest.subset_interior.trans (interior_subset.trans hnest.subset_open)
  have hK'U : box 2 (R + 2) ⊆ tube (R + 3) := hnest.subset_open
  have hU : IsOpen (tube (R + 3)) := hnest.isOpen
  have hwfU : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube (R + 3)) := ⟨hU, hwf.contDiffOn.mono (subset_univ _), fun y _ => hwf.isInvertible y trivial⟩
  obtain ⟨b0, hb0, hb0T⟩ := (hOp.2 branchedCoverMetric.orthonormalFrame univ N₀ zc hwf hN₀.contDiffOn hzc.contDiffOn
    (fun x _ g hg v => hN₀e x g hg v)).1
  obtain ⟨θF, hθF, Cf, hCf0, hF⟩ := (Fact.out : PerturbedInteriorEstimate) FieldSpace DeformationTarget (box 1 (R + 1)) (box 2 (R + 2)) (tube (R + 3)) 0
    branchedCoverMetric.orthonormalFrame deformationSymbol b0 hnest hwfU (hb0.mono (subset_univ _)) hOp.1
  obtain ⟨θT, hθT, hT⟩ := (Fact.out : DeformationOperatorContinuousInBackground) 0 (R + 5 / 2) (min θF 1) N₀ zc (lt_min hθF one_pos) hN₀ hzc
  obtain ⟨C0, hC00, hC0⟩ := sq_norm_sub_infinitesimalGaugeAction_le_jetNormSq branchedCoverMetric.orthonormalFrame zc Λ hnest.isCompact_inner (continuousOn_univ.mp hwf.contDiffOn.continuousOn)
    hzc.continuous hΛ
  obtain ⟨M1, hM10, hM1⟩ := exists_volumeDensity_le_of_isCompact hnest.isCompact_inner
  obtain ⟨M₂, hM20, hM₂⟩ := exists_le_mul_volumeDensity_of_isCompact hnest.isCompact_outer
  refine ⟨min θT (1 / 10), lt_min hθT (by norm_num), M1 * C0 * Cf * M₂ * 100, by positivity, ?_⟩
  intro L ρ N c' q w h h' hρ hBg hCl hc' hc'z hh hq hEq hh' hw hEqw hwT hwq
  have hTρ : IsOpen (tube ρ) := (hCA.2.2.2.2.2.2.2.2.2.2.1 ρ).1
  have hUρ : tube (R + 3) ⊆ tube ρ := fun x (hx : threeHalvesRadius x < R + 3) => (show threeHalvesRadius x < ρ by linarith)
  have hmesh : L.mesh ≤ 1 / 10 := hCl.mesh_le.trans (min_le_right _ _)
  have hb4 : box 4 (R + 5 / 2) ⊆ tube (R + 3) := fun x hx => (show threeHalvesRadius x < R + 3 by linarith [hx.2.2])
  have hK'4 : box 2 (R + 2) ⊆ box 4 (R + 5 / 2) := fun x hx =>
    ⟨hx.1.trans (by norm_num), hx.2.1.trans (by norm_num), hx.2.2.trans (by linarith)⟩
  obtain ⟨a, b, ha, hb, habd, hTeq⟩ := hT L ρ branchedCoverMetric.orthonormalFrame N c' (by linarith) hBg
    (isCloseToModel_mono hCl le_rfl (min_le_left _ _) (by linarith)) hc'
    (jetBound_sub_of_eqOn hU hb4 hc'z 0 hθT.le)
  have hdq : ∀ x ∈ tube ρ, DifferentiableAt ℝ q x := fun x hx =>
    (hq.differentiableOn (by simp)).differentiableAt (hTρ.mem_nhds hx)
  have hFq := hF a b (ha.mono hUρ) (hb.mono hUρ) (fun x hx => ⟨(habd x (hK'4 hx)).1.trans (min_le_left _ _),
    (habd x (hK'4 hx)).2.trans (min_le_right _ _)⟩) q (hq.mono hUρ)
  have hz : integralJetNormSq (box 2 (R + 2)) 0 (fun x => symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 q x - firstOrderOp a b q x) = 0 := by
    unfold integralJetNormSq
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx' : x ∈ tube ρ := hUρ (hK'U hx)
    rw [jetNormSq_zero]
    show ‖symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 q x - firstOrderOp a b q x‖ ^ 2 = 0
    rw [← hb0T q x (mem_univ x) (hdq x hx'), ← hTeq q x hx' (hdq x hx'), hwT x hx']
    simp
  rw [hz, zero_add, zero_add] at hFq
  have hfq : integralJetNormSq (box 1 (R + 1)) 1 q ≤ Cf * integralJetNormSq (box 2 (R + 2)) 0 q := hFq
  have hpt : ∀ x ∈ box 1 (R + 1), ‖w x‖ ^ 2 ≤ C0 * jetNormSq 1 q x := fun x hx => by
    have hxU := hKU hx
    rw [hwq x hxU, infinitesimalGaugeAction_congr branchedCoverMetric.orthonormalFrame (fun u => Λ u (q u)) (hc'z hxU)]
    exact hC0 q x hx (hdq x (hUρ hxU))
  have hj : ∀ x, 0 ≤ jetNormSq 1 q x := fun x => Finset.sum_nonneg fun _ _ => by positivity
  have hcw : ContinuousOn (fun x => ‖w x‖ ^ 2) (tube ρ) := hw.continuousOn.norm.pow 2
  have hcq : ContinuousOn (fun x => ‖q x‖ ^ 2) (tube ρ) := hq.continuousOn.norm.pow 2
  have hcj : ContinuousOn (fun x => jetNormSq 1 q x) (tube ρ) :=
    (hcq.add ((hq.continuousOn_fderiv_of_isOpen hTρ (by simp)).norm.pow 2)).congr fun x _ => jetNormSq_one q x
  have hcv : ContinuousOn (fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x)) (tube ρ) := continuous_volumeDensity_complexCoord.continuousOn
  have hEA := (Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame N hBg
  have hDw : IsDeckInvariant L ρ (fun x => ‖w x‖ ^ 2) := ((hEA.2 h' hh' w hw hEqw).2.2.2.2.2.2.1 w hw hEqw).1
  have hDq : IsDeckInvariant L ρ (fun x => ‖q x‖ ^ 2) := ((hEA.2 h hh q hq hEq).2.2.2.2.2.2.1 q hq hEq).1
  have hPB : NormalizedIntegralProperties := Fact.out
  have h1 := ((hPB L ρ _ hcw (fun x _ => by positivity) 0 (R + 1) (by linarith)).2.2.2.2.2.2.1
    hDw hmesh 1 le_rfl (by norm_num)).1
  have h4 := ((hPB L ρ _ hcq (fun x _ => by positivity) 0 (R + 2) (by linarith)).2.2.2.2.2.2.1
    hDq hmesh 2 (by norm_num) (by norm_num)).2
  have hbA1 : annularBox 1 0 (R + 1) ⊆ box 1 (R + 1) := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩
  have hbA2 : box 2 (R + 2) = annularBox 2 0 (R + 2) := by
    ext x; exact ⟨fun hx => ⟨hx.1, hx.2.1, hsR0 x, hx.2.2⟩, fun hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩⟩
  have hcA1 : IsCompact (annularBox 1 0 (R + 1)) := (hCA.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 (R + 1)).1
  have hKρ : box 1 (R + 1) ⊆ tube ρ := hKU.trans hUρ
  have hK'ρ : box 2 (R + 2) ⊆ tube ρ := hK'U.trans hUρ
  have h2 : (∫ x in annularBox 1 0 (R + 1), ‖w x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ M1 * C0 * integralJetNormSq (box 1 (R + 1)) 1 q := by
    calc (∫ x in annularBox 1 0 (R + 1), ‖w x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x))
        ≤ ∫ x in annularBox 1 0 (R + 1), M1 * C0 * jetNormSq 1 q x := by
          refine setIntegral_mono_on ?_ ?_ hcA1.isClosed.measurableSet fun x hx => ?_
          · exact ((hcw.mul hcv).mono (hbA1.trans hKρ)).integrableOn_compact hcA1
          · exact ((continuousOn_const.mul hcj).mono (hbA1.trans hKρ)).integrableOn_compact hcA1
          · have hv := volumeDensity_complexCoord_pos x
            have e1 := hpt x (hbA1 hx)
            have e2 := hM1 x (hbA1 hx)
            calc ‖w x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤ (C0 * jetNormSq 1 q x) * M1 :=
                  mul_le_mul e1 e2 hv.le (mul_nonneg hC00 (hj x))
              _ = M1 * C0 * jetNormSq 1 q x := by ring
      _ ≤ ∫ x in box 1 (R + 1), M1 * C0 * jetNormSq 1 q x := by
          refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => ?_) hbA1.eventuallyLE
          · exact ((continuousOn_const.mul hcj).mono hKρ).integrableOn_compact hnest.isCompact_inner
          · exact (mul_nonneg (mul_nonneg hM10 hC00) (hj x) : (0 : ℝ) ≤ _)
      _ = M1 * C0 * integralJetNormSq (box 1 (R + 1)) 1 q := by rw [integralJetNormSq, integral_const_mul]
  have h3 : integralJetNormSq (box 2 (R + 2)) 0 q ≤ M₂ * ∫ x in annularBox 2 0 (R + 2), ‖q x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
    rw [integralJetNormSq, ← integral_const_mul, ← hbA2]
    refine setIntegral_mono_on ?_ ?_ hnest.isCompact_outer.isClosed.measurableSet fun x hx => ?_
    · exact ((hcq.mono hK'ρ).integrableOn_compact hnest.isCompact_outer).congr_fun (fun x _ => (jetNormSq_zero q x).symm)
        hnest.isCompact_outer.isClosed.measurableSet
    · exact ((continuousOn_const.mul (hcq.mul hcv)).mono hK'ρ).integrableOn_compact hnest.isCompact_outer
    · rw [jetNormSq_zero]; exact hM₂ x hx _ (by positivity)
  calc L.normalizedIntegral 0 (R + 1) (fun x => ‖w x‖ ^ 2) ≤ M1 * C0 * integralJetNormSq (box 1 (R + 1)) 1 q := h1.trans h2
    _ ≤ M1 * C0 * (Cf * (M₂ * (100 * L.normalizedIntegral 0 (R + 2) (fun x => ‖q x‖ ^ 2)))) :=
        mul_le_mul_of_nonneg_left (hfq.trans (mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_left h4 hM20)) hCf0)) (by positivity)
    _ = M1 * C0 * Cf * M₂ * 100 * L.normalizedIntegral 0 (R + 2) (fun x => ‖q x‖ ^ 2) := by ring

end KernelCoverL2Bound
end MonopoleEquations
