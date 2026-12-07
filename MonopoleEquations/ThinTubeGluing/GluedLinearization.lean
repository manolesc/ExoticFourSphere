import MonopoleEquations.ThinTubeGluing.GluedKernelL2Bound
import MonopoleEquations.ThinTubeGluing.GluedKernelCutoff
import MonopoleEquations.ThinTubeGluing.KernelSliceGaugeExistence
import MonopoleEquations.ThinTubeGluing.KernelCoverL2Bound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GluedKernelCutoff

theorem contDiff_rhsFromZetaFrame_and_equivariant [Fact RightHandSideProperties] [Fact OrthonormalFrameIsTubeBackground] {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (h2 : 2 ≤ R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) :
    (ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame (fibreCutoffPolynomial e) p.1 p.2) ∧
    ∀ x, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, rhsFromZetaFrame (fibreCutoffPolynomial e) x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (rhsFromZetaFrame (fibreCutoffPolynomial e) x v) := by
  obtain ⟨hq1, -, hq3, -⟩ := (Fact.out : RightHandSideProperties)
  have hZ := (hq3 R₁ R₂ e h2 he).1
  have h1 := hq1 R₁ R₂ (fibreCutoffPolynomial e) (by linarith) hZ
  refine ⟨h1.1, fun x g hg v => ?_⟩
  let L0 : DeckLattice := ⟨1, 1, one_ne_zero, one_pos⟩
  have hB := h1.2.2.2.1 L0 (threeHalvesRadius x + 1) branchedCoverMetric.orthonormalFrame 0 ((Fact.out : OrthonormalFrameIsTubeBackground) L0 (threeHalvesRadius x + 1))
  have := hB.map_groupAction x (show threeHalvesRadius x < threeHalvesRadius x + 1 by linarith) g hg v
  simpa using this

end GluedKernelCutoff
open GluedKernelCutoff

theorem gluedLinearization_holds [Fact ApproxKernelMassSmallNearAxis] [Fact FarZoneL2Estimate] [Fact ExistsBalancedSliceProjection] [Fact RegularOfKernelTangent] [Fact SmoothEquivariantSliceCorrection] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible]
    [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties]
    [Fact PerturbedInteriorEstimate] [Fact RotatingSeedSliceProperties] [Fact RotationLiftCubeActsTrivially] [Fact OperatorsGaugeEquivariant] [Fact DeformationOperatorContinuousInBackground] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact PlaneLiftCompatibility] :
    GluedSolutionRegular := by
  intro δ₀ n hT
  obtain ⟨θA, hθA, hxb⟩ := integral_sq_norm_le_of_linearizedEquations_eq_zero δ₀ n hT
  obtain ⟨θX1, hθX1, hlam⟩ := contDiff_gluedUnitarizer
  obtain ⟨θX2, hθX2, hxi⟩ := KernelSliceGauge.exists_gaugeField_isSlice_of_linearized_zero
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  refine ⟨min (min θA θX1) (min θX2 (δ₀ / 2)), by positivity, ?_⟩
  intro R₁ R₂ e y δ R zU hδ hM
  have hθ0A : min (min θA θX1) (min θX2 (δ₀ / 2)) ≤ θA := (min_le_left _ _).trans (min_le_left _ _)
  have hθ0X1 : min (min θA θX1) (min θX2 (δ₀ / 2)) ≤ θX1 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ0X2 : min (min θA θX1) (min θX2 (δ₀ / 2)) ≤ θX2 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ0δ : min (min θA θX1) (min θX2 (δ₀ / 2)) ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hR6 : 6 ≤ R := by have := hM.radius_bounds; linarith
  obtain ⟨C₁, hC₁, hxb'⟩ := hxb R hR6
  have hΛ := hlam R₁ R₂ e y δ R zU (hδ.trans hθ0X1) hM
  obtain ⟨hN₀, hN₀e⟩ := contDiff_rhsFromZetaFrame_and_equivariant (R₂ := R₂) hM.radius_bounds.1 hM.perturbation_admissible
  have hzU : ContDiff ℝ ∞ (pullback zU) := hM.isEquivariantFiniteDefectSolution.contDiff.comp contDiff_complexCoord
  obtain ⟨θ₁, hθ₁, C₂, hC₂, hcov⟩ := KernelCoverL2Bound.normalizedIntegral_sq_norm_le_of_deformationOperator_eq_zero R (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback zU) (gluedUnitarizer R y zU) (by linarith) hN₀ hN₀e hzU hΛ
  set η : ℝ := 1 / (12 * C₁ * C₂ + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨JL, hJL, θL, hθL, hL⟩ := (Fact.out : ApproxKernelMassSmallNearAxis) R₁ R₂ e (typeIsotropy y) zU hM.radius_bounds.1 hM.perturbation_admissible
    ((Fact.out : RotationLiftCubeActsTrivially) y hM.type_mem_typical) hM.isEquivariantFiniteDefectSolution hM.hasTrivialEquivariantKernel (R + 2) η hη0
  refine ⟨max JL (R + 3), min θ₁ θL, by positivity, ?_⟩
  intro J' hJ' X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hconn hind lam Xp H c₀ z hG
  have hJLJ : JL ≤ J' := (le_max_left _ _).trans hJ'
  have hR3J : R + 3 ≤ J' := (le_max_right _ _).trans hJ'
  have hρ : J' + 1 < ρ := hG.radius_add_one_lt
  have hIrr : S.metric.HasTrivialStabilizer z := isIrreducible_of_isGluedSolution δ₀ n hT T R₁ R₂ e y δ R zU _ J' _ lam Xp H c₀ z hconn
    (by linarith [hδ.trans hθ0δ]) hM (by linarith) hG
  set N := S.pinnedPerturbation n 1 lam + Xp with hNdef
  have hPt : IsEquivariantPointwisePerturbation B (fun _ => N) := isEquivariantPointwisePerturbation_pinnedPerturbation_add hT hG.isAdapted.admissible hG.pairingHypotheses
  refine ⟨hIrr, (Fact.out : RegularOfKernelTangent) X 𝒜 B S.metric N z hPt hind hG.isPerturbedSolution hIrr ?_⟩
  intro v hv hlin
  obtain ⟨ξ, hξ, hgf, hmin⟩ := (Fact.out : ExistsBalancedSliceProjection) X 𝒜 B S.metric z hG.isPerturbedSolution.1 hIrr v hv
  have hMA : S.metric.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  have hAt : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hKV := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) B
  have hd : B.HasDiagonalTransitions := hG.isAdapted.admissible.hasDiagonalTransitions
  set p : 𝒜.LocalFamily FieldSpace := fun a x => v a x - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ a) x with hpdef
  have hp : B.configCocycle.IsSmoothSection p := isSmoothSection_sub hv (isSmoothSection_infinitesimalGaugeAction T hd hG.isPerturbedSolution.1 hξ)
  have hplin : ∀ a, ∀ x ∈ 𝒜.chartTarget a, periodicLinearizedEquations (S.metric.frame a) (N a) (z.toFields a) (p a) x = 0 := fun a x hx => by
    rw [linearizedEquations_sub_infinitesimalGaugeAction hPt hG.isPerturbedSolution hv hξ a hx]; exact hlin a x hx
  have hpgf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (S.metric.frame a) (z.toFields a) (p a) x = 0 := hgf
  have hmin' : ∀ ξ' : 𝒜.LocalFamily GaugeAlgebra, B.adjointCocycle.IsSmoothSection ξ' → S.metric.frameGeometry.integral (fun a x => ‖p a x‖ ^ 2) ≤
      6 * S.metric.frameGeometry.integral (fun a x => ‖p a x - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) x‖ ^ 2) := by
    intro ξ' hξ'
    refine (hmin (ξ + ξ') (isSmoothSection_add hξ hξ')).trans (le_of_eq ?_)
    congr 1
    refine hMA.integral_congr fun a x hx => ?_
    have hxo : 𝒜.chartTarget a ∈ 𝓝 x := (hAt.isOpen_chartTarget a).mem_nhds hx
    have h1 : DifferentiableAt ℝ (ξ a) x :=
      ((hξ.1 a).contDiffAt hxo).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (ξ' a) x :=
      ((hξ'.1 a).contDiffAt hxo).differentiableAt (by simp)
    show ‖v a x - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ a + ξ' a) x‖ ^ 2 = _
    rw [infinitesimalGaugeAction_add _ _ h1 h2, ← sub_sub]
  obtain ⟨ξ', hξ', hslc, hid⟩ := hxi δ₀ n hT X 𝒜 B S Ω L ρ T R₁ R₂ e y δ R zU _ J' _ lam Xp H c₀ z hθ0X2 hδ
    hM hG p hp hplin
  set w : 𝒜.LocalFamily FieldSpace := fun a u => p a u - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) u with hwdef
  have hw : B.configCocycle.IsSmoothSection w := isSmoothSection_sub hp (isSmoothSection_infinitesimalGaugeAction T hd hG.isPerturbedSolution.1 hξ')
  have hX1 := hxb' X 𝒜 B S Ω L ρ T e y zU _ J' _ lam Xp H c₀ z hθ0A (by linarith) hG w hw hslc
  have hCK := pullbackField_of_mem_kernel δ₀ n hT T R₁ R₂ e y δ R zU _ J' _ lam Xp H c₀ z hM hG
  simp only at hCK
  obtain ⟨hc'sm, hc'eq, hc'supp, hBg, hpx⟩ := hCK
  obtain ⟨hpwsm, hpweq, -, -, -, hqwn, -⟩ := hpx w hw
  obtain ⟨-, -, hppint, hqsm, hqeq, hqn, hqlin⟩ := hpx p hp
  have hq0 := hqlin fun a x hx => ⟨hpgf a x hx, hplin a x hx⟩
  have hh0 : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out (p := TubeChartPullbackOperatorProperties)) X 𝒜 B S.metric Ω L ρ T hd).1
  have hTT : ∀ {a b : ℝ}, a ≤ b → tube a ⊆ tube b := fun hab x hx => lt_of_lt_of_le hx hab
  have hI1 := hcov L ρ (T.pullbackPerturbation N) _ _ (T.pullbackField w) (typeIsotropy y) screwMotionLift (by linarith) hBg
    (isCloseToModel_mono hG.isCloseToModel (by norm_num) (min_le_left _ _) (by linarith)) hc'sm
    (hc'supp.mono (hTT (by linarith))) hM.isEquivariantFiniteDefectSolution.unitary_mem hqsm hqeq hh0 hpwsm hpweq hq0 (fun x hx => by
      rw [← hqwn x (hTT (by linarith) hx), hid x (hTT (by linarith) hx)])
  set q : RealFourSpace → FieldSpace := fun x => fieldSymmetryAction (1, 1, star (H x)) (T.pullbackField p x) with hqdef
  have hPB := (Fact.out : NormalizedIntegralProperties) L ρ (fun x => ‖q x‖ ^ 2)
    ((hqsm.continuousOn.norm).pow 2) (fun x _ => by positivity)
  have hS0 : 0 ≤ L.normalizedIntegral 0 JL (fun x => ‖q x‖ ^ 2) := (hPB 0 JL (by linarith)).1
  have hI2 := hL L ρ (T.pullbackPerturbation N) _ q (L.normalizedIntegral 0 JL (fun x => ‖q x‖ ^ 2)) (by linarith) hBg
    (isCloseToModel_mono hG.isCloseToModel (by norm_num) (min_le_right _ _) hJLJ) hc'sm hc'eq
    (jetBound_sub_of_eqOn (isOpen_tube_and_convex (J' + 1)).1
      (fun x hx => lt_of_le_of_lt hx.2.2 (by linarith)) hc'supp 1 hθL.le) hqsm hqeq le_rfl (by
      rw [normalizedIntegral_congr L (u' := fun _ => 0) fun x _ hx => by
        rw [hq0 x (lt_trans hx (by linarith)), norm_zero]; ring]
      simp [DeckLattice.normalizedIntegral]; positivity)
  have hI3 : L.area * L.normalizedIntegral 0 JL (fun x => ‖q x‖ ^ 2) ≤ S.metric.frameGeometry.integral fun a x => ‖p a x‖ ^ 2 := by
    rw [normalizedIntegral_congr L (u' := fun x => ‖T.pullbackField p x‖ ^ 2) fun x _ hx => by rw [hqn x (lt_trans hx (by linarith))]]
    exact hppint JL (by linarith)
  have hP1 := hmin' ξ' hξ'
  have harea : 0 < L.area := area_pos L
  set P := S.metric.frameGeometry.integral fun a x => ‖p a x‖ ^ 2
  have hPle : P ≤ 0 := by
    have e1 : P ≤ 6 * (C₁ * L.area * (C₂ * (η * L.normalizedIntegral 0 JL (fun x => ‖q x‖ ^ 2)))) := by
      refine hP1.trans (mul_le_mul_of_nonneg_left (hX1.trans ?_) (by norm_num))
      refine mul_le_mul_of_nonneg_left (hI1.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left hI2 hC₂
    have e2 : 6 * (C₁ * L.area * (C₂ * (η * L.normalizedIntegral 0 JL (fun x => ‖q x‖ ^ 2)))) =
        (6 * C₁ * C₂ * η) * (L.area * L.normalizedIntegral 0 JL (fun x => ‖q x‖ ^ 2)) := by ring
    have e3 : 6 * C₁ * C₂ * η ≤ 1 / 2 := by
      rw [hη, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hC₁ hC₂]
    have e4 : 0 ≤ 6 * C₁ * C₂ * η := by positivity
    have hP0 : 0 ≤ P := hMA.integral_nonneg fun a x _ => by positivity
    have e6 : P ≤ (6 * C₁ * C₂ * η) * P := e1.trans (e2 ▸ mul_le_mul_of_nonneg_left hI3 e4)
    have e7 : (6 * C₁ * C₂ * η) * P ≤ 1 / 2 * P := mul_le_mul_of_nonneg_right e3 hP0
    linarith
  have hz := hMA.eq_zero_of_integral_nonpos (isContinuous_norm_sq_of_isSmoothSection hKV.1 hp) (fun a x _ => by positivity) hPle
  refine ⟨ξ, hξ, fun a x hx => ?_⟩
  have := hz a x hx
  have h0' : p a x = 0 := by simpa using this
  exact sub_eq_zero.1 h0'

instance instFactLinearizedEstimate
    [Fact ApproxKernelMassSmallNearAxis] [Fact FarZoneL2Estimate] [Fact ExistsBalancedSliceProjection] [Fact RegularOfKernelTangent] [Fact SmoothEquivariantSliceCorrection] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible]
    [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties]
    [Fact PerturbedInteriorEstimate] [Fact RotatingSeedSliceProperties] [Fact RotationLiftCubeActsTrivially] [Fact OperatorsGaugeEquivariant] [Fact DeformationOperatorContinuousInBackground] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact PlaneLiftCompatibility] :
    Fact GluedSolutionRegular := ⟨gluedLinearization_holds⟩

end MonopoleEquations
