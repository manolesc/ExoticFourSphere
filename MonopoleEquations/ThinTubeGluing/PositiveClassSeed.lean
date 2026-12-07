import MonopoleEquations.ThinTubeGluing.BranchedFrameRotationEquivariance
import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem fieldEquations_pullback [Fact InvariantUnderFiberTranslations] (c : ℂ → FieldSpace) (x : RealFourSpace) : periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback c) x = fieldEquations firstRepCouplings branchedCoverMetric c (planeComplexCoord x) := by
  obtain ⟨h1, h2, -⟩ := (Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c c (fun _ => 0) x
  show WithLp.toLp 2 (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (liftedPotential c) (liftedSpinor c) x, bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (liftedPotential c) (liftedSpinor c) x) = _
  rw [h1, h2]; rfl

theorem fieldGaugeTransform_pullback [Fact InvariantUnderFiberTranslations] (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (x : RealFourSpace) :
    fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g (planeComplexCoord x)) (pullback c) x = pullback (planarGaugeAction branchedCoverMetric g c) x := by
  have h7 := ((Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c c (fun _ => 0) x).2.2.2.2.2.2.1 g
  refine fieldSpace_ext ?_ rfl
  show gaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g (planeComplexCoord x)) (liftedPotential c) x = (planarGaugeAction branchedCoverMetric g c (planeComplexCoord x)).fst
  rw [h7]; rfl

theorem threeHalvesPow_zero : threeHalvesPow 0 = 0 := by
  unfold threeHalvesPow; exact Complex.zero_cpow (by norm_num)

theorem norm_rotatedBranchPow {β : ℝ} {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : ‖rotatedThreeHalvesPow β u‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
  rw [rotatedThreeHalvesPow_eq_norm_rpow_mul_exp β hu, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem baseType_mem_positiveClassTypes : baseType ∈ positiveClassTypes := by
  refine ⟨Or.inl ⟨Or.inl ?_, 0, 0, ?_, ?_⟩, Or.inl ?_⟩ <;> simp [baseType]

section
variable [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance] [Fact TypeClassificationProperties]
  [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact OperatorsGaugeEquivariant] [Fact ExactTubeSeedProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]

theorem toBranchedFrame_seed_eq_gaugeAction (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) :
    toBranchedFrame y hyperbolicProductSeed u = planarGaugeAction branchedCoverMetric (fun z => torusExp (-(3 / 2 : ℝ) • y) (argBranch β z)) (pulledBackSeed β) u := by
  rw [toBranchedFrame_seed_eq_pulledBackSeed y hy β hu, gaugeAction_torusExp_argBranch β hu, neg_smul, neg_neg]

theorem fieldEquations_eq_zero_of_one_lt_radius (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (x : RealFourSpace) (hx : 1 < threeHalvesRadius x) :
    periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback (toBranchedFrame y hyperbolicProductSeed)) x = 0 := by
  obtain ⟨hsm, hpz, hpzC, -⟩ := (Fact.out : WarpedFrameFormulas) branchedCoverMetric (rotatedSlitPlane (Complex.arg (planeComplexCoord x))) (conformalCoordChange_rotatedThreeHalvesPow _).isSmoothPositiveOn_source
  set u := planeComplexCoord x with hu_def
  set β := Complex.arg u
  have hz : 1 < ‖threeHalvesPow u‖ := hx
  have hu : u ≠ 0 := by
    intro h; rw [h, threeHalvesPow_zero, norm_zero] at hz; linarith
  have hβ : u ∈ rotatedSlitPlane β := mem_rotatedSlitPlane_arg hu
  set G : ℂ → GaugeAmbientAlgebra 2 2 := fun z => torusExp (-(3 / 2 : ℝ) • y) (argBranch β z)
  have htor : ContDiff ℝ ∞ (torusExp (-(3 / 2 : ℝ) • y)) := ((Fact.out : TypeClassificationProperties).2.2.2.2.2.1 _).1
  rw [fieldEquations_pullback]
  have hev : ∀ᶠ z in 𝓝 u, branchedCoverMetric.logConformalFactor z = branchedCoverMetric.logConformalFactor z ∧ branchedCoverMetric.firstFiberWarp z = branchedCoverMetric.firstFiberWarp z ∧ branchedCoverMetric.secondFiberWarp z = branchedCoverMetric.secondFiberWarp z ∧
      toBranchedFrame y hyperbolicProductSeed z = planarGaugeAction branchedCoverMetric G (pulledBackSeed β) z :=
    Filter.eventually_of_mem ((isOpen_rotatedSlitPlane β).mem_nhds hβ) (fun z hz => ⟨rfl, rfl, rfl, toBranchedFrame_seed_eq_gaugeAction y hy β hz⟩)
  rw [(((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 branchedCoverMetric branchedCoverMetric _ _ u hev).1 firstRepCouplings).1]
  have e1 := fieldEquations_pullback (planarGaugeAction branchedCoverMetric G (pulledBackSeed β)) (complexEmbedding u)
  rw [hpz] at e1
  rw [← e1, show pullback (planarGaugeAction branchedCoverMetric G (pulledBackSeed β)) = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => G (planeComplexCoord x)) (pullback (pulledBackSeed β)) from
    funext fun x => (fieldGaugeTransform_pullback G (pulledBackSeed β) x).symm]
  have hU : IsOpen (planeComplexCoord ⁻¹' rotatedSlitPlane β) := (isOpen_rotatedSlitPlane β).preimage hpzC.continuous
  have hcU : ContDiffOn ℝ ∞ (pullback (pulledBackSeed β)) (planeComplexCoord ⁻¹' rotatedSlitPlane β) :=
    (contDiffOn_pulledBackSeed β).comp hpzC.contDiffOn (fun x hx => hx)
  have hgU : IsSmoothUnitaryOn (fun x => G (planeComplexCoord x)) (planeComplexCoord ⁻¹' rotatedSlitPlane β) :=
    ⟨(htor.comp_contDiffOn (contDiffOn_argBranch β)).comp hpzC.contDiffOn (fun x hx => hx), fun _ _ => torusExp_mem_unitary _ _⟩
  have hl : complexEmbedding u ∈ planeComplexCoord ⁻¹' rotatedSlitPlane β := by show planeComplexCoord (complexEmbedding u) ∈ rotatedSlitPlane β; rw [hpz]; exact hβ
  have hGI := ((Fact.out : OperatorsGaugeEquivariant) branchedCoverMetric.orthonormalFrame (planeComplexCoord ⁻¹' rotatedSlitPlane β) (fun _ _ => 0) (pullback (pulledBackSeed β)) (fun _ => 0) (fun _ => 0)
    (fun x => G (planeComplexCoord x)) hsm contDiffOn_const (fun _ _ _ _ _ => (map_zero _).symm) hcU contDiffOn_const
    contDiffOn_const hgU (complexEmbedding u) hl).2.2.2
  rw [hGI]
  have e2 := fieldEquations_pullback (pulledBackSeed β) (complexEmbedding u)
  rw [hpz] at e2
  rw [e2]
  have hC := (((Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ (conformalCoordChange_rotatedThreeHalvesPow β) 1 (one_mem _) hyperbolicProductSeed
    (Fact.out : SeedReferenceProperties).1.contDiffOn).2 u hβ).2.2.1 1 3
  have hZ := ((Fact.out : ExactTubeSeedProperties) (complexEmbedding (rotatedThreeHalvesPow β u)) (by
    rw [hpz, norm_rotatedBranchPow hβ, ← ((Fact.out : BranchedCoverMetricProperties).2.1 u).1]; exact hz)).2.2
  rw [hpz] at hZ
  have h3 : fieldEquations firstRepCouplings branchedCoverMetric (pulledBackSeed β) u = 0 := by
    show fieldEquations (doubletCouplings 1 3) branchedCoverMetric (fieldPullback (rotatedThreeHalvesPow β) (fun z => rotationLift (rotatedHalfArg β z) 1) hyperbolicProductSeed) u = 0
    rw [hC.1, show fieldEquations (doubletCouplings 1 3) (warpedMetric 0) hyperbolicProductSeed (rotatedThreeHalvesPow β u) = 0 from hZ, map_zero]
  rw [h3, map_zero]

theorem exists_local_gauge_to_baseType (x₀ : RealFourSpace) (hx₀ : planeComplexCoord x₀ ≠ 0) : ∃ (W : Set RealFourSpace) (θ : RealFourSpace → ℝ), IsOpen W ∧ x₀ ∈ W ∧
    ContDiffOn ℝ ∞ θ W ∧ (∀ x ∈ W, planeComplexCoord x ≠ 0 ∧ ∃ m : ℤ, θ x = Complex.arg (planeComplexCoord x) + 2 * Real.pi * m) ∧
    ∀ y' ∈ positiveClassTypes, ∀ x ∈ W, pullback (toBranchedFrame y' hyperbolicProductSeed) x =
      fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => torusExp (-(3 / 2 : ℝ) • (y' - baseType)) (θ x)) (pullback (toBranchedFrame baseType hyperbolicProductSeed)) x := by
  obtain ⟨-, -, hpzC, -⟩ := (Fact.out : WarpedFrameFormulas) branchedCoverMetric Set.univ (Fact.out : BranchedCoverMetricProperties).1
  set β := Complex.arg (planeComplexCoord x₀)
  refine ⟨planeComplexCoord ⁻¹' rotatedSlitPlane β, fun x => argBranch β (planeComplexCoord x), (isOpen_rotatedSlitPlane β).preimage hpzC.continuous, mem_rotatedSlitPlane_arg hx₀,
    (contDiffOn_argBranch β).comp hpzC.contDiffOn (fun x hx => hx),
    fun x hx => ⟨ne_zero_of_mem_rotatedSlitPlane β hx, exists_eq_arg_add_two_pi_mul_of_norm_mul_exp (ne_zero_of_mem_rotatedSlitPlane β hx) (norm_mul_exp_argBranch_mul_I β (planeComplexCoord x))⟩, fun y' hy' x hx => ?_⟩
  have hx' : planeComplexCoord x ∈ rotatedSlitPlane β := hx
  refine Eq.trans ?_ (fieldGaugeTransform_pullback (fun z => torusExp (-(3 / 2 : ℝ) • (y' - baseType)) (argBranch β z)) (toBranchedFrame baseType hyperbolicProductSeed) x).symm
  show toBranchedFrame y' hyperbolicProductSeed (planeComplexCoord x) = planarGaugeAction branchedCoverMetric (fun z => torusExp (-(3 / 2 : ℝ) • (y' - baseType)) (argBranch β z)) (toBranchedFrame baseType hyperbolicProductSeed) (planeComplexCoord x)
  rw [gaugeAction_torusExp_argBranch β hx', toBranchedFrame_seed_of_mem_rotatedSlitPlane baseType baseType_mem_positiveClassTypes β hx', toBranchedFrame_seed_of_mem_rotatedSlitPlane y' hy' β hx', map_add,
    fieldSymmetryAction_argDifferentialTerm_of_inSpanOneJ _ (torusExp_mem_unitary _ _) (inSpanOneJ_torusExp _ _), ← rotationLift_zero,
    ← fieldSymmetryAction_mul_of_mem_unitary (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)), ← rotationLift_add_mul, zero_add,
    add_assoc, argDifferentialTerm_add_argDifferentialTerm, ((Fact.out : TypeClassificationProperties).2.2.2.2.1 _ _ _).1]
  have e1 : -(3 / 2 : ℝ) • (y' - baseType) + -(3 / 2 : ℝ) • baseType = -(3 / 2 : ℝ) • y' := by
    rw [← smul_add, sub_add_cancel]
  have e2 : (3 / 2 : ℝ) • baseType + -(-(3 / 2 : ℝ) • (y' - baseType)) = (3 / 2 : ℝ) • y' := by
    ext i; simp; ring
  rw [e1, e2]

theorem pullback_toBranchedFrame_seed_snd_eq (y : Fin 4 → ℝ) (x : RealFourSpace) : (pullback (toBranchedFrame y hyperbolicProductSeed) x).snd = rotatingSeedOfType y x := by
  show (toBranchedFrame y hyperbolicProductSeed (planeComplexCoord x)).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) basePointSpinor
  rw [toBranchedFrame_eq_variation_add_argDifferentialTerm, WithLp.add_snd, argDifferentialTerm_snd, add_zero]
  show (fieldSymmetryAction (branchedFrameChange y (planeComplexCoord x)) (hyperbolicProductSeed (threeHalvesPow (planeComplexCoord x)))).snd = _
  rw [fieldSymmetryAction_snd]; rfl

end

end SlitPlaneSeedPullback

open SlitPlaneSeedPullback PlanarFieldEquations DeckPeriodicTubeSolutions in
theorem positiveClassSeed_properties [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance]
    [Fact TypeClassificationProperties] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact OperatorsGaugeEquivariant] [Fact ExactTubeSeedProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : RotatingSeedProperties := by
  intro y hy
  exact ⟨contDiffOn_toBranchedFrame_seed y hy, fun u hu => toBranchedFrame_eq_fieldSymmetryAction_rotationLift y hy hu, pullback_toBranchedFrame_seed_snd_eq y, fieldEquations_eq_zero_of_one_lt_radius y hy, exists_local_gauge_to_baseType⟩

instance instFactRotatingSeedProperties
    [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance]
    [Fact TypeClassificationProperties] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact OperatorsGaugeEquivariant] [Fact ExactTubeSeedProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact RotatingSeedProperties :=
  ⟨positiveClassSeed_properties⟩

end MonopoleEquations
