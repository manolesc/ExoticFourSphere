import MonopoleEquations.APrioriEstimates.TwistedCovariantDerivTransition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalTransitionInvariance

theorem selfDualCurrent_add_right (a : Fin 3) (B : CotangentTensor RepresentationSpace) (u v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.selfDualCurrent a B (u + v) = bifundamentalDoubletFirstRep.selfDualCurrent a B u + bifundamentalDoubletFirstRep.selfDualCurrent a B v := by
  refine PiLp.ext fun i => ?_
  simp [QuaternionicRepresentation.selfDualCurrent, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem covariantDeriv_seed_add_eq_seedCovariantDeriv {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (hSB : SeedAndUnitaryGaugeReduction) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) {φ : RealFourSpace → RepresentationSpace} (hφ : ContDiffOn ℝ ∞ φ U) {y : RealFourSpace} (hy : y ∈ U) :
    covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (e.scaledComplexGradient (1 / 4) f)) (fun z => firstRepBasePointAtOne + φ z) y = seedCovariantDeriv e f φ y := by
  have h0 : seedCovariantDeriv e f (fun _ => firstRepBasePointAtOne) y = 0 := ((hSB e U f he hf).2.2.2.2.1 y hy).2.1
  have hd : DifferentiableAt ℝ φ y :=
    (hφ.differentiableOn (by simp)).differentiableAt (he.isOpen.mem_nhds hy)
  have hc : DifferentiableAt ℝ (fun _ : RealFourSpace => firstRepBasePointAtOne) y := differentiableAt_const _
  change seedCovariantDeriv e f _ y = _
  refine PiLp.ext fun i => ?_
  have := congrArg (fun w : CotangentTensor RepresentationSpace => w i) h0
  simp only [seedCovariantDeriv, covariantDeriv, PiLp.toLp_apply, PiLp.zero_apply] at this ⊢
  rw [covariantDerivAlong_add hc hd, this, zero_add]

theorem continuous_polarizedMomentMapJKNorm : Continuous polarizedMomentMapJKNorm :=
  Real.continuous_sqrt.comp ((((bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne).continuous.norm.pow 2).add
    ((bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne).continuous.norm.pow 2)))

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem perturbation_isContinuous_and_currents_covariant (hW : TwistedConnectionCovariance) (hSB : SeedAndUnitaryGaugeReduction) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hE : FieldEquationTransitionCovariance) (hS : PrincipalSymbolEquivariance)
    (hC : TransitionGroupoidLaws) (hI : LocalIsometryNaturality) (hX : FirstRepBasePointOrbitMapBijective) {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (h𝒜 : 𝒜.IsAdmissible)
    {S : ConformalStructureData B} {Ω : Set X} (hok : S.Admissible Ω) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (α : Fin 𝒜.numCharts → GaugePotential 2 2)
    (φ : 𝒜.LocalFamily RepresentationSpace) (hO : IsOpen O) (hOΩ : O ⊆ Ω) (hu : S.IsUnitaryGaugeOver c O δ₀ α φ) :
    (∀ u : X → ℝ, Continuous u → tsupport u ⊆ O → 𝒜.IsContinuous (fun a x => 𝒜.localize u a x * ‖α a x‖ ^ 2) ∧
      𝒜.IsContinuous (fun a x => 𝒜.localize u a x * ‖φ a x‖ ^ 2) ∧
      𝒜.IsContinuous (fun a x => 𝒜.localize u a x * ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x‖ ^ 2) ∧
      𝒜.IsContinuous fun a x => 𝒜.localize u a x * polarizedMomentMapJKNorm (φ a x) ^ 2) ∧
    ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a,
      symbolPairingCurrent (α a x) (φ a x) = pullbackTensorMap (S.metric.frameGeometry.transitionRotation a b x) 1 (symbolPairingCurrent (α b (𝒜.transition a b x)) (φ b (𝒜.transition a b x))) ∧
      ∀ w, selfDualCurrentNonlinearPart w (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z)
          (fun z => firstRepBasePointAtOne + φ a z) x) (seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x) (φ a x) =
        pullbackTensorMap (S.metric.frameGeometry.transitionRotation a b x) 1 (selfDualCurrentNonlinearPart w (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b)
          (fun z => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) z + α b z) (fun z => firstRepBasePointAtOne + φ b z) (𝒜.transition a b x))
          (seedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (φ b) (𝒜.transition a b x)) (φ b (𝒜.transition a b x))) := by
  have key : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a,
      IsDiagonalUnitaryTransition (B.liftedTransition a b x) ∧ (∀ v, ‖SpinGaugeMonoid.frameChange (B.liftedTransition a b) x v‖ = ‖v‖) ∧
      ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x‖ = ‖seedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (φ b) (𝒜.transition a b x)‖ ∧
      (∀ w, selfDualCurrentNonlinearPart w (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z)
          (fun z => firstRepBasePointAtOne + φ a z) x) (seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x) (φ a x) =
        pullbackTensorMap (S.metric.frameGeometry.transitionRotation a b x) 1 (selfDualCurrentNonlinearPart w (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b)
          (fun z => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) z + α b z) (fun z => firstRepBasePointAtOne + φ b z) (𝒜.transition a b x))
          (seedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (φ b) (𝒜.transition a b x)) (φ b (𝒜.transition a b x)))) := by
    intro a b
    have hU1 : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) := (h𝒜.isOpen_overlap a b).inter (h𝒜.isOpen_chartImage O hO a)
    have htr := isTransition_restrict (S.metric.isTransition a b) hU1 inter_subset_left (h𝒜.isOpen_chartImage O hO b)
      inter_subset_left (fun y hy => ⟨(S.metric.isTransition a b).isLocalIsometry.mapsTo hy.1, by
        show (𝒜.chart b).symm (𝒜.transition a b y) ∈ O; rw [chart_symm_transition_apply hy.1]; exact hy.2.2⟩)
    have hd : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, IsDiagonalUnitaryTransition (B.liftedTransition a b y) :=
      fun y hy => isDiagonalUnitaryTransition_liftedTransition hok hy.1 ⟨hy.2.1, hOΩ hy.2.2⟩
    have hnI : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, NormalizesImagI (B.liftedTransition a b y).1 := fun y hy => (hd y hy).normalizesImagI
    have ugb := hu.isUnitaryGauge b
    have uga := hu.isUnitaryGauge a
    have hff : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, 𝒜.localize S.conformalFactor a y = 𝒜.localize S.conformalFactor b (𝒜.transition a b y) :=
      fun y hy => (localize_transition S.conformalFactor hy.1).symm
    have hsb := (hSB _ _ _ ugb.frame_isSmoothOn ugb.contDiffOn_f).2.2.2.1
    have hsc := seedPotential_eq_transitionPotential hW hSB hE hV hX hT htr hd (uga.contDiffOn_f.mono inter_subset_right) ugb.contDiffOn_f hff
    have hAc : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a,
        seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + α a y = transitionPotential (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b)
          (fun z => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) z + α b z) y := by
      intro y hy
      have e1 := hC.transitionPotential_sub (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b)
        (fun z => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) z + α b z) (seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b)) y
      rw [add_sub_cancel_left] at e1
      rw [sub_eq_iff_eq_add'] at e1
      rw [e1, ← hsc y hy, (hu.apply_eq_cocycle_apply_transition a b y hy).2]
      rfl
    have hΨ : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a,
        firstRepBasePointAtOne + φ a y = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b y) (firstRepBasePointAtOne + φ b (𝒜.transition a b y)) := by
      intro y hy
      rw [map_add, positiveAction_firstRepBasePointAtOne hE hV hT (hd y hy), (hu.apply_eq_cocycle_apply_transition a b y hy).1]
      rfl
    have hφc : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, φ a y = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b y) (φ b (𝒜.transition a b y)) :=
      fun y hy => (hu.apply_eq_cocycle_apply_transition a b y hy).1
    have wB' := hW (P := bifundamentalDoubletFirstRep) (1 / 4) hV htr hnI (hsb.add ugb.contDiffOn_potential) ugb.contDiffOn_f
      (contDiffOn_const.add ugb.contDiffOn_spinor) hAc hff hΨ
    have wB0 := hW (P := bifundamentalDoubletFirstRep) (1 / 4) hV htr hnI hsb ugb.contDiffOn_f ugb.contDiffOn_spinor hsc hff hφc
    have wB0p := hW (P := bifundamentalDoubletFirstRep) (1 / 4) hV htr hnI hsb ugb.contDiffOn_f
      (contDiffOn_const.add ugb.contDiffOn_spinor) hsc hff hΨ
    intro x hx
    have hxb : 𝒜.transition a b x ∈ 𝒜.chartTargetOver O b := htr.isLocalIsometry.mapsTo hx
    have hpa := covariantDeriv_seed_add_eq_seedCovariantDeriv hSB uga.frame_isSmoothOn uga.contDiffOn_f uga.contDiffOn_spinor hx.2
    have hpb := covariantDeriv_seed_add_eq_seedCovariantDeriv hSB ugb.frame_isSmoothOn ugb.contDiffOn_f ugb.contDiffOn_spinor hxb
    refine ⟨hd x hx, htr.isLocalIsometry.norm_frameChange_apply x hx, (wB0.2 x hx).2.1, fun w => ?_⟩
    have j1 : bifundamentalDoubletFirstRep.selfDualCurrent 1 (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a)
          (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z) (fun z => firstRepBasePointAtOne + φ a z) x) (firstRepBasePointAtOne + φ a x) +
        bifundamentalDoubletFirstRep.selfDualCurrent 2 (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a)
          (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z) (fun z => firstRepBasePointAtOne + φ a z) x) (firstRepBasePointAtOne + φ a x) =
        pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (bifundamentalDoubletFirstRep.selfDualCurrent 1 (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b)
          (fun z => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) z + α b z) (fun z => firstRepBasePointAtOne + φ b z) (𝒜.transition a b x))
            (firstRepBasePointAtOne + φ b (𝒜.transition a b x)) +
          bifundamentalDoubletFirstRep.selfDualCurrent 2 (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b)
          (fun z => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) z + α b z) (fun z => firstRepBasePointAtOne + φ b z) (𝒜.transition a b x))
            (firstRepBasePointAtOne + φ b (𝒜.transition a b x))) := (wB'.2 x hx).2.2.2.2.1
    have j2 : bifundamentalDoubletFirstRep.selfDualCurrent 1 (seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x) (φ a x) +
        bifundamentalDoubletFirstRep.selfDualCurrent 2 (seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x) (φ a x) =
        pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (bifundamentalDoubletFirstRep.selfDualCurrent 1 (seedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (φ b) (𝒜.transition a b x))
          (φ b (𝒜.transition a b x)) + bifundamentalDoubletFirstRep.selfDualCurrent 2 (seedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (φ b) (𝒜.transition a b x))
          (φ b (𝒜.transition a b x))) := (wB0.2 x hx).2.2.2.2.1
    have j3 := (wB0p.2 x hx).2.2.2.2.1
    rw [hpa, hpb] at j3
    have hsplit : ∀ (B0 : CotangentTensor RepresentationSpace) (v : RepresentationSpace), bifundamentalDoubletFirstRep.selfDualCurrent 1 B0 firstRepBasePointAtOne + bifundamentalDoubletFirstRep.selfDualCurrent 2 B0 firstRepBasePointAtOne =
        (bifundamentalDoubletFirstRep.selfDualCurrent 1 B0 (firstRepBasePointAtOne + v) + bifundamentalDoubletFirstRep.selfDualCurrent 2 B0 (firstRepBasePointAtOne + v)) - (bifundamentalDoubletFirstRep.selfDualCurrent 1 B0 v + bifundamentalDoubletFirstRep.selfDualCurrent 2 B0 v) := by
      intro B0 v; rw [selfDualCurrent_add_right, selfDualCurrent_add_right]; abel
    unfold selfDualCurrentNonlinearPart
    rw [hsplit _ (φ a x), hsplit _ (φ b (𝒜.transition a b x))]
    change _ = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 _
    rw [map_smul, map_sub, map_sub, j1, j2, j3]
  refine ⟨fun u hu' hs => ⟨isContinuous_mul_of_tsupport_subset h𝒜 hu' hO hs (fun a => ?_) (fun a b x hx => ?_),
    isContinuous_mul_of_tsupport_subset h𝒜 hu' hO hs (fun a => ?_) (fun a b x hx => ?_),
    isContinuous_mul_of_tsupport_subset h𝒜 hu' hO hs (fun a => ?_) (fun a b x hx => ?_),
    isContinuous_mul_of_tsupport_subset h𝒜 hu' hO hs (fun a => ?_) (fun a b x hx => ?_)⟩, fun a b x hx => ⟨?_, (key a b x hx).2.2.2⟩⟩
  · exact (hu.isUnitaryGauge a).contDiffOn_potential.continuousOn.norm.pow 2
  · obtain ⟨hd, horth, -⟩ := key a b x hx
    show ‖α a x‖ ^ 2 = ‖α b (𝒜.transition a b x)‖ ^ 2
    rw [(hu.apply_eq_cocycle_apply_transition a b x hx).2]
    exact congrArg (· ^ 2) ((hI.norm_cotangentTensorMap (κ := B.adjointCocycle a b x) horth
      (fun v => InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (hd.snd_snd_mem_unitary hE hV) v)).1 _)
  · exact (hu.isUnitaryGauge a).contDiffOn_spinor.continuousOn.norm.pow 2
  · obtain ⟨hd, -⟩ := key a b x hx
    show ‖φ a x‖ ^ 2 = ‖φ b (𝒜.transition a b x)‖ ^ 2
    rw [(hu.apply_eq_cocycle_apply_transition a b x hx).1]
    erw [norm_positiveAction hE hV hd.mem_unitary]
  · have uga := hu.isUnitaryGauge a
    have hsm := hSB _ _ _ uga.frame_isSmoothOn uga.contDiffOn_f
    exact (contDiffOn_covariantDeriv uga.frame_isSmoothOn (contDiffOn_twistedConnection bifundamentalDoubletFirstRep uga.frame_isSmoothOn hsm.2.2.2.1 hsm.1)
      uga.contDiffOn_spinor).continuousOn.norm.pow 2
  · show ‖seedCovariantDeriv _ _ _ x‖ ^ 2 = ‖seedCovariantDeriv _ _ _ (𝒜.transition a b x)‖ ^ 2
    rw [(key a b x hx).2.2.1]
  · exact (continuous_polarizedMomentMapJKNorm.comp_continuousOn (hu.isUnitaryGauge a).contDiffOn_spinor.continuousOn).pow 2
  · obtain ⟨hd, -⟩ := key a b x hx
    show polarizedMomentMapJKNorm (φ a x) ^ 2 = polarizedMomentMapJKNorm (φ b (𝒜.transition a b x)) ^ 2
    rw [(hu.apply_eq_cocycle_apply_transition a b x hx).1]
    erw [polarizedMomentMapJKNorm_positiveAction hE hV hT hd]
  · obtain ⟨hd, horth, -⟩ := key a b x hx
    rw [(hu.apply_eq_cocycle_apply_transition a b x hx).2, (hu.apply_eq_cocycle_apply_transition a b x hx).1]
    exact symbolPairingCurrent_cotangentTensorMap_positiveAction hE hV hT hd (hS.symbol_equivariant hV hd.mem_unitary).1 horth _ _

end DiagonalTransitionInvariance
end MonopoleEquations
