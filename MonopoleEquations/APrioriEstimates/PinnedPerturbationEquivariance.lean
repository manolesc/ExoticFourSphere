import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.APrioriEstimates.SelfDualCurvatureTransition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations.PinnedPerturbation
open MonopoleEquations MonopoleEquations.SelfDualCurrentCovariance

def selfDualTmul (u : SelfDualTensor ℝ) (ξ : RankTwoGaugeAlgebra) : SelfDualTensor RankTwoGaugeAlgebra := WithLp.toLp 2 fun c => u c • ξ

theorem toLp_curvatureComponent_eq (n : RepresentationSpace → RankTwoGaugeAlgebra) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace) (v : RepresentationSpace) :
    (WithLp.toLp 2 fun c => curvatureEquationRhs n e f ρ lam c (x, v) : SelfDualTensor RankTwoGaugeAlgebra) =
      (lam x ^ 2 - 1) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v + ρ x • selfDualTmul (quarterTwistSelfDualCurvature e f x - lam x ^ 2 • unitSelfDualI) (n v) := by
  ext1 c
  simp [curvatureEquationRhs, selfDualTmul, smul_smul]

theorem selfDualTensorMap_selfDualTmul (p : ℍ) (κ : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra) (u : SelfDualTensor ℝ) (ξ : RankTwoGaugeAlgebra) :
    selfDualTensorMap p κ (selfDualTmul u ξ) = selfDualTmul (selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) u) (κ ξ) := by
  ext1 c
  simp [selfDualTensorMap_apply, selfDualTmul, Finset.sum_smul, smul_smul]

theorem selfDualTmul_smul_left (c : ℝ) (u : SelfDualTensor ℝ) (ξ : RankTwoGaugeAlgebra) : selfDualTmul (c • u) ξ = c • selfDualTmul u ξ := by
  ext1 i; simp [selfDualTmul, smul_smul]

theorem selfDualTmul_smul_right (c : ℝ) (u : SelfDualTensor ℝ) (ξ : RankTwoGaugeAlgebra) : selfDualTmul u (c • ξ) = c • selfDualTmul u ξ := by
  ext1 i; simp [selfDualTmul, smul_smul, mul_comm]

theorem selfDualTensorMap_unitSelfDualI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) :
    selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) unitSelfDualI = conjImMatrix p 0 0 • unitSelfDualI := by
  obtain ⟨-, -, -, h10, h20⟩ := conjImMatrix_entries_of_normalizesImagI hN hp
  ext1 c
  fin_cases c <;> simp [SelfDualCurvatureTransform.selfDualTensorMap_one_apply, unitSelfDualI, Fin.sum_univ_three, h10, h20]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem finiteAtlas_properties [h : Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := h.out 𝒜

theorem localize_eq_transition_of_mem_overlap [Fact AtlasPropertiesHold] (u : X → ℝ) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize u a x = 𝒜.localize u b (𝒜.transition a b x) :=
  (finiteAtlas_properties 𝒜).isCompatible_localize u a b x hx

theorem isTransition_overlap_inter_open [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] (M : CompatibleMetric B) {Ω : Set X} (hΩ : IsOpen Ω) (a b : Fin 𝒜.numCharts) :
    IsTransition (M.frame a) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) (M.frame b) (𝒜.chartTarget b) (𝒜.transition a b) (B.liftedTransition a b) :=
  (Fact.out : TransitionGroupoidLaws).isTransition_of_subset (M.isTransition a b)
    (((finiteAtlas_properties 𝒜).isOpen_overlap a b).inter ((finiteAtlas_properties 𝒜).isOpen_chartImage Ω hΩ a))
    Set.inter_subset_left

theorem mem_of_cutoff_ne_zero {S : ConformalStructureData B} {Ω : Set X} (hS : S.Admissible Ω) {p : X} (h : S.cutoff p ≠ 0) : p ∈ Ω :=
  hS.tsupport_cutoff_subset (subset_tsupport _ h)

theorem pinnedPerturbation_comp_transition [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties] [Fact SelfDualCurrentIdentities]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {S : ConformalStructureData B} {Ω : Set X} (hS : S.Admissible Ω) (σ : ℝ)
    (lam : X → ℝ) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (v : RepresentationSpace) :
    S.pinnedPerturbation n σ lam a x (B.positiveActionCocycle a b x v) = B.equationCocycle a b x (S.pinnedPerturbation n σ lam b (𝒜.transition a b x) v) := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hku : B.liftedTransition a b x ∈ unitary (SpinGaugeMonoid 2 2) := B.liftedTransition_mem_unitary a b x hx
  obtain ⟨-, -, -, hp, hq, hg, -, -⟩ := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hku
  have hfb : ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor b) (𝒜.chartTarget b) := (finiteAtlas_properties 𝒜).isSmooth_localize hS.contMDiff_conformalFactor b
  have hfe : ∀ y ∈ 𝒜.overlap a b, 𝒜.localize S.conformalFactor a y = 𝒜.localize S.conformalFactor b (𝒜.transition a b y) := fun y hy => localize_eq_transition_of_mem_overlap S.conformalFactor hy
  have hρ : 𝒜.localize S.cutoff a x = 𝒜.localize S.cutoff b (𝒜.transition a b x) := localize_eq_transition_of_mem_overlap S.cutoff hx
  have hl : 𝒜.localize lam a x = 𝒜.localize lam b (𝒜.transition a b x) := localize_eq_transition_of_mem_overlap lam hx
  have hΩ : σ * 𝒜.localize S.cutoff a x ≠ 0 → x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a := fun h =>
    ⟨hx, (finiteAtlas_properties 𝒜).overlap_subset a b hx, mem_of_cutoff_ne_zero hS (right_ne_zero_of_mul h)⟩
  have hTr := isTransition_overlap_inter_open S.metric hS.isOpen a b
  have hN : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, NormalizesImagI (B.liftedTransition a b y).1 := fun y hy => hS.normalizesImagIOn a b y hy
  have hF : (WithLp.toLp 2 fun c => curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y)
        (𝒜.localize lam a) c (x, bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) v) : SelfDualTensor RankTwoGaugeAlgebra) =
      selfDualTensorMap (B.liftedTransition a b x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) (WithLp.toLp 2 fun c => curvatureEquationRhs n (S.metric.frame b) (𝒜.localize S.conformalFactor b)
        (fun y => σ * 𝒜.localize S.cutoff b y) (𝒜.localize lam b) c (𝒜.transition a b x, v)) := by
    rw [toLp_curvatureComponent_eq, toLp_curvatureComponent_eq, map_add, map_smul, map_smul, selfDualTensorMap_selfDualTmul, hl, ← hρ]
    have htm := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hku).2.2.2.2.2.2.2 firstRepCouplings v v
    rw [htm]
    congr 1
    by_cases h0 : σ * 𝒜.localize S.cutoff a x = 0
    · rw [h0, zero_smul, zero_smul]
    · have hxΩ := hΩ h0
      have hNx := hN x hxΩ
      have hdiag := hS.hasDiagonalTransitions a b x hx
      have hn1 : n (bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) v) = conjImMatrix (B.liftedTransition a b x).1 0 0 • InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2 (n v) := by
        show n (bifundamentalDoubletFirstRep.quaternionMul (B.liftedTransition a b x).1 (bifundamentalDoubletFirstRep.groupAction (B.liftedTransition a b x).2.2 v)) = _
        rw [hT.apply_quaternionMul _ hp hNx, hT.apply_groupAction _ hg v]
      have hph := quarterTwistSelfDualCurvature_eq_of_isTransition hTr hN hfb (fun y hy => hfe y hy.1) hxΩ
      have hu : quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x - 𝒜.localize lam b (𝒜.transition a b x) ^ 2 • unitSelfDualI =
          conjImMatrix (B.liftedTransition a b x).1 0 0 • selfDualTensorMap (B.liftedTransition a b x).1 (1 : ℝ →L[ℝ] ℝ)
            (quarterTwistSelfDualCurvature (S.metric.frame b) (𝒜.localize S.conformalFactor b) (𝒜.transition a b x) - 𝒜.localize lam b (𝒜.transition a b x) ^ 2 • unitSelfDualI) := by
        obtain ⟨-, -, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI hNx hp
        rw [hph, map_sub, map_smul, selfDualTensorMap_unitSelfDualI hNx hp]
        linear_combination (norm := module) h00 • (𝒜.localize lam b (𝒜.transition a b x) ^ 2 • unitSelfDualI)
      rw [hn1, hu, selfDualTmul_smul_left, selfDualTmul_smul_right, smul_smul, smul_smul]
      obtain ⟨-, -, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI hNx hp
      rw [mul_assoc, ← sq, h00, mul_one]
      rfl
  have hD : chiralEquationRhs (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y) (x, bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) v) =
      bifundamentalDoubletFirstRep.negativeAction (B.liftedTransition a b x) (chiralEquationRhs (S.metric.frame b) (𝒜.localize S.conformalFactor b) (fun y => σ * 𝒜.localize S.cutoff b y) (𝒜.transition a b x, v)) := by
    simp only [chiralEquationRhs, map_add, map_smul]
    rw [sum_directionalDeriv_smul_symbol_eq_of_isTransition hP (S.metric.isTransition a b) hfb hfe hx v, ← hρ]
    congr 1
    by_cases h0 : σ * 𝒜.localize S.cutoff a x = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [sum_symbol_connectionFormJKPart_eq_of_isTransition hP hTr hN (hΩ h0) v]
  have e1 : B.positiveActionCocycle a b x v = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) v := rfl
  simp only [ConformalStructureData.pinnedPerturbation, equationRhs, e1]
  rw [hF, hD]
  rfl

end

theorem conjImMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem selfDualTensorMap_one_apply (κ : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra) (w : SelfDualTensor RankTwoGaugeAlgebra) : selfDualTensorMap 1 κ w = WithLp.toLp 2 fun a => κ (w a) := by
  ext1 a
  simp [selfDualTensorMap_apply, conjImMatrix_one]

theorem selfDualTensorMap_one_one (u : SelfDualTensor ℝ) : selfDualTensorMap 1 (1 : ℝ →L[ℝ] ℝ) u = u := by
  ext1 a; simp [SelfDualCurvatureTransform.selfDualTensorMap_one_apply, conjImMatrix_one]

theorem scaledMomentMap_groupAction [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance] {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (bifundamentalDoubletFirstRep.groupAction g v) (bifundamentalDoubletFirstRep.groupAction g v) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hk : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hg
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> simp [Prod.ext_iff, h1, h2]
  have := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hk).2.2.2.2.2.2.2 firstRepCouplings v v
  simpa [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one] using this

theorem perturbationDirection_groupAction [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (e : Frame) (f ρ : RealFourSpace → ℝ) (x : RealFourSpace) (g : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) :
    chiralEquationRhs e f ρ (x, bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (chiralEquationRhs e f ρ (x, v)) := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hc : ∀ (p : ℍ) (w : RepresentationSpace), bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g w) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul p w) := fun p w => by
    have := congrArg (fun L : RepresentationSpace →L[ℝ] RepresentationSpace => L w) (hP.groupAction_commute_quaternionMul g p)
    simpa using this.symm
  simp only [chiralEquationRhs, map_add, map_smul, map_sum, QuaternionicRepresentation.symbol, hc]

theorem pinnedPerturbation_groupAction [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance] [Fact FibreAlgebraOperationsContinuousLinear] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (S : ConformalStructureData B)
    (σ : ℝ) (lam : X → ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    S.pinnedPerturbation n σ lam a x (bifundamentalDoubletFirstRep.groupAction g v) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (S.pinnedPerturbation n σ lam a x v) := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have h := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 RepresentationSpace bifundamentalDoubletFirstRep hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (InfinitesimalGaugeAlgebra.adjointAction g)
    (bifundamentalDoubletFirstRep.groupAction g) (bifundamentalDoubletFirstRep.groupAction g)
  have hρY : ∀ y : EquationFibre 2 2 RepresentationSpace, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y =
      WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst, bifundamentalDoubletFirstRep.groupAction g y.snd) := by
    intro y
    show WithLp.toLp 2 (selfDualTensorMap 1 (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart y.fst, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).negativePart y.snd) = _
    rw [show (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g from h.2.1, show (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).negativePart = bifundamentalDoubletFirstRep.groupAction g from h.2.2.2]
  have hF : (WithLp.toLp 2 fun c => curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y)
        (𝒜.localize lam a) c (x, bifundamentalDoubletFirstRep.groupAction g v) : SelfDualTensor RankTwoGaugeAlgebra) =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (WithLp.toLp 2 fun c => curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a)
        (fun y => σ * 𝒜.localize S.cutoff a y) (𝒜.localize lam a) c (x, v)) := by
    rw [toLp_curvatureComponent_eq, toLp_curvatureComponent_eq, scaledMomentMap_groupAction hg, hT.apply_groupAction g hg v, map_add, map_smul, map_smul, selfDualTensorMap_selfDualTmul,
      selfDualTensorMap_one_one]
  rw [hρY]
  simp only [ConformalStructureData.pinnedPerturbation, equationRhs]
  rw [hF, perturbationDirection_groupAction]
  rfl

theorem pinnedPerturbation_chargeConj [Fact RepsHaveConjFactorLift] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (S : ConformalStructureData B)
    (σ : ℝ) (lam : X → ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (v : RepresentationSpace) :
    S.pinnedPerturbation n σ lam a x (bifundamentalSumConj v) = EquationFibre.chargeConj 0 bifundamentalSumConj (S.pinnedPerturbation n σ lam a x v) := by
  have hC : bifundamentalDoubletFirstRep.IsConjFactorLift 0 bifundamentalSumConj := (Fact.out : RepsHaveConjFactorLift).2.1
  have hq : ∀ (p : ℍ) (w : RepresentationSpace), bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalSumConj w) = bifundamentalSumConj (bifundamentalDoubletFirstRep.quaternionMul p w) := fun p w => by
    have := congrArg (fun L : RepresentationSpace →L[ℝ] RepresentationSpace => L w) (hC.commute_quaternionMul p)
    simpa using this.symm
  have hsc : ∀ ξ : RankTwoGaugeAlgebra, InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (InfinitesimalGaugeAlgebra.conjFactorDifferential 0 ξ) = InfinitesimalGaugeAlgebra.conjFactorDifferential 0 (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ξ) := fun ξ => by
    ext1 α; simp [InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale]; ring
  have htm : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (bifundamentalSumConj v) (bifundamentalSumConj v) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential 0) (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) := by
    rw [selfDualTensorMap_one_apply]
    ext1 c
    simp [QuaternionicRepresentation.scaledMomentMap, hC.polarizedMomentMap_map_map, hsc]
  have hF : (WithLp.toLp 2 fun c => curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y)
        (𝒜.localize lam a) c (x, bifundamentalSumConj v) : SelfDualTensor RankTwoGaugeAlgebra) =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential 0) (WithLp.toLp 2 fun c => curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a)
        (fun y => σ * 𝒜.localize S.cutoff a y) (𝒜.localize lam a) c (x, v)) := by
    rw [toLp_curvatureComponent_eq, toLp_curvatureComponent_eq, htm, hT.apply_bifundamentalSumConj v, map_add, map_smul, map_smul, selfDualTensorMap_selfDualTmul, selfDualTensorMap_one_one]
  have hD : chiralEquationRhs (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y) (x, bifundamentalSumConj v) =
      bifundamentalSumConj (chiralEquationRhs (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y) (x, v)) := by
    simp only [chiralEquationRhs, map_add, map_smul, map_sum, QuaternionicRepresentation.symbol, hq]
  simp only [ConformalStructureData.pinnedPerturbation, equationRhs, EquationFibre.chargeConj]
  rw [hF, hD]
  rfl
end MonopoleEquations.PinnedPerturbation
