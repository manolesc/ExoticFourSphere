import MonopoleEquations.ThinTubeGluing.InvariantDeformationOperator
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeSymmetryEquivariance
scoped instance instContinuousSMulEquationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul
scoped instance instContinuousSMulMatterSpace : ContinuousSMul ℝ MatterSpace := IsBoundedSMul.continuousSMul

section
variable {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : SpinGaugeMonoid 2 2} {c v : RealFourSpace → FieldSpace} {N : RealFourSpace → MatterSpace → EquationSpace}

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem differentiableAt_of_contDiffOn_prod (hU : IsOpen U) (hNs : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ)) :
    ∀ y ∈ U, ∀ w, DifferentiableAt ℝ (N y) w := by
  intro y hy w
  have h1 : ContDiffAt ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (y, w) :=
    hNs.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)
  have h2 : DifferentiableAt ℝ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (y, w) := h1.differentiableAt (by simp)
  exact h2.comp w ((differentiableAt_const y).prodMk differentiableAt_id)

theorem fderiv_positiveAction_eq_equationSymmetryAction (htr : IsTransition e U e U ψ (fun _ => k))
    (hNs : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ))
    (hN : ∀ x ∈ U, ∀ w, N x (bifundamentalDoubletFirstRep.positiveAction k w) = equationSymmetryAction k (N (ψ x) w)) :
    ∀ x ∈ U, ∀ w φ, fderiv ℝ (N x) (bifundamentalDoubletFirstRep.positiveAction k w) (bifundamentalDoubletFirstRep.positiveAction k φ) = equationSymmetryAction k (fderiv ℝ (N (ψ x)) w φ) := by
  intro x hx w φ
  have hd := differentiableAt_of_contDiffOn_prod htr.isLocalIsometry.source_smoothOn.isOpen hNs
  have hL : HasFDerivAt (N x ∘ bifundamentalDoubletFirstRep.positiveAction k) ((fderiv ℝ (N x) (bifundamentalDoubletFirstRep.positiveAction k w)).comp (bifundamentalDoubletFirstRep.positiveAction k)) w :=
    HasFDerivAt.comp w (hd x hx (bifundamentalDoubletFirstRep.positiveAction k w)).hasFDerivAt (bifundamentalDoubletFirstRep.positiveAction k).hasFDerivAt
  have hR : HasFDerivAt (equationSymmetryAction k ∘ N (ψ x)) ((equationSymmetryAction k).comp (fderiv ℝ (N (ψ x)) w)) w :=
    HasFDerivAt.comp w (equationSymmetryAction k).hasFDerivAt (hd (ψ x) (htr.isLocalIsometry.mapsTo hx) w).hasFDerivAt
  have h1 : N x ∘ bifundamentalDoubletFirstRep.positiveAction k = equationSymmetryAction k ∘ N (ψ x) := by
    funext w; exact hN x hx w
  have hL2 : HasFDerivAt (equationSymmetryAction k ∘ N (ψ x)) ((fderiv ℝ (N x) (bifundamentalDoubletFirstRep.positiveAction k w)).comp (bifundamentalDoubletFirstRep.positiveAction k)) w := by
    rw [← h1]; exact hL
  have h3 := DFunLike.congr_fun (hL2.unique hR) φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h3
  exact h3

theorem linearizedEquations_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance]
    (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x)))
    (hvs : ContDiffOn ℝ ∞ v U) (hv : ∀ x ∈ U, v x = fieldSymmetryAction k (v (ψ x)))
    (hNs : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ))
    (hN : ∀ x ∈ U, ∀ w, N x (bifundamentalDoubletFirstRep.positiveAction k w) = equationSymmetryAction k (N (ψ x) w)) :
    ∀ x ∈ U, periodicLinearizedEquations e N c v x = equationSymmetryAction k (periodicLinearizedEquations e N c v (ψ x)) := by
  intro x hx
  have hdo := deformationOperator_eq_of_invariant hk htr hcs hc hvs hv firstRepCouplings x hx
  show WithLp.toLp 2 ((bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).fst.snd, (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).snd) -
      fderiv ℝ (N x) (c x).snd (v x).snd = equationSymmetryAction k (WithLp.toLp 2
      ((bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v (ψ x)).fst.snd, (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v (ψ x)).snd) -
      fderiv ℝ (N (ψ x)) (c (ψ x)).snd (v (ψ x)).snd)
  rw [hdo.2.1, hdo.2.2, map_sub, hc x hx, hv x hx, fieldSymmetryAction_snd, fieldSymmetryAction_snd, fderiv_positiveAction_eq_equationSymmetryAction htr hNs hN x hx]
  rfl

theorem gaugeFixing_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance]
    (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x)))
    (hvs : ContDiffOn ℝ ∞ v U) (hv : ∀ x ∈ U, v x = fieldSymmetryAction k (v (ψ x))) :
    ∀ x ∈ U, balancedGaugeCondition e c v x = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (balancedGaugeCondition e c v (ψ x)) := by
  intro x hx
  show (codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) x).fst - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c x).snd (v x).snd) =
    InfinitesimalGaugeAlgebra.adjointAction k.2.2 ((codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) (ψ x)).fst -
      (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c (ψ x)).snd (v (ψ x)).snd))
  rw [codiffSelfDualOperator_eq_of_invariant hk htr hcs hc hvs hv x hx, hc x hx, hv x hx, fieldSymmetryAction_snd, fieldSymmetryAction_snd, infinitesimalActionDual_positiveAction hk, map_sub, map_smul,
    InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
  rfl

theorem infinitesimalAction_adjointAction_positiveAction (hg : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) (φ : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) (bifundamentalDoubletFirstRep.positiveAction k φ) = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.infinitesimalAction ξ φ) := by
  have h1 := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L φ) (isQuaternionicUnitary_bifundamentalDoubletFirstRep.groupAction_mul_infinitesimalAction hg ξ)
  have h2 := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L (bifundamentalDoubletFirstRep.groupAction k.2.2 φ)) (isQuaternionicUnitary_bifundamentalDoubletFirstRep.infinitesimalAction_mul_quaternionMul_comm (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) k.1)
  simp only [ContinuousLinearMap.mul_apply] at h1 h2
  show bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) (bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 φ)) = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 (bifundamentalDoubletFirstRep.infinitesimalAction ξ φ))
  rw [h1, ← h2]

theorem infinitesimalGaugeAction_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact FieldEquationTransitionCovariance]
    (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) {ξ : RealFourSpace → GaugeAlgebra}
    (hξs : ContDiffOn ℝ ∞ ξ U) (hξ : ∀ x ∈ U, ξ x = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (ξ (ψ x))) :
    ∀ x ∈ U, infinitesimalGaugeAction e c ξ x = fieldSymmetryAction k (infinitesimalGaugeAction e c ξ (ψ x)) := by
  intro x hx
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (u := ξ) (u' := ξ) htr.isLocalIsometry (isParallel_adjointConnection_pullback htr hc)
    (contDiffOn_adjointConnection (contDiffOn_potentialPart hcs)) hξs hξ x hx).1
  have hg : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary isQuaternionicUnitary_bifundamentalDoubletFirstRep hk).2.2.2.2.2.1
  refine withLp_prod_ext ?_ ?_
  · show -covariantDeriv e (adjointConnection (potentialPart c)) ξ x = (fieldSymmetryAction k (infinitesimalGaugeAction e c ξ (ψ x))).fst
    rw [fieldSymmetryAction_fst, hcov]; exact (map_neg (pullbackTensorMap (SpinGaugeMonoid.frameChange (fun _ => k) x) (InfinitesimalGaugeAlgebra.adjointAction k.2.2)) _).symm
  · show bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (spinorPart c x) = (fieldSymmetryAction k (infinitesimalGaugeAction e c ξ (ψ x))).snd
    rw [fieldSymmetryAction_snd, hξ x hx, spinorPart_eq_positiveAction_of_invariant hc x hx, infinitesimalAction_adjointAction_positiveAction hg]; rfl

end
end TubeSymmetryEquivariance
end MonopoleEquations
