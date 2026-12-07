import MonopoleEquations.ThinTubeGluing.OperatorGaugeTransformFormulas
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquationGaugeEquivariance
open DeformationOperatorStructure

theorem differentiableAt_of_contDiffOn_of_mem {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace} {f : RealFourSpace → W} {x : RealFourSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  ((hf.differentiableOn (by simp)) x hx).differentiableAt (hU.mem_nhds hx)

theorem fieldSymmetryAction_one_one_fst (g : GaugeAmbientAlgebra 2 2) (w : FieldSpace) :
    (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) w).fst = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w.fst := by
  have h : (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) w).fst =
      pullbackTensorMap (leftRightMulCLM (star (1 : ℍ)) (star (1 : ℍ))) (InfinitesimalGaugeAlgebra.adjointAction g) w.fst := rfl
  rw [h, star_one, leftRightMulCLM_one_one]

theorem fderiv_apply_map_eq_of_intertwining {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hd : ∀ w, DifferentiableAt ℝ f w) (L : E →L[ℝ] E)
    (M : F →L[ℝ] F) (h : ∀ w, f (L w) = M (f w)) (w φ : E) :
    fderiv ℝ f (L w) (L φ) = M (fderiv ℝ f w φ) := by
  have hL := (hd (L w)).hasFDerivAt.comp w L.hasFDerivAt
  have hR := M.hasFDerivAt.comp w (hd w).hasFDerivAt
  have h1 : f ∘ L = M ∘ f := funext h
  rw [h1] at hL
  have h2 := congrArg (fun T : E →L[ℝ] F => T φ) (hL.unique hR)
  exact h2

theorem fderiv_groupAction_eq_equationSymmetryAction {U : Set RealFourSpace} {N : RealFourSpace → MatterSpace → EquationSpace} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ))
    (hq : ∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v))
    {x : RealFourSpace} (hx : x ∈ U) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (w φ : MatterSpace) :
    fderiv ℝ (N x) (bifundamentalDoubletFirstRep.groupAction g w) (bifundamentalDoubletFirstRep.groupAction g φ) = equationSymmetryAction (1, 1, g) (fderiv ℝ (N x) w φ) := by
  have hd : ∀ w, DifferentiableAt ℝ (N x) w := fun w => by
    have h1 : ContDiffAt ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, w) :=
      hN.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
    exact (h1.differentiableAt (by simp)).comp w ((differentiableAt_const x).prodMk differentiableAt_id)
  exact fderiv_apply_map_eq_of_intertwining hd (bifundamentalDoubletFirstRep.groupAction g) (equationSymmetryAction (1, 1, g)) (hq x hx g hg) w φ

theorem equationSymmetryAction_one_one_fst (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) :
    (equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) y).fst = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst := rfl

theorem contDiffOn_fieldSymmetryAction [Fact FrameChangeActionProperties] {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) {v : RealFourSpace → FieldSpace}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun y => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)) U := by
  have hX : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) :=
    (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : ContDiffOn ℝ ∞ (fun y => (((1 : ℍ), (1 : ℍ), g y) : SpinGaugeMonoid 2 2)) U :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hg.contDiffOn)
  exact (hX.comp_contDiffOn hk).clm_apply hv

end EquationGaugeEquivariance
open EquationGaugeEquivariance DeformationOperatorStructure

theorem operatorsGaugeEquivariant_of_covariance [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact FrameChangeActionProperties] : OperatorsGaugeEquivariant := by
  intro e U N c v ξ g he hN hq hc hv hξ hg x hx
  have hU := he.isOpen
  have hgx := hg.mem_unitary x hx
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := contDiffOn_withLp_fst hc
  have hΦ : ContDiffOn ℝ ∞ (spinorPart c) U := contDiffOn_withLp_snd hc
  have hv' := contDiffOn_fieldSymmetryAction hg hv
  have hfa : (fun y => (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)).fst) =
      fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) ((v y).fst) := funext fun y => fieldSymmetryAction_one_one_fst _ _
  have hsn : (fun y => (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)).snd) =
      fun y => bifundamentalDoubletFirstRep.groupAction (g y) ((v y).snd) := funext fun y => fieldSymmetryAction_one_one_snd _ _
  have ha : DifferentiableAt ℝ (fun y => (v y).fst) x := differentiableAt_of_contDiffOn_of_mem hU (contDiffOn_withLp_fst hv) hx
  have ha' : DifferentiableAt ℝ (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) ((v y).fst)) x :=
    hfa ▸ differentiableAt_of_contDiffOn_of_mem hU (contDiffOn_withLp_fst hv') hx
  have hδ := codiffSelfDualOperator_adjointAction he hg (potentialPart c) hx ha ha'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply withLp_prod_ext
    · ext i : 1
      show -(covariantDeriv e (adjointConnection (gaugeTransform e g (potentialPart c))) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (ξ y)) x) i =
        (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g x) (infinitesimalGaugeAction e c ξ x)).fst i
      rw [fieldSymmetryAction_one_one_fst_eq_ad]
      show -(covariantDeriv e (adjointConnection (gaugeTransform e g (potentialPart c))) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (ξ y)) x) i =
        InfinitesimalGaugeAlgebra.adjointAction (g x) ((-(covariantDeriv e (adjointConnection (potentialPart c)) ξ x)) i)
      simp only [PiLp.neg_apply, covariantDeriv_apply, map_neg]
      rw [covariantDerivAlong_apply_of_isParallel hU (isParallel_adjointConnection_gaugeTransform he hg (potentialPart c)) hx (differentiableAt_of_contDiffOn_of_mem hU hξ hx) i]
    · show bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (g x) (ξ x)) (bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd) =
        (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g x) (infinitesimalGaugeAction e c ξ x)).snd
      rw [fieldSymmetryAction_one_one_snd]
      show _ = bifundamentalDoubletFirstRep.groupAction (g x) (bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (c x).snd)
      have h := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L (c x).snd) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hgx (ξ x))
      simp only [ContinuousLinearMap.mul_apply] at h
      exact h.symm
  · show (codiffSelfDualOperator e (adjointConnection (gaugeTransform e g (potentialPart c))) (fun y => (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)).fst) x).fst -
        (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd)
          (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g x) (v x)).snd) =
      InfinitesimalGaugeAlgebra.adjointAction (g x) ((codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) x).fst -
        (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c x).snd (v x).snd))
    rw [hfa, hδ, fieldSymmetryAction_one_one_snd, infinitesimalActionDual_groupAction hgx, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, map_sub, map_smul]
    rfl
  · have hz : bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g x) (spinorPart c x))
          (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g x) (v x)) =
        WithLp.toLp 2 (WithLp.toLp 2 (InfinitesimalGaugeAlgebra.adjointAction (g x) (bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (spinorPart c x) (v x)).fst.fst,
          selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) (bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (spinorPart c x) (v x)).fst.snd),
          bifundamentalDoubletFirstRep.negativeAction ((1 : ℍ), (1 : ℍ), g x) (bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (spinorPart c x) (v x)).snd) :=
      (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant firstRepCouplings (spinorPart c x) (v x).fst (v x).snd bifundamentalDoubletFirstRep_isQuaternionicUnitary (one_one_mem_unitary_spinGaugeMonoid hgx)
    rw [positiveAction_one_one, negativeAction_one_one] at hz
    have hD := (chiralOperator_and_curvatureResidual_gaugeTransform he hg hA (contDiffOn_withLp_snd hv) hx).1
    have hw : bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (gaugeTransform e g (potentialPart c)) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorPart c y))
        (fun y => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)) x =
        WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection (gaugeTransform e g (potentialPart c))) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) ((v y).fst)) x,
          bifundamentalDoubletFirstRep.chiralOperator e (gaugeTransform e g (potentialPart c)) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) ((v y).snd)) x) +
        bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (bifundamentalDoubletFirstRep.groupAction (g x) (spinorPart c x)) (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g x) (v x)) := by
      rw [← hfa, ← hsn]; rfl
    rw [hz, hδ, hD] at hw
    have hL : periodicLinearizedEquations e N (fieldGaugeTransform e g c) (fun y => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)) x =
        WithLp.toLp 2 ((bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (gaugeTransform e g (potentialPart c)) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorPart c y))
          (fun y => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)) x).fst.snd,
          (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (gaugeTransform e g (potentialPart c)) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorPart c y))
          (fun y => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)) x).snd) -
        fderiv ℝ (N x) (bifundamentalDoubletFirstRep.groupAction (g x) (spinorPart c x)) (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g x) (v x)).snd := rfl
    have hL0 : periodicLinearizedEquations e N c v x = WithLp.toLp 2 ((bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).fst.snd,
        (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).snd) - fderiv ℝ (N x) (spinorPart c x) (v x).snd := rfl
    rw [hL, hL0, hw, fieldSymmetryAction_one_one_snd, fderiv_groupAction_eq_equationSymmetryAction hU hN hq hx hgx, map_sub]
    congr 1
    apply withLp_prod_ext
    · rw [equationSymmetryAction_one_one_fst]
      simp only [QuaternionicRepresentation.deformationOperator, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, map_add,
        orthogonalSumProd_snd]
      rfl
    · rw [equationSymmetryAction_one_one_snd]
      simp only [QuaternionicRepresentation.deformationOperator, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, map_add,
        orthogonalSumProd_snd]
  · obtain ⟨h1, h2⟩ := chiralOperator_and_curvatureResidual_gaugeTransform he hg hA hΦ hx
    apply withLp_prod_ext
    · show bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (gaugeTransform e g (potentialPart c)) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorPart c y)) x = _
      rw [h2]; rfl
    · show bifundamentalDoubletFirstRep.chiralOperator e (gaugeTransform e g (potentialPart c)) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorPart c y)) x = _
      rw [h1, equationSymmetryAction_one_one_snd]; rfl

instance instFactOperatorsGaugeEquivariant
    [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact FrameChangeActionProperties] : Fact OperatorsGaugeEquivariant :=
  ⟨operatorsGaugeEquivariant_of_covariance⟩

end MonopoleEquations
