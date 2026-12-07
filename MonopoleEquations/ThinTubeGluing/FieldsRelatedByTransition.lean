import MonopoleEquations.ThinTubeGluing.SymmetryActionDeckPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem contDiffOn_potentialPart {U : Set RealFourSpace} {c : RealFourSpace → FieldSpace} (h : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialPart c) U :=
  (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h
theorem contDiffOn_matterPart {U : Set RealFourSpace} {c : RealFourSpace → FieldSpace} (h : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorPart c) U :=
  (WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} {A : GaugePotential 2 2} (h : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have hi : ContDiffOn ℝ ∞ (fun x => A x i) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn h
  exact (InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).contDiff.comp_contDiffOn hi

theorem contDiffOn_positiveSpinorConnection {U : Set RealFourSpace} {e : Frame} (he : e.IsSmoothOn U) {A : GaugePotential 2 2} (h : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have hi : ContDiffOn ℝ ∞ (fun x => A x i) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn h
  have hs : ContDiffOn ℝ ∞ (fun x => e.selfDualConnectionForm x i) U := contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i
  exact (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn hs).add (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn hi)

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}

theorem norm_transition_components_eq_one (hT : IsTransition e U e' U' ψ k) {x : RealFourSpace} (hx : x ∈ U) :
    ‖(k x).1‖ = 1 ∧ ‖(k x).2.1‖ = 1 ∧ (k x).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ (∀ v, ‖bifundamentalDoubletFirstRep.positiveAction (k x) v‖ = ‖v‖) :=
  have h := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid (hT.mem_unitary x hx)
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.1⟩

structure FieldsRelatedByTransition (e : Frame) (U : Set RealFourSpace) (e' : Frame) (U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2)
    (c c' : RealFourSpace → FieldSpace) : Prop where
  isTransition : IsTransition e U e' U' ψ k
  contDiffOn : ContDiffOn ℝ ∞ c' U'
  potentialPart_eq : ∀ x ∈ U, potentialPart c x = transitionPotential e ψ k (potentialPart c') x
  spinorPart_eq : ∀ x ∈ U, spinorPart c x = bifundamentalDoubletFirstRep.positiveAction (k x) (spinorPart c' (ψ x))

theorem norm_antiSelfDualFieldStrength_eq_of_related {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {x : RealFourSpace} (hx : x ∈ U) :
    ‖antiSelfDualFieldStrength e (potentialPart c) x‖ = ‖antiSelfDualFieldStrength e' (potentialPart c') (ψ x)‖ :=
  ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition R.isTransition (contDiffOn_potentialPart R.contDiffOn) R.potentialPart_eq x hx).2.2.2.2.2.1

theorem fieldEquations_eq_of_related {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {x : RealFourSpace} (hx : x ∈ U) :
    periodicFieldEquations e c x = equationSymmetryAction (k x) (periodicFieldEquations e' c' (ψ x)) := by
  have H := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition bifundamentalDoubletFirstRep_valid R.isTransition (contDiffOn_potentialPart R.contDiffOn) (contDiffOn_matterPart R.contDiffOn) R.potentialPart_eq).1 R.spinorPart_eq x hx
  simp only [periodicFieldEquations]
  rw [H.1, H.2 firstRepCouplings]
  rfl

theorem defectDensity_eq_of_related [Fact FrameChangeActionProperties] {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {x : RealFourSpace} (hx : x ∈ U) :
    frameDefectDensity e c x = frameDefectDensity e' c' (ψ x) := by
  have hP := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint bifundamentalDoubletFirstRep_valid R.isTransition R.potentialPart_eq).1
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel R.isTransition.isLocalIsometry hP (contDiffOn_positiveSpinorConnection R.isTransition.isLocalIsometry.target_smoothOn (contDiffOn_potentialPart R.contDiffOn))
    (contDiffOn_matterPart R.contDiffOn) R.spinorPart_eq x hx).1
  obtain ⟨-, -, -, hk⟩ := norm_transition_components_eq_one R.isTransition hx
  have hten := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (R.isTransition.isLocalIsometry.norm_frameChange_apply x hx) hk).1
  have hΦ : (c x).snd = bifundamentalDoubletFirstRep.positiveAction (k x) ((c' (ψ x)).snd) := R.spinorPart_eq x hx
  simp only [frameDefectDensity]
  rw [hcov, hten, norm_antiSelfDualFieldStrength_eq_of_related R hx, hΦ, hk, doubletFirstDefect_positiveAction (R.isTransition.mem_unitary x hx)]

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (w : FieldSpace) :
    (fieldSymmetryAction k w).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) w.fst := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (w : FieldSpace) : (fieldSymmetryAction k w).snd = bifundamentalDoubletFirstRep.positiveAction k w.snd := rfl
theorem equationSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (w : EquationSpace) : (equationSymmetryAction k w).fst = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) w.fst := rfl
theorem equationSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (w : EquationSpace) : (equationSymmetryAction k w).snd = bifundamentalDoubletFirstRep.negativeAction k w.snd := rfl
theorem equationSymmetryAction_toLp (k : SpinGaugeMonoid 2 2) (a : SelfDualTensor GaugeAlgebra) (b : MatterSpace) :
    equationSymmetryAction k (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a, bifundamentalDoubletFirstRep.negativeAction k b) := rfl

theorem firstOrderOperator_eq_principalSymbol_covariantDeriv {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ u x = principalSymbol γ (covariantDeriv e Γ u x) := by
  simp [covariantFirstOrderOperator, principalSymbol, covariantDeriv]

theorem codiffSelfDualOperator_eq_of_related {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {a a' : RealFourSpace → CotangentTensor GaugeAlgebra}
    (ha' : ContDiffOn ℝ ∞ a' U') (ha : ∀ x ∈ U, a x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (a' (ψ x)))
    {x : RealFourSpace} (hx : x ∈ U) : codiffSelfDualOperator e (adjointConnection (potentialPart c)) a x =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (k x).2.2) ∘L orthogonalSumSnd _ _)
        (codiffSelfDualOperator e' (adjointConnection (potentialPart c')) a' (ψ x)) := by
  have hPar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint bifundamentalDoubletFirstRep_valid R.isTransition R.potentialPart_eq).2.2
  have hT := ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap R.isTransition.isLocalIsometry hPar).1
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel R.isTransition.isLocalIsometry hT
    (contDiffOn_cotangentTensor R.isTransition.isLocalIsometry.target_smoothOn (contDiffOn_adjointConnection (contDiffOn_potentialPart R.contDiffOn))) ha' ha x hx).1
  obtain ⟨hp, hq, -, -⟩ := norm_transition_components_eq_one R.isTransition hx
  have hd := congrArg (fun L => L (covariantDeriv e' ((adjointConnection (potentialPart c')).cotangentTensor e') a' (ψ x)))
    ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (W := GaugeAlgebra) (W' := GaugeAlgebra) (InfinitesimalGaugeAlgebra.adjointAction (k x).2.2) hp hq).1
  simp only [ContinuousLinearMap.comp_apply] at hd
  simp only [codiffSelfDualOperator, firstOrderOperator_eq_principalSymbol_covariantDeriv, hcov]
  exact hd

theorem infinitesimalActionDual_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Φ φ : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.positiveAction k Φ) (bifundamentalDoubletFirstRep.positiveAction k φ) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ) := by
  have h := congrArg (fun w => w.fst.fst) ((Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant firstRepCouplings Φ 0 φ bifundamentalDoubletFirstRep_valid hk)
  simp only [map_zero, QuaternionicRepresentation.zerothOrderDeformation] at h
  have := neg_inj.1 (h.trans (map_neg _ _))
  exact this

theorem infinitesimalAction_adjointAction_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (ξ : GaugeAlgebra) (Φ : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) (bifundamentalDoubletFirstRep.positiveAction k Φ) = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.infinitesimalAction ξ Φ) := by
  obtain ⟨-, -, h3, -⟩ := (show ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ True from
    have h := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid hk
    ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, trivial⟩)
  have e1 := congrArg (fun L => L Φ) (bifundamentalDoubletFirstRep_valid.groupAction_mul_infinitesimalAction h3 ξ)
  simp only [ContinuousLinearMap.mul_apply] at e1
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, MonopoleEquations.QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_valid, e1]

theorem infinitesimalGaugeAction_eq_of_related {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {ξ ξ' : RealFourSpace → GaugeAlgebra}
    (hξ' : ContDiffOn ℝ ∞ ξ' U') (hξ : ∀ x ∈ U, ξ x = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) (ξ' (ψ x))) {x : RealFourSpace} (hx : x ∈ U) :
    infinitesimalGaugeAction e c ξ x = fieldSymmetryAction (k x) (infinitesimalGaugeAction e' c' ξ' (ψ x)) := by
  have hPar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint bifundamentalDoubletFirstRep_valid R.isTransition R.potentialPart_eq).2.2
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel R.isTransition.isLocalIsometry hPar (contDiffOn_adjointConnection (contDiffOn_potentialPart R.contDiffOn)) hξ' hξ x hx).1
  simp only [infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, fieldSymmetryAction_toLp, hcov, map_neg]
  rw [hξ x hx, R.spinorPart_eq x hx]
  simp only [SpinGaugeMonoid.gaugePart, SpinGaugeMonoid.frameChange, infinitesimalAction_adjointAction_positiveAction (R.isTransition.mem_unitary x hx)]

theorem gaugeFixing_eq_of_related {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {v v' : RealFourSpace → FieldSpace}
    (hv' : ContDiffOn ℝ ∞ v' U') (hv : ∀ x ∈ U, v x = fieldSymmetryAction (k x) (v' (ψ x))) {x : RealFourSpace} (hx : x ∈ U) :
    balancedGaugeCondition e c v x = InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 (balancedGaugeCondition e' c' v' (ψ x)) := by
  have hd := codiffSelfDualOperator_eq_of_related R (contDiffOn_potentialPart hv') (a := potentialPart v) (fun y hy => by
    simp only [potentialPart]; rw [hv y hy, fieldSymmetryAction_fst]; rfl) hx
  have hΦ : (c x).snd = bifundamentalDoubletFirstRep.positiveAction (k x) ((c' (ψ x)).snd) := R.spinorPart_eq x hx
  have hv2 : (v x).snd = bifundamentalDoubletFirstRep.positiveAction (k x) ((v' (ψ x)).snd) := by rw [hv x hx, fieldSymmetryAction_snd]
  simp only [balancedGaugeCondition]
  rw [hd, hΦ, hv2, infinitesimalActionDual_positiveAction (R.isTransition.mem_unitary x hx), InfinitesimalGaugeAlgebra.couplingScale_adjointAction, map_sub, map_smul]
  rfl

theorem positiveAction_positiveAction_star {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (w : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction (star k) w) = w := by
  rw [← ContinuousLinearMap.mul_apply, ← positiveAction_mul, Unitary.mul_star_self_of_mem hk,
    ((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_valid).1]
  rfl

theorem positiveAction_star_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (w : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (star k) (bifundamentalDoubletFirstRep.positiveAction k w) = w := by
  rw [← ContinuousLinearMap.mul_apply, ← positiveAction_mul, Unitary.star_mul_self_of_mem hk,
    ((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_valid).1]
  rfl

theorem fderiv_apply_of_intertwine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (P P' : E →L[ℝ] E) (C : F →L[ℝ] F) (h1 : ∀ w, P (P' w) = w) (h2 : ∀ w, P' (P w) = w)
    {N N' : E → F} (hN : ∀ w, N (P w) = C (N' w)) {p : E} (hd : DifferentiableAt ℝ N' p) (φ : E) :
    fderiv ℝ N (P p) (P φ) = C (fderiv ℝ N' p φ) := by
  have hfun : N = ⇑C ∘ N' ∘ ⇑P' := by funext w; simp only [Function.comp_apply]; rw [← hN, h1]
  have hd' : DifferentiableAt ℝ N' (P' (P p)) := by rw [h2]; exact hd
  have H := C.hasFDerivAt.comp (P p) (hd'.hasFDerivAt.comp (P p) P'.hasFDerivAt)
  rw [hfun, H.fderiv]
  simp only [ContinuousLinearMap.comp_apply, h2]

theorem fderiv_positiveAction_of_intertwine {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {N : MatterSpace → EquationSpace} {N' : MatterSpace → EquationSpace}
    (hN : ∀ w, N (bifundamentalDoubletFirstRep.positiveAction k w) = equationSymmetryAction k (N' w)) {Φ' : MatterSpace} (hd : DifferentiableAt ℝ N' Φ') (φ' : MatterSpace) :
    fderiv ℝ N (bifundamentalDoubletFirstRep.positiveAction k Φ') (bifundamentalDoubletFirstRep.positiveAction k φ') = equationSymmetryAction k (fderiv ℝ N' Φ' φ') :=
  fderiv_apply_of_intertwine (bifundamentalDoubletFirstRep.positiveAction k) (bifundamentalDoubletFirstRep.positiveAction (star k)) (equationSymmetryAction k) (positiveAction_positiveAction_star hk)
    (positiveAction_star_positiveAction hk) hN hd φ'

theorem linearizedEquations_eq_of_related {c c' : RealFourSpace → FieldSpace} (R : FieldsRelatedByTransition e U e' U' ψ k c c') {v v' : RealFourSpace → FieldSpace}
    (hv' : ContDiffOn ℝ ∞ v' U') (hv : ∀ x ∈ U, v x = fieldSymmetryAction (k x) (v' (ψ x)))
    {N N' : RealFourSpace → MatterSpace → EquationSpace} {x : RealFourSpace} (hx : x ∈ U)
    (hN : ∀ w, N x (bifundamentalDoubletFirstRep.positiveAction (k x) w) = equationSymmetryAction (k x) (N' (ψ x) w))
    (hNd : DifferentiableAt ℝ (N' (ψ x)) (c' (ψ x)).snd) :
    periodicLinearizedEquations e N c v x = equationSymmetryAction (k x) (periodicLinearizedEquations e' N' c' v' (ψ x)) := by
  have hd := codiffSelfDualOperator_eq_of_related R (contDiffOn_potentialPart hv') (a := fun y => (v y).fst) (fun y hy => by
    rw [hv y hy, fieldSymmetryAction_fst]; rfl) hx
  have hD := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (Φ := fun y => (v y).snd) bifundamentalDoubletFirstRep_valid R.isTransition (contDiffOn_potentialPart R.contDiffOn)
    (contDiffOn_matterPart hv') R.potentialPart_eq).1 (fun y hy => by simp only [spinorPart]; rw [hv y hy, fieldSymmetryAction_snd]) x hx
  have hΦ : spinorPart c x = bifundamentalDoubletFirstRep.positiveAction (k x) ((c' (ψ x)).snd) := R.spinorPart_eq x hx
  have hvx : v x = WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star (k x).1) (star (k x).2.1)) (InfinitesimalGaugeAlgebra.adjointAction (k x).2.2)
      (v' (ψ x)).fst, bifundamentalDoubletFirstRep.positiveAction (k x) (v' (ψ x)).snd) := hv x hx
  have hZ := (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant firstRepCouplings (c' (ψ x)).snd (v' (ψ x)).fst (v' (ψ x)).snd bifundamentalDoubletFirstRep_valid
    (R.isTransition.mem_unitary x hx)
  have hF := fderiv_positiveAction_of_intertwine (R.isTransition.mem_unitary x hx) hN hNd (v' (ψ x)).snd
  simp only [periodicLinearizedEquations, QuaternionicRepresentation.deformationOperator]
  have hΦ2 : (c x).snd = bifundamentalDoubletFirstRep.positiveAction (k x) ((c' (ψ x)).snd) := R.spinorPart_eq x hx
  have hv2 : (v x).snd = bifundamentalDoubletFirstRep.positiveAction (k x) ((v' (ψ x)).snd) := by rw [hv x hx, fieldSymmetryAction_snd]
  rw [hd, hD.1, hΦ2, hv2, hF, hvx, hΦ, hZ, map_sub]
  congr 1
  rw [equationSymmetryAction_toLp]
  simp only [WithLp.add_fst, WithLp.add_snd, map_add]
  rfl

end MonopoleEquations.TransitionSymmetryActions
