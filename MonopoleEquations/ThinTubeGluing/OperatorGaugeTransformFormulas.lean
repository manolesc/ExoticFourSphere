import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
import MonopoleEquations.ThinTubeGluing.DeformationSymbolAnticommutation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquationGaugeEquivariance
open DeformationOperatorStructure

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem directionalDeriv_clm_apply (e : Frame) (i : Fin 4) {κ : RealFourSpace → W →L[ℝ] W'} {u : RealFourSpace → W} {x : RealFourSpace}
    (hκ : DifferentiableAt ℝ κ x) (hu : DifferentiableAt ℝ u x) :
    e.directionalDeriv i (fun y => κ y (u y)) x = e.directionalDeriv i κ x (u x) + κ x (e.directionalDeriv i u x) := by
  simp only [Frame.directionalDeriv]
  rw [fderiv_clm_apply hκ hu]
  simp [add_comm]

theorem covariantDerivAlong_apply_of_isParallel {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → W →L[ℝ] W'}
    (hU : IsOpen U) (hp : IsParallel e U Γ Γ' κ) {u : RealFourSpace → W} {x : RealFourSpace} (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (i : Fin 4) :
    covariantDerivAlong e Γ' i (fun y => κ y (u y)) x = κ x (covariantDerivAlong e Γ i u x) := by
  have hκ : DifferentiableAt ℝ κ x :=
    ((hp.contDiffOn.differentiableOn (by simp)) x hx).differentiableAt (hU.mem_nhds hx)
  have h := congrArg (fun L : W →L[ℝ] W' => L (u x)) (hp.frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at h
  simp only [covariantDerivAlong, directionalDeriv_clm_apply e i hκ hu, map_add]
  rw [← h]; abel
end

theorem one_one_mem_unitary_spinGaugeMonoid {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    (((1 : ℍ), (1 : ℍ), g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩ <;> ext <;> simp [hg.1, hg.2]

variable {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2}

theorem isTransition_and_transitionPotential_eq_gaugeTransform [Fact ConnectionTransitionCovariance] (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) :
    IsTransition e U e U id (fun x => ((1 : ℍ), (1 : ℍ), g x)) ∧
      ∀ A : GaugePotential 2 2, transitionPotential e id (fun x => ((1 : ℍ), (1 : ℍ), g x)) A = gaugeTransform e g A :=
  (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary

theorem isParallel_adjointConnection_gaugeTransform [Fact ConnectionTransitionCovariance] (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (A : GaugePotential 2 2) :
    IsParallel e U (adjointConnection A) (adjointConnection (gaugeTransform e g A)) (fun x => InfinitesimalGaugeAlgebra.adjointAction (g x)) := by
  obtain ⟨hT, hA⟩ := isTransition_and_transitionPotential_eq_gaugeTransform he hg
  have h := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint (P := bifundamentalDoubletFirstRep) (A := gaugeTransform e g A) (A' := A) bifundamentalDoubletFirstRep_isQuaternionicUnitary hT
    (fun x _ => by rw [hA])).2.2
  rw [pullback_frameChange_one_one] at h
  exact h

theorem covariantDerivAlong_cotangentTensorMap_adjointAction [Fact ConnectionTransitionCovariance] (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (A : GaugePotential 2 2) {a : RealFourSpace → CotangentTensor GaugeAlgebra}
    {x : RealFourSpace} (hx : x ∈ U) (ha : DifferentiableAt ℝ a x)
    (ha' : DifferentiableAt ℝ (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (a y)) x) (i : Fin 4) :
    covariantDerivAlong e ((adjointConnection (gaugeTransform e g A)).cotangentTensor e) i (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (a y)) x =
      pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) (covariantDerivAlong e ((adjointConnection A).cotangentTensor e) i a x) := by
  ext j
  rw [covariantDerivAlong_cotangentTensor_apply ha', cotangentTensorMap_one_apply, covariantDerivAlong_cotangentTensor_apply ha]
  simp only [cotangentTensorMap_one_apply]
  have hj : DifferentiableAt ℝ (fun y => a y j) x := (piLpProj GaugeAlgebra j).differentiableAt.comp x ha
  rw [covariantDerivAlong_apply_of_isParallel he.isOpen (isParallel_adjointConnection_gaugeTransform he hg A) hx hj i, map_sub, map_sum]
  simp only [map_smul]

theorem codiffSelfDualOperator_adjointAction [Fact ConnectionTransitionCovariance] [Fact PrincipalSymbolEquivariance] (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (A : GaugePotential 2 2)
    {a : RealFourSpace → CotangentTensor GaugeAlgebra} {x : RealFourSpace} (hx : x ∈ U) (ha : DifferentiableAt ℝ a x)
    (ha' : DifferentiableAt ℝ (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (a y)) x) :
    codiffSelfDualOperator e (adjointConnection (gaugeTransform e g A)) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (a y)) x =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction (g x) ∘L orthogonalSumFst _ _) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) ∘L orthogonalSumSnd _ _) (codiffSelfDualOperator e (adjointConnection A) a x) := by
  have hc : covariantDeriv e ((adjointConnection (gaugeTransform e g A)).cotangentTensor e) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (a y)) x =
      pullbackTensorMap 1 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x))) (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x) := by
    ext i : 1
    rw [covariantDeriv_apply, cotangentTensorMap_one_apply, covariantDeriv_apply, covariantDerivAlong_cotangentTensorMap_adjointAction he hg A hx ha ha' i]
  have hd := ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (p := 1) (q := 1) (InfinitesimalGaugeAlgebra.adjointAction (g x)) norm_one norm_one).1
  simp only [star_one, DeformationOperatorStructure.leftRightMulCLM_one_one] at hd
  simp only [codiffSelfDualOperator, firstOrderOperator_eq_principalSymbol]
  rw [hc]
  exact congrArg (fun L : _ →L[ℝ] _ => L (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x)) hd

theorem chiralOperator_and_curvatureResidual_gaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) {A : GaugePotential 2 2}
    (hA : ContDiffOn ℝ ∞ A U) {Φ : RealFourSpace → MatterSpace} (hΦ : ContDiffOn ℝ ∞ Φ U) {x : RealFourSpace} (hx : x ∈ U) :
    bifundamentalDoubletFirstRep.chiralOperator e (gaugeTransform e g A) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (Φ y)) x = bifundamentalDoubletFirstRep.groupAction (g x) (bifundamentalDoubletFirstRep.chiralOperator e A Φ x) ∧
    bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (gaugeTransform e g A) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (Φ y)) x =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e A Φ x) := by
  obtain ⟨hT, hA'⟩ := isTransition_and_transitionPotential_eq_gaugeTransform he hg
  have h := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (P := bifundamentalDoubletFirstRep) (A := gaugeTransform e g A) (A' := A)
    (Φ := fun y => bifundamentalDoubletFirstRep.groupAction (g y) (Φ y)) (Φ' := Φ) bifundamentalDoubletFirstRep_isQuaternionicUnitary hT hA hΦ (fun y _ => by rw [hA'])).1
    (fun y _ => by rw [DeformationOperatorStructure.positiveAction_one_one]; rfl) x hx
  refine ⟨?_, h.2 firstRepCouplings⟩
  rw [h.1, DeformationOperatorStructure.negativeAction_one_one]; rfl

theorem infinitesimalActionDual_groupAction [Fact PrincipalSymbolEquivariance] {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v w : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.groupAction g v) (bifundamentalDoubletFirstRep.groupAction g w) = InfinitesimalGaugeAlgebra.adjointAction g (bifundamentalDoubletFirstRep.infinitesimalActionDual v w) := by
  have h := congrArg (fun z => z.fst.fst)
    ((Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant (P := bifundamentalDoubletFirstRep) (k := ((1 : ℍ), (1 : ℍ), g)) firstRepCouplings v 0 w bifundamentalDoubletFirstRep_isQuaternionicUnitary (one_one_mem_unitary_spinGaugeMonoid hg))
  simpa [QuaternionicRepresentation.zerothOrderDeformation, DeformationOperatorStructure.positiveAction_one_one] using h

end EquationGaugeEquivariance
end MonopoleEquations
