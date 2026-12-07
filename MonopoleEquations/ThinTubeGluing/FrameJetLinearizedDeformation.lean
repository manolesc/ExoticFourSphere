import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped ContDiff Topology Quaternion
noncomputable section
namespace MonopoleEquations
namespace FrameJetLinearization
open PlanarFieldEquations DeckPeriodicTubeSolutions
abbrev ConnectionCoeffArray : Type := Fin 4 → Fin 4 → Fin 4 → ℝ
def covariantTensorTerm (L : ConnectionCoeffArray) (r : FieldSpace) (i : Fin 4) (a : CotangentTensor GaugeAlgebra) : CotangentTensor GaugeAlgebra :=
  WithLp.toLp 2 (fun j => InfinitesimalGaugeAlgebra.bracket (r.fst i) (a j) - ∑ k, L i j k • a k)
def spinConnectionCoeff (L : ConnectionCoeffArray) (i : Fin 4) : ℍ := ∑ j, ∑ k, (L i j k / 4) • (quaternionBasis k * star (quaternionBasis j))
def deformationConnectionPart (L : ConnectionCoeffArray) (r w : FieldSpace) : OrthogonalSum GaugeAlgebra (SelfDualTensor GaugeAlgebra) := ∑ i, codiffSelfDualSymbol GaugeAlgebra i (covariantTensorTerm L r i w.fst)
def deformationSpinorPart (L : ConnectionCoeffArray) (r w : FieldSpace) : MatterSpace := ∑ i, bifundamentalDoubletFirstRep.symbol i ((bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeff L i) + bifundamentalDoubletFirstRep.infinitesimalAction (r.fst i)) w.snd)
def linearizedDeformation (L : ConnectionCoeffArray) (r w : FieldSpace) : DeformationTarget :=
  WithLp.toLp 2 (WithLp.toLp 2 ((deformationConnectionPart L r w).fst - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual r.snd w.snd),
    (deformationConnectionPart L r w).snd + (bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings r.snd w).fst.snd), deformationSpinorPart L r w + (bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings r.snd w).snd)
def frameConnectionCoeffAt (e : Frame) (x : RealFourSpace) : ConnectionCoeffArray := fun i j k => e.connectionCoeff i j k x

theorem deformationOperator_const (e : Frame) (c : RealFourSpace → FieldSpace) (w : FieldSpace) (x : RealFourSpace) :
    deformationOperator e 0 c (fun _ => w) x = linearizedDeformation (frameConnectionCoeffAt e x) (c x) w := by
  have hT : ∀ i a, (adjointConnection (potentialPart c)).cotangentTensor e x i a = covariantTensorTerm (frameConnectionCoeffAt e x) (c x) i a := by
    intro i a; ext j; simp [Connection.cotangentTensor, covariantTensorTerm, adjointConnection, potentialPart, frameConnectionCoeffAt, piLpCLM_apply]
  have hP : ∀ i, bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c) x i = bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeff (frameConnectionCoeffAt e x) i) + bifundamentalDoubletFirstRep.infinitesimalAction ((c x).fst i) :=
    fun i => rfl
  have hA : potentialPart (fun _ : RealFourSpace => w) = fun _ => w.fst := rfl
  have hΦ : spinorPart c x = (c x).snd := rfl
  have hN : (0 : RealFourSpace → MatterSpace → EquationSpace) x = fun _ => 0 := rfl
  simp only [deformationOperator, balancedGaugeCondition, periodicLinearizedEquations, QuaternionicRepresentation.deformationOperator, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, QuaternionicRepresentation.chiralOperator, hA, hΦ, hN,
    fderiv_const_apply, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_add, hT, hP, sub_zero]
  rfl

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
@[fun_prop] theorem contDiff_withLp_fst {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : WithLp 2 (A × B) => x.fst) :=
  (WithLp.fstL 2 ℝ A B).contDiff
@[fun_prop] theorem contDiff_withLp_snd {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : WithLp 2 (A × B) => x.snd) :=
  (WithLp.sndL 2 ℝ A B).contDiff
end
@[fun_prop] theorem contDiff_couplingScale {n : WithTop ℕ∞} (t : GaugeFactor 2 2 → ℝ) : ContDiff ℝ n (fun x : GaugeAlgebra => InfinitesimalGaugeAlgebra.couplingScale t x) :=
  (InfinitesimalGaugeAlgebra.couplingScale t).contDiff
@[fun_prop] theorem contDiff_bracket {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : GaugeAlgebra => InfinitesimalGaugeAlgebra.bracket x) := InfinitesimalGaugeAlgebra.bracket.contDiff
@[fun_prop] theorem contDiff_codiffSelfDualSymbol {n : WithTop ℕ∞} (i : Fin 4) : ContDiff ℝ n (fun x => codiffSelfDualSymbol GaugeAlgebra i x) := (codiffSelfDualSymbol GaugeAlgebra i).contDiff
attribute [local fun_prop] PiLp.contDiff_ofLp PiLp.contDiff_toLp WithLp.contDiff_ofLp WithLp.contDiff_toLp

theorem contDiff_infinitesimalActionDual_left {n : WithTop ℕ∞} (w : MatterSpace) : ContDiff ℝ n (fun v => bifundamentalDoubletFirstRep.infinitesimalActionDual v w) := by
  unfold QuaternionicRepresentation.infinitesimalActionDual
  exact PiLp.contDiff_toLp.comp (contDiff_pi.2 fun α => ((bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)).contDiff).inner ℝ contDiff_const)
attribute [local fun_prop] contDiff_infinitesimalActionDual_left
theorem contDiff_zerothOrderDeformation {n : WithTop ℕ∞} (w : FieldSpace) : ContDiff ℝ n (fun v => bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings v w) := by
  unfold QuaternionicRepresentation.zerothOrderDeformation QuaternionicRepresentation.scaledMomentMap; fun_prop
attribute [local fun_prop] contDiff_zerothOrderDeformation

theorem contDiff_linearizedDeformation (w : FieldSpace) : ContDiff ℝ ∞ (fun p : ConnectionCoeffArray × FieldSpace => linearizedDeformation p.1 p.2 w) := by
  unfold linearizedDeformation deformationConnectionPart deformationSpinorPart covariantTensorTerm spinConnectionCoeff
  fun_prop

def stdBasisVector (i : Fin 4) : RealFourSpace := EuclideanSpace.single i 1
def frameBracketCoeff (P : RealFourSpace →L[ℝ] RealFourSpace) (Q : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) (i j k : Fin 4) : ℝ :=
  P.inverse (Q (P (stdBasisVector i)) (stdBasisVector j) - Q (P (stdBasisVector j)) (stdBasisVector i)) k
def connectionCoeffOfJet (P : RealFourSpace →L[ℝ] RealFourSpace) (Q : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) : ConnectionCoeffArray := fun i j k =>
  (frameBracketCoeff P Q i j k - frameBracketCoeff P Q i k j - frameBracketCoeff P Q j k i) / 2

theorem fderiv_frame_apply {e : Frame} {x : RealFourSpace} (hd : DifferentiableAt ℝ e x) (v h : RealFourSpace) :
    fderiv ℝ (fun y => e y v) x h = fderiv ℝ e x h v := by
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem frameConnectionCoeffAt_eq_connectionCoeffOfJet {e : Frame} {x : RealFourSpace} (hd : DifferentiableAt ℝ e x) : frameConnectionCoeffAt e x = connectionCoeffOfJet (e x) (fderiv ℝ e x) := by
  have hc : ∀ i j k, e.structureCoeff i j k x = frameBracketCoeff (e x) (fderiv ℝ e x) i j k := by
    intro i j k
    have hv : ∀ (j : Fin 4) (h : RealFourSpace), fderiv ℝ (e.basisVector j) x h = fderiv ℝ e x h (EuclideanSpace.single j 1) :=
      fun j h => fderiv_frame_apply hd _ h
    simp only [Frame.structureCoeff, frameBracketCoeff, Frame.coframe, Frame.basisVector, VectorField.lieBracket, hv, stdBasisVector]
  funext i j k
  simp only [frameConnectionCoeffAt, Frame.connectionCoeff, connectionCoeffOfJet, hc]

def invertibleFrameJetSet : Set ((RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace) := {p | p.1.IsInvertible}

theorem isOpen_invertibleFrameJetSet : IsOpen invertibleFrameJetSet := by
  have : invertibleFrameJetSet = Prod.fst ⁻¹' (Set.range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) := by
    ext p; simp only [invertibleFrameJetSet, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_range]; rfl
  rw [this]
  exact ContinuousLinearEquiv.isOpen.preimage continuous_fst

theorem contDiffOn_connectionCoeffOfJet : ContDiffOn ℝ ∞ (fun p : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace => connectionCoeffOfJet p.1 p.2.1) invertibleFrameJetSet := by
  intro p hp
  obtain ⟨M, hM⟩ := hp
  have hinv : ContDiffAt ℝ ∞ (fun q : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace => q.1.inverse) p := by
    have := contDiffAt_map_inverse (n := ∞) M
    rw [hM] at this
    exact this.comp p contDiffAt_fst
  apply ContDiffAt.contDiffWithinAt
  unfold connectionCoeffOfJet frameBracketCoeff
  fun_prop

instance instContinuousSMulRealFieldSpace : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
def fieldSpaceBasis : Module.Basis (Fin (Module.finrank ℝ FieldSpace)) ℝ FieldSpace := Module.finBasis ℝ FieldSpace
def fieldSpaceCoord (i : Fin (Module.finrank ℝ FieldSpace)) : FieldSpace →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (fieldSpaceBasis.coord i)
def coordSmulRight (i : Fin (Module.finrank ℝ FieldSpace)) : DeformationTarget →L[ℝ] (FieldSpace →L[ℝ] DeformationTarget) :=
  ContinuousLinearMap.smulRightL ℝ FieldSpace DeformationTarget (fieldSpaceCoord i)
theorem eq_sum_coordSmulRight_basis (T : FieldSpace →L[ℝ] DeformationTarget) : T = ∑ i, coordSmulRight i (T (fieldSpaceBasis i)) := by
  ext w
  have h1 : ∀ i, coordSmulRight i (T (fieldSpaceBasis i)) w = fieldSpaceBasis.repr w i • T (fieldSpaceBasis i) := fun i => rfl
  rw [ContinuousLinearMap.sum_apply]
  simp only [h1]
  calc T w = T (∑ i, fieldSpaceBasis.repr w i • fieldSpaceBasis i) := by rw [fieldSpaceBasis.sum_repr]
    _ = _ := by rw [map_sum]; simp only [map_smul]

def linearizedDeformationMap (p : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace) : FieldSpace →L[ℝ] DeformationTarget :=
  ∑ i, coordSmulRight i (linearizedDeformation (connectionCoeffOfJet p.1 p.2.1) p.2.2 (fieldSpaceBasis i))

theorem contDiffOn_linearizedDeformationMap : ContDiffOn ℝ ∞ linearizedDeformationMap invertibleFrameJetSet := by
  have h1 : ContDiffOn ℝ ∞ (fun p : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace => (connectionCoeffOfJet p.1 p.2.1, p.2.2))
      invertibleFrameJetSet := contDiffOn_connectionCoeffOfJet.prodMk contDiffOn_snd.snd
  have h2 : ∀ i, ContDiffOn ℝ ∞ (fun p : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace =>
      coordSmulRight i (linearizedDeformation (connectionCoeffOfJet p.1 p.2.1) p.2.2 (fieldSpaceBasis i))) invertibleFrameJetSet := fun i => by
    have h4 := (contDiff_linearizedDeformation (fieldSpaceBasis i)).comp_contDiffOn h1
    exact (coordSmulRight i).contDiff.comp_contDiffOn h4
  have h3 := ContDiffOn.sum (s := Finset.univ) (fun i _ => h2 i)
  have e : linearizedDeformationMap = fun p => ∑ i ∈ Finset.univ, coordSmulRight i (linearizedDeformation (connectionCoeffOfJet p.1 p.2.1) p.2.2 (fieldSpaceBasis i)) := rfl
  rw [e]
  exact h3

theorem coeff_eq_linearizedDeformationMap {e : Frame} {c : RealFourSpace → FieldSpace} {b : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget} {y : RealFourSpace} (hd : DifferentiableAt ℝ e y)
    (hb : ∀ v : RealFourSpace → FieldSpace, DifferentiableAt ℝ v y → deformationOperator e 0 c v y = symbolFrameOperator e deformationSymbol b v y) :
    b y = linearizedDeformationMap (e y, fderiv ℝ e y, c y) := by
  have hw : ∀ w, b y w = linearizedDeformation (connectionCoeffOfJet (e y) (fderiv ℝ e y)) (c y) w := by
    intro w
    have h := hb (fun _ => w) (differentiableAt_const w)
    rw [deformationOperator_const, frameConnectionCoeffAt_eq_connectionCoeffOfJet hd] at h
    rw [h]
    simp [symbolFrameOperator, Frame.directionalDeriv]
  rw [eq_sum_coordSmulRight_basis (b y)]
  simp only [linearizedDeformationMap, hw]

def equationInclusion : EquationSpace →L[ℝ] DeformationTarget := orthogonalSumProd (orthogonalSumProd 0 (orthogonalSumFst _ _)) (orthogonalSumSnd _ _)

theorem deformationTarget_ext {a b : DeformationTarget} (h1 : a.fst.fst = b.fst.fst) (h2 : a.fst.snd = b.fst.snd) (h3 : a.snd = b.snd) :
    a = b :=
  WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2)) h3)

theorem deformationOperator_eq_sub_equationInclusion (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    deformationOperator e N c v x = deformationOperator e 0 c v x - equationInclusion (fderiv ℝ (N x) (c x).snd (v x).snd) := by
  have h0 : fderiv ℝ ((0 : RealFourSpace → MatterSpace → EquationSpace) x) (c x).snd = 0 := by
    show fderiv ℝ (fun _ : MatterSpace => (0 : EquationSpace)) (c x).snd = 0
    exact fderiv_const_apply 0
  simp only [deformationOperator, periodicLinearizedEquations, h0, ContinuousLinearMap.zero_apply, sub_zero]
  apply deformationTarget_ext <;> simp [equationInclusion, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]

end FrameJetLinearization
end MonopoleEquations
