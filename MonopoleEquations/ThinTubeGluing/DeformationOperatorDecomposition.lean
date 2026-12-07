import MonopoleEquations.ThinTubeGluing.DeformationSymbolAnticommutation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorStructure
open PlanarFieldEquations DeckPeriodicTubeSolutions

def gaugeInclusion : GaugeAlgebra →L[ℝ] DeformationTarget := orthogonalSumProd (orthogonalSumProd (ContinuousLinearMap.id ℝ GaugeAlgebra) 0) 0
def selfDualInclusion : SelfDualTensor GaugeAlgebra →L[ℝ] DeformationTarget := orthogonalSumProd (orthogonalSumProd 0 (ContinuousLinearMap.id ℝ (SelfDualTensor GaugeAlgebra))) 0
def matterInclusion : MatterSpace →L[ℝ] DeformationTarget := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ MatterSpace)
def equationInclusion : EquationSpace →L[ℝ] DeformationTarget := selfDualInclusion ∘L orthogonalSumFst _ _ + matterInclusion ∘L orthogonalSumSnd _ _

theorem deformationTarget_ext {a b : DeformationTarget} (h1 : a.fst.fst = b.fst.fst) (h2 : a.fst.snd = b.fst.snd) (h3 : a.snd = b.snd) :
    a = b :=
  WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2)) h3)

@[simp] theorem gaugeInclusion_fst_fst (ξ : GaugeAlgebra) : (gaugeInclusion ξ).fst.fst = ξ := rfl
@[simp] theorem gaugeInclusion_fst_snd (ξ : GaugeAlgebra) : (gaugeInclusion ξ).fst.snd = 0 := rfl
@[simp] theorem gaugeInclusion_snd (ξ : GaugeAlgebra) : (gaugeInclusion ξ).snd = 0 := rfl
@[simp] theorem selfDualInclusion_fst_fst (ξ : SelfDualTensor GaugeAlgebra) : (selfDualInclusion ξ).fst.fst = 0 := rfl
@[simp] theorem selfDualInclusion_fst_snd (ξ : SelfDualTensor GaugeAlgebra) : (selfDualInclusion ξ).fst.snd = ξ := rfl
@[simp] theorem selfDualInclusion_snd (ξ : SelfDualTensor GaugeAlgebra) : (selfDualInclusion ξ).snd = 0 := rfl
@[simp] theorem matterInclusion_fst_fst (ξ : MatterSpace) : (matterInclusion ξ).fst.fst = 0 := rfl
@[simp] theorem matterInclusion_fst_snd (ξ : MatterSpace) : (matterInclusion ξ).fst.snd = 0 := rfl
@[simp] theorem matterInclusion_snd (ξ : MatterSpace) : (matterInclusion ξ).snd = ξ := rfl
@[simp] theorem equationInclusion_fst_fst (y : EquationSpace) : (equationInclusion y).fst.fst = 0 := by simp [equationInclusion]
@[simp] theorem equationInclusion_fst_snd (y : EquationSpace) : (equationInclusion y).fst.snd = y.fst := by simp [equationInclusion]
@[simp] theorem equationInclusion_snd (y : EquationSpace) : (equationInclusion y).snd = y.snd := by simp [equationInclusion]

variable {e : Frame} {U : Set RealFourSpace} {N : RealFourSpace → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace}

theorem deformationOperator_eq_repDeformationOperator_add_sub (v : RealFourSpace → FieldSpace) (x : RealFourSpace) : deformationOperator e N c v x = bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x +
    gaugeInclusion (bifundamentalDoubletFirstRep.infinitesimalActionDual (spinorPart c x) (v x).snd - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (spinorPart c x) (v x).snd)) -
    equationInclusion (fderiv ℝ (N x) (spinorPart c x) (v x).snd) := by
  apply deformationTarget_ext
  · simp [deformationOperator, balancedGaugeCondition, QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, spinorPart]
    rw [show (fun y => WithLp.fst (v y)) = potentialPart v from rfl]; abel
  · simp [deformationOperator, periodicLinearizedEquations, QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, spinorPart]
  · simp [deformationOperator, periodicLinearizedEquations, QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, spinorPart]

theorem exists_continuousBilinear_zerothOrderCoefficients : ∃ (β0 : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra) (βt : MatterSpace →L[ℝ] MatterSpace →L[ℝ] SelfDualTensor GaugeAlgebra)
    (β3 : CotangentTensor GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace), (∀ v w, β0 v w = bifundamentalDoubletFirstRep.infinitesimalActionDual v w) ∧
    (∀ v w, βt v w = bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w) ∧ (∀ a v, β3 a v = ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)) := by
  obtain ⟨-, -, ht, ⟨β0, h0, -⟩, -, ⟨β3, h3, -⟩⟩ :=
    (Fact.out : GaugeConnectionIdentities).isParallelBilinear_maps (P := bifundamentalDoubletFirstRep) Frame.flat Set.univ (0 : GaugePotential 2 2) bifundamentalDoubletFirstRep_isQuaternionicUnitary
  obtain ⟨βt, hbt, -⟩ := ht firstRepCouplings
  exact ⟨β0, βt, β3, h0, hbt, h3⟩

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem hasFDerivAt_right_of_contDiffOn_uncurry {S : Set X} (hS : IsOpen S) {F : X → Y → Z}
    (hF : ContDiffOn ℝ ∞ (fun p : X × Y => F p.1 p.2) (S ×ˢ Set.univ)) {x : X} (hx : x ∈ S) (v : Y) :
    HasFDerivAt (F x) (fderiv ℝ (fun p : X × Y => F p.1 p.2) (x, v) ∘L ContinuousLinearMap.inr ℝ X Y) v := by
  have hS' : IsOpen (S ×ˢ (Set.univ : Set Y)) := hS.prod isOpen_univ
  have hm : (x, v) ∈ S ×ˢ (Set.univ : Set Y) := ⟨hx, trivial⟩
  have hd : DifferentiableAt ℝ (fun p : X × Y => F p.1 p.2) (x, v) :=
    ((hF.differentiableOn (by simp)) _ hm).differentiableAt (hS'.mem_nhds hm)
  exact hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)

theorem contDiffOn_fderiv_right_comp_of_contDiffOn_uncurry {S : Set X} (hS : IsOpen S) {F : X → Y → Z}
    (hF : ContDiffOn ℝ ∞ (fun p : X × Y => F p.1 p.2) (S ×ˢ Set.univ)) {Φ : X → Y}
    (hΦ : ContDiffOn ℝ ∞ Φ S) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (F x) (Φ x)) S := by
  have hS' : IsOpen (S ×ˢ (Set.univ : Set Y)) := hS.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : X × Y => F p.1 p.2)) (S ×ˢ Set.univ) :=
    hF.fderiv_of_isOpen hS' FrameVectorFieldBracket.infty_add_one_le
  have hm : Set.MapsTo (fun x => (x, Φ x)) S (S ×ˢ (Set.univ : Set Y)) := fun x hx => ⟨hx, trivial⟩
  have h2 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun p : X × Y => F p.1 p.2) (x, Φ x)) S :=
    h1.comp (contDiffOn_id.prodMk hΦ) hm
  have h3 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun p : X × Y => F p.1 p.2) (x, Φ x) ∘L
      ContinuousLinearMap.inr ℝ X Y) S := h2.clm_comp contDiffOn_const
  exact h3.congr fun x hx => (hasFDerivAt_right_of_contDiffOn_uncurry hS hF hx (Φ x)).fderiv
end

theorem contDiffOn_fderiv_equationPerturbation (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ Set.univ))
    {Φ : RealFourSpace → MatterSpace} (hΦ : ContDiffOn ℝ ∞ Φ U) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (N x) (Φ x)) U :=
  contDiffOn_fderiv_right_comp_of_contDiffOn_uncurry hU hN hΦ

theorem contDiffOn_potentialPart (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialPart c) U := contDiffOn_withLp_fst hc
theorem contDiffOn_spinorPart (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorPart c) U := contDiffOn_withLp_snd hc

def deformationConnection (e : Frame) (c : RealFourSpace → FieldSpace) : Connection FieldSpace :=
  ((adjointConnection (potentialPart c)).cotangentTensor e).orthogonalSum (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c))

theorem deformationConnection_isMetricOn (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U) : (deformationConnection e c).IsMetricOn U := by
  have m1 := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he (contDiffOn_potentialPart hc)).1
  have m2 := ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn bifundamentalDoubletFirstRep_isQuaternionicUnitary he (contDiffOn_potentialPart hc)).2.1
  exact (m1.cotangentTensor he).orthogonalSum m2

def zerothOrderOperator (β0 : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra) (βt : MatterSpace →L[ℝ] MatterSpace →L[ℝ] SelfDualTensor GaugeAlgebra) (β3 : CotangentTensor GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)
    (φ : MatterSpace) (F : MatterSpace →L[ℝ] EquationSpace) : FieldSpace →L[ℝ] DeformationTarget :=
  gaugeInclusion ∘L ((-(2 : ℝ)) • (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ∘L β0 φ)) ∘L orthogonalSumSnd _ _ + selfDualInclusion ∘L ((-(2 : ℝ)) • βt φ) ∘L orthogonalSumSnd _ _ +
    matterInclusion ∘L β3.flip φ ∘L orthogonalSumFst _ _ - equationInclusion ∘L F ∘L orthogonalSumSnd _ _

theorem zerothOrderOperator_apply {β0 : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra} {βt : MatterSpace →L[ℝ] MatterSpace →L[ℝ] SelfDualTensor GaugeAlgebra} {β3 : CotangentTensor GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace}
    (h0 : ∀ v w, β0 v w = bifundamentalDoubletFirstRep.infinitesimalActionDual v w) (ht : ∀ v w, βt v w = bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w)
    (h3 : ∀ a v, β3 a v = ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)) (φ : MatterSpace) (F : MatterSpace →L[ℝ] EquationSpace) (u : FieldSpace) :
    zerothOrderOperator β0 βt β3 φ F u = bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings φ u +
      gaugeInclusion (bifundamentalDoubletFirstRep.infinitesimalActionDual φ u.snd - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual φ u.snd)) - equationInclusion (F u.snd) := by
  apply deformationTarget_ext
  · simp [zerothOrderOperator, QuaternionicRepresentation.zerothOrderDeformation, h0] <;> abel
  · simp [zerothOrderOperator, QuaternionicRepresentation.zerothOrderDeformation, ht] <;> abel
  · simp [zerothOrderOperator, QuaternionicRepresentation.zerothOrderDeformation, h3] <;> abel

theorem contDiffOn_zerothOrderOperator (β0 : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra) (βt : MatterSpace →L[ℝ] MatterSpace →L[ℝ] SelfDualTensor GaugeAlgebra) (β3 : CotangentTensor GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)
    {Φ : RealFourSpace → MatterSpace} {F : RealFourSpace → MatterSpace →L[ℝ] EquationSpace} (hΦ : ContDiffOn ℝ ∞ Φ U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun x => zerothOrderOperator β0 βt β3 (Φ x) (F x)) U := by
  have a0 : ContDiffOn ℝ ∞ (fun x => β0 (Φ x)) U := β0.contDiff.comp_contDiffOn hΦ
  have at' : ContDiffOn ℝ ∞ (fun x => βt (Φ x)) U := βt.contDiff.comp_contDiffOn hΦ
  have a3 : ContDiffOn ℝ ∞ (fun x => β3.flip (Φ x)) U := β3.flip.contDiff.comp_contDiffOn hΦ
  unfold zerothOrderOperator
  have t1 : ContDiffOn ℝ ∞ (fun x => gaugeInclusion ∘L ((-(2 : ℝ)) • (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ∘L β0 (Φ x))) ∘L orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) U :=
    contDiffOn_const.clm_comp (((contDiffOn_const.clm_comp a0).const_smul _).clm_comp contDiffOn_const)
  have t2 : ContDiffOn ℝ ∞ (fun x => selfDualInclusion ∘L ((-(2 : ℝ)) • βt (Φ x)) ∘L orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) U :=
    contDiffOn_const.clm_comp ((at'.const_smul _).clm_comp contDiffOn_const)
  have t3 : ContDiffOn ℝ ∞ (fun x => matterInclusion ∘L β3.flip (Φ x) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) U :=
    contDiffOn_const.clm_comp (a3.clm_comp contDiffOn_const)
  have hsnd : ContDiffOn ℝ ∞ (fun x => equationInclusion ∘L F x ∘L orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) U :=
    contDiffOn_const.clm_comp (hF.clm_comp contDiffOn_const)
  exact ((t1.add t2).add t3).sub hsnd

end DeformationOperatorStructure
end MonopoleEquations
