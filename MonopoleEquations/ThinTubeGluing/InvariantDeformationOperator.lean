import MonopoleEquations.ThinTubeGluing.InvariantFieldNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeSymmetryEquivariance
section
variable {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : SpinGaugeMonoid 2 2} {c v : RealFourSpace → FieldSpace}

theorem contDiffOn_adjointConnection {A : GaugePotential 2 2} (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (adjointConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => (A x).ofLp i) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => GaugeAlgebra) i).contDiff.comp_contDiffOn hA
  exact (InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).contDiff.comp_contDiffOn h1

theorem isParallel_adjointConnection_pullback [Fact ConnectionTransitionCovariance] (htr : IsTransition e U e U ψ (fun _ => k)) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    IsParallel e U ((adjointConnection (potentialPart c)).pullback ψ (SpinGaugeMonoid.frameChange fun _ => k)) (adjointConnection (potentialPart c)) fun _ => InfinitesimalGaugeAlgebra.adjointAction k.2.2 :=
  ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint isQuaternionicUnitary_bifundamentalDoubletFirstRep htr (potentialPart_eq_transitionPotential_of_invariant hc)).2.2

theorem codiffSelfDualOperator_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance]
    (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x)))
    (hvs : ContDiffOn ℝ ∞ v U) (hv : ∀ x ∈ U, v x = fieldSymmetryAction k (v (ψ x))) :
    ∀ x ∈ U, codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) x =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L orthogonalSumSnd _ _)
        (codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) (ψ x)) := by
  intro x hx
  have hI := (Fact.out : NaturalUnderLocalIsometry)
  have hpar := (hI.isParallel_cotangentTensorMap htr.isLocalIsometry (isParallel_adjointConnection_pullback htr hc)).1
  have hsm : ContDiffOn ℝ ∞ ((adjointConnection (potentialPart c)).cotangentTensor e) U := contDiffOn_cotangentTensor htr.isLocalIsometry.source_smoothOn (contDiffOn_adjointConnection (contDiffOn_potentialPart hcs))
  have hw : ContDiffOn ℝ ∞ (fun y => (v y).fst) U := contDiffOn_potentialPart hvs
  have hcov := (hI.covariantDeriv_eq_of_isParallel (u := fun y => (v y).fst) (u' := fun y => (v y).fst) htr.isLocalIsometry hpar hsm hw (fun y hy => by rw [hv y hy]; rfl) x hx).1
  have hn := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary isQuaternionicUnitary_bifundamentalDoubletFirstRep hk
  have hd := ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (p := k.1) (q := k.2.1) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) hn.2.2.2.1 hn.2.2.2.2.1).1
  simp only [codiffSelfDualOperator, firstOrderOperator_eq_principalSymbol]
  rw [hcov]
  exact congrArg (fun L : _ →L[ℝ] _ => L (covariantDeriv e ((adjointConnection (potentialPart c)).cotangentTensor e) (fun y => (v y).fst) (ψ x))) hd

theorem chiralOperator_eq_negativeAction_of_invariant [Fact FieldEquationTransitionCovariance] (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x)))
    (hvs : ContDiffOn ℝ ∞ v U) (hv : ∀ x ∈ U, v x = fieldSymmetryAction k (v (ψ x))) :
    ∀ x ∈ U, bifundamentalDoubletFirstRep.chiralOperator e (potentialPart c) (fun y => (v y).snd) x =
      bifundamentalDoubletFirstRep.negativeAction k (bifundamentalDoubletFirstRep.chiralOperator e (potentialPart c) (fun y => (v y).snd) (ψ x)) := by
  intro x hx
  exact (((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition isQuaternionicUnitary_bifundamentalDoubletFirstRep htr (contDiffOn_potentialPart hcs) (contDiffOn_spinorPart hvs) (potentialPart_eq_transitionPotential_of_invariant hc)).1
    (fun y hy => by rw [hv y hy]; rfl) x hx).1

theorem zerothOrderDeformation_positiveAction [Fact PrincipalSymbolEquivariance] (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (w : FieldSpace) :
    bifundamentalDoubletFirstRep.zerothOrderDeformation t (bifundamentalDoubletFirstRep.positiveAction k Φ) (fieldSymmetryAction k w) =
      WithLp.toLp 2 (WithLp.toLp 2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2 (bifundamentalDoubletFirstRep.zerothOrderDeformation t Φ w).fst.fst,
        selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (bifundamentalDoubletFirstRep.zerothOrderDeformation t Φ w).fst.snd), bifundamentalDoubletFirstRep.negativeAction k (bifundamentalDoubletFirstRep.zerothOrderDeformation t Φ w).snd) :=
  (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant t Φ w.fst w.snd isQuaternionicUnitary_bifundamentalDoubletFirstRep hk

theorem infinitesimalActionDual_positiveAction [Fact PrincipalSymbolEquivariance] (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Φ φ : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.positiveAction k Φ) (bifundamentalDoubletFirstRep.positiveAction k φ) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ) := by
  have h := congrArg (fun z => z.fst.fst) (zerothOrderDeformation_positiveAction hk firstRepCouplings Φ (WithLp.toLp 2 (0, φ)))
  have e1 : fieldSymmetryAction k (WithLp.toLp 2 (0, φ)) = WithLp.toLp 2 (0, bifundamentalDoubletFirstRep.positiveAction k φ) := by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ rfl)
    exact (fieldSymmetryAction_fst k _).trans (map_zero _)
  rw [e1] at h
  simpa [QuaternionicRepresentation.zerothOrderDeformation] using h

theorem deformationOperator_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance]
    (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x)))
    (hvs : ContDiffOn ℝ ∞ v U) (hv : ∀ x ∈ U, v x = fieldSymmetryAction k (v (ψ x))) (t : GaugeFactor 2 2 → ℝ) :
    ∀ x ∈ U, (bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v x).fst.fst =
        InfinitesimalGaugeAlgebra.adjointAction k.2.2 (bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v (ψ x)).fst.fst ∧
      (bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v x).fst.snd =
        selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v (ψ x)).fst.snd ∧
      (bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v x).snd = bifundamentalDoubletFirstRep.negativeAction k (bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v (ψ x)).snd := by
  intro x hx
  have hδ := codiffSelfDualOperator_eq_of_invariant hk htr hcs hc hvs hv x hx
  have hD := chiralOperator_eq_negativeAction_of_invariant htr hcs hc hvs hv x hx
  have e1 : bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v x = WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) x,
      bifundamentalDoubletFirstRep.chiralOperator e (potentialPart c) (fun y => (v y).snd) x) + bifundamentalDoubletFirstRep.zerothOrderDeformation t (spinorPart c x) (v x) := rfl
  have e2 : bifundamentalDoubletFirstRep.deformationOperator t e (potentialPart c) (spinorPart c) v (ψ x) = WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection (potentialPart c)) (fun y => (v y).fst) (ψ x),
      bifundamentalDoubletFirstRep.chiralOperator e (potentialPart c) (fun y => (v y).snd) (ψ x)) + bifundamentalDoubletFirstRep.zerothOrderDeformation t (spinorPart c (ψ x)) (v (ψ x)) := rfl
  rw [e1, e2, spinorPart_eq_positiveAction_of_invariant hc x hx, hv x hx, zerothOrderDeformation_positiveAction hk, hδ, hD]
  simp only [WithLp.add_fst, WithLp.add_snd, map_add]
  exact ⟨rfl, rfl, rfl⟩

end
end TubeSymmetryEquivariance
end MonopoleEquations
