import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
import MonopoleEquations.ThinTubeGluing.DeformationSymbolAnticommutation
import MonopoleEquations.ConnectionsAndCurvature.MetricConnectionSmoothness
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalGaugeInvariance
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem clm_fderiv_apply_eq_of_forall_comp_eq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : X → Y) (a : ℝ → X) (p a' : X)
    (hp : a 0 = p) (hn : DifferentiableAt ℝ n p) (ha : HasDerivAt a a' 0) (π : Y →L[ℝ] Z)
    (f : ℝ → Z) (f' : Z) (hf : HasDerivAt f f' 0) (heq : ∀ t, π (n (a t)) = f t) :
    π (fderiv ℝ n p a') = f' := by
  subst hp
  have h1 : HasDerivAt (fun t => π (n (a t))) (π (fderiv ℝ n (a 0) a')) 0 :=
    π.hasFDerivAt.comp_hasDerivAt 0 (hn.hasFDerivAt.comp_hasDerivAt 0 ha)
  have e : (fun t => π (n (a t))) = f := funext heq
  rw [e] at h1
  exact h1.unique hf

section
variable {r s : ℕ}

theorem hasDerivAt_exp_smul_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t :=
  hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t

theorem exp_zero_smul_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = (1 : GaugeAmbientAlgebra r s) := by
  simp

theorem hasDerivAt_adjointAction_exp (ξ : InfinitesimalGaugeAlgebra r s) :
    HasDerivAt (fun u : ℝ => InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))) (InfinitesimalGaugeAlgebra.bracket ξ) 0 := by
  have e := InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul (1 : GaugeAmbientAlgebra r s) ξ
  rw [mul_one, InfinitesimalGaugeAlgebra.adjointAction_one, mul_one] at e
  have hd : HasFDerivAt (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)
      (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))) (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) :=
    ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp)) _).hasFDerivAt
  refine (hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_toGaugeAlgebra ξ 0)).congr_deriv ?_
  simp [e]

theorem hasDerivAt_groupAction_exp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) :
    HasDerivAt (fun u : ℝ => P.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))) (P.infinitesimalAction ξ) 0 := by
  have := ((QuaternionicActionDerivative.hasFDerivAt_groupAction h _).comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_toGaugeAlgebra ξ 0))
  refine this.congr_deriv ?_
  show _ = fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)
  simp
end

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} {A : GaugePotential 2 2} (h : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have hi : ContDiffOn ℝ ∞ (fun x => A x i) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn h
  exact (InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).contDiff.comp_contDiffOn hi

theorem contDiffOn_infinitesimalGaugeAction {e : Frame} {U : Set RealFourSpace} {c : RealFourSpace → FieldSpace} {ξ : RealFourSpace → GaugeAlgebra} (he : e.IsSmoothOn U)
    (hc : ContDiffOn ℝ ∞ c U) (hξ : ContDiffOn ℝ ∞ ξ U) : ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c ξ) U := by
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := DeformationOperatorStructure.contDiffOn_withLp_fst hc
  have hΦ : ContDiffOn ℝ ∞ (spinorPart c) U := DeformationOperatorStructure.contDiffOn_withLp_snd hc
  have h1 : ContDiffOn ℝ ∞ (fun x => -covariantDeriv e (adjointConnection (potentialPart c)) ξ x) U :=
    (contDiffOn_covariantDeriv he (contDiffOn_adjointConnection hA) hξ).neg
  have h2 : ContDiffOn ℝ ∞ (fun x => bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (spinorPart c x)) U :=
    (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn hξ).clm_apply hΦ
  exact DeformationOperatorStructure.contDiffOn_toLp_prod h1 h2

theorem equationSpace_ext {a b : EquationSpace} (h1 : ∀ i, a.fst i = b.fst i) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext h1) h2)

theorem differentiableAt_apply_of_contDiffOn_prod {U : Set RealFourSpace} {N : RealFourSpace → MatterSpace → EquationSpace} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ Set.univ)) {x : RealFourSpace} (hx : x ∈ U) (v : MatterSpace) :
    DifferentiableAt ℝ (N x) v := by
  have hU' : IsOpen (U ×ˢ (Set.univ : Set MatterSpace)) := hU.prod isOpen_univ
  have hm : (x, v) ∈ U ×ˢ (Set.univ : Set MatterSpace) := ⟨hx, trivial⟩
  have hd : DifferentiableAt ℝ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v) :=
    ((hN.differentiableOn (by simp)) _ hm).differentiableAt (hU'.mem_nhds hm)
  exact (hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)).differentiableAt

theorem exp_smul_toGaugeAlgebra_mem_unitary (ξ : GaugeAlgebra) (u : ℝ) : NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [← map_smul]; exact exp_toGaugeAlgebra_mem_unitary _

theorem fderiv_infinitesimalAction_eq_of_equivariant {N : MatterSpace → EquationSpace} {φ : MatterSpace} (hNd : DifferentiableAt ℝ N φ)
    (hN : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N v)) (ξ : GaugeAlgebra) :
    (∀ i, (fderiv ℝ N φ (bifundamentalDoubletFirstRep.infinitesimalAction ξ φ)).fst i = InfinitesimalGaugeAlgebra.bracket ξ ((N φ).fst i)) ∧
    (fderiv ℝ N φ (bifundamentalDoubletFirstRep.infinitesimalAction ξ φ)).snd = bifundamentalDoubletFirstRep.infinitesimalAction ξ ((N φ).snd) := by
  have ha : HasDerivAt (fun u : ℝ => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) φ) (bifundamentalDoubletFirstRep.infinitesimalAction ξ φ) 0 :=
    (ContinuousLinearMap.apply ℝ MatterSpace φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_groupAction_exp DeformationOperatorStructure.bifundamentalDoubletFirstRep_isQuaternionicUnitary ξ)
  have hp : bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) φ = φ := by
    rw [exp_zero_smul_toGaugeAlgebra, DeformationOperatorStructure.bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl
  refine ⟨fun i => ?_, ?_⟩
  · have hf : HasDerivAt (fun u : ℝ => InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) ((N φ).fst i))
        (InfinitesimalGaugeAlgebra.bracket ξ ((N φ).fst i)) 0 :=
      (ContinuousLinearMap.apply ℝ GaugeAlgebra ((N φ).fst i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_adjointAction_exp ξ)
    exact clm_fderiv_apply_eq_of_forall_comp_eq N _ φ _ hp hNd ha ((piLpProj GaugeAlgebra i).comp (orthogonalSumFst (SelfDualTensor GaugeAlgebra) MatterSpace)) _ _ hf fun t => by
      rw [hN _ (exp_smul_toGaugeAlgebra_mem_unitary ξ t)]
      exact DeformationOperatorStructure.equationSymmetryAction_one_one_fst_eq_ad _ _ _
  · have hf : HasDerivAt (fun u : ℝ => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (N φ).snd)
        (bifundamentalDoubletFirstRep.infinitesimalAction ξ (N φ).snd) 0 :=
      (ContinuousLinearMap.apply ℝ MatterSpace (N φ).snd).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_groupAction_exp DeformationOperatorStructure.bifundamentalDoubletFirstRep_isQuaternionicUnitary ξ)
    exact clm_fderiv_apply_eq_of_forall_comp_eq N _ φ _ hp hNd ha (orthogonalSumSnd (SelfDualTensor GaugeAlgebra) MatterSpace) _ _ hf fun t => by
      rw [hN _ (exp_smul_toGaugeAlgebra_mem_unitary ξ t)]
      exact DeformationOperatorStructure.equationSymmetryAction_one_one_snd _ _

theorem linearizedEquations_infinitesimalGaugeAction_eq_zero [Fact DeformationExpansion] {e : Frame} {U : Set RealFourSpace} {N : RealFourSpace → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace}
    {ξ : RealFourSpace → GaugeAlgebra} (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ c U)
    (hNeq : ∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v))
    (hξ : ContDiffOn ℝ ∞ ξ U) (hS : SolvesOn e N U c) (x : RealFourSpace) (hx : x ∈ U) :
    periodicLinearizedEquations e N c (infinitesimalGaugeAction e c ξ) x = 0 := by
  obtain ⟨hF, hD, -⟩ := (Fact.out : DeformationExpansion).deformationOperator_comp_infinitesimalGaugeAction firstRepCouplings (P := bifundamentalDoubletFirstRep) DeformationOperatorStructure.bifundamentalDoubletFirstRep_isQuaternionicUnitary he
    (DeformationOperatorStructure.contDiffOn_withLp_fst hc) (DeformationOperatorStructure.contDiffOn_withLp_snd hc) hξ x hx
  have hsol : periodicFieldEquations e c x = N x (c x).snd := hS.2 x hx
  have hsF : bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (potentialPart c) (spinorPart c) x = (N x (c x).snd).fst := by rw [← hsol]; rfl
  have hsD : bifundamentalDoubletFirstRep.chiralOperator e (potentialPart c) (spinorPart c) x = (N x (c x).snd).snd := by rw [← hsol]; rfl
  obtain ⟨d1, d2⟩ := fderiv_infinitesimalAction_eq_of_equivariant (differentiableAt_apply_of_contDiffOn_prod he.isOpen hN hx (c x).snd)
    (fun g hg v => hNeq x hx g hg v) (ξ x)
  have hv : (infinitesimalGaugeAction e c ξ x).snd = bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (c x).snd := rfl
  have hw : infinitesimalGaugeAction e c ξ = bifundamentalDoubletFirstRep.infinitesimalGaugeAction e (potentialPart c) (spinorPart c) ξ := rfl
  simp only [periodicLinearizedEquations]
  rw [sub_eq_zero, hv, hw]
  refine equationSpace_ext (fun i => ?_) ?_
  · rw [d1 i, ← hsF]
    exact hF i
  · rw [d2, ← hsD]
    exact hD

end InfinitesimalGaugeInvariance

open InfinitesimalGaugeInvariance in
theorem infinitesimalGaugeActionProperties_holds [Fact DeformationExpansion] : InfinitesimalGaugeActionProperties := by
  intro e U N c he hN hc hNeq ξ hξ
  exact ⟨contDiffOn_infinitesimalGaugeAction he hc hξ, fun hS x hx => linearizedEquations_infinitesimalGaugeAction_eq_zero he hN hc hNeq hξ hS x hx⟩

instance instFactInfinitesimalGaugeActionProperties [Fact DeformationExpansion] : Fact InfinitesimalGaugeActionProperties := ⟨infinitesimalGaugeActionProperties_holds⟩

end MonopoleEquations
