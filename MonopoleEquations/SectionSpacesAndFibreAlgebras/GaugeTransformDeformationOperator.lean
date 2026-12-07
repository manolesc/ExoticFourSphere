import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeEquivariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem withLp_toLp_fst_snd {α β : Type} (x : WithLp 2 (α × β)) : WithLp.toLp 2 (x.fst, x.snd) = x := rfl

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    ((1, 1, g) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · show ((star 1 * 1, star 1 * 1, star g * g) : SpinGaugeMonoid r s) = (1, 1, 1)
    rw [hg.1]; simp
  · show ((1 * star 1, 1 * star 1, g * star g) : SpinGaugeMonoid r s) = (1, 1, 1)
    rw [hg.2]; simp

theorem rotation_pureGauge_eq_one (hT : LeftRightMulIsDoubleCover) (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) :
    SpinGaugeMonoid.frameChange (fun y => ((1, 1, g y) : SpinGaugeMonoid r s)) x = 1 := by
  show leftRightMulCLM (star 1) (star 1) = 1
  rw [star_one]; exact hT.2.1

theorem positiveAction_one_one (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : P.positiveAction ((1, 1, g) : SpinGaugeMonoid r s) = P.groupAction g := by
  show P.quaternionMul 1 * P.groupAction g = P.groupAction g
  rw [hP.quaternionMul_one, one_mul]

theorem negativeAction_one_one (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : P.negativeAction ((1, 1, g) : SpinGaugeMonoid r s) = P.groupAction g := by
  show P.quaternionMul 1 * P.groupAction g = P.groupAction g
  rw [hP.quaternionMul_one, one_mul]

theorem contDiffOn_adjointPotential {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => (A x).ofLp i) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA
  exact (InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s).contDiff.comp_contDiffOn h1

theorem curvatureEquation_covariantDeriv_of_gaugeTransform (hT : ConnectionTransitionCovariance) (hE : FieldEquationTransitionCovariance) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {e : Frame} {U : Set RealFourSpace} {γ : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} (t : GaugeFactor r s → ℝ)
    (he : e.IsSmoothOn U) (hγ : ContDiffOn ℝ ∞ γ U) (hu : ∀ x ∈ U, γ x ∈ unitary (GaugeAmbientAlgebra r s))
    (hA' : ContDiffOn ℝ ∞ A' U) (hΦ' : ContDiffOn ℝ ∞ Φ' U)
    (hAA : ∀ x ∈ U, A x = gaugeTransform e γ A' x) (hΦΦ : ∀ x ∈ U, Φ x = P.groupAction (γ x) (Φ' x)) :
    ∀ x ∈ U, P.curvatureResidual t e A Φ x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (γ x)) (P.curvatureResidual t e A' Φ' x) ∧
      P.chiralOperator e A Φ x = P.groupAction (γ x) (P.chiralOperator e A' Φ' x) := by
  intro x hx
  obtain ⟨htr, htA⟩ := hT.gaugeTransform_isTransition he hγ hu
  have hAA' : ∀ x ∈ U, A x = transitionPotential e id (fun y => ((1, 1, γ y) : SpinGaugeMonoid r s)) A' x := fun y hy => by
    rw [htA]; exact hAA y hy
  have hΦP : ∀ x ∈ U, Φ x = P.positiveAction (((1, 1, γ x) : SpinGaugeMonoid r s)) (Φ' (id x)) := fun y hy => by
    rw [positiveAction_one_one P hP]; exact hΦΦ y hy
  have h := (hE.chiralOperator_transition hP htr hA' hΦ' hAA').1 hΦP x hx
  refine ⟨h.2 t, ?_⟩
  rw [h.1, negativeAction_one_one P hP]; rfl

theorem infinitesimalAction_of_gaugeTransform (hAT : LeftRightMulIsDoubleCover) (hT : ConnectionTransitionCovariance) (hI : NaturalUnderLocalIsometry) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {e : Frame} {U : Set RealFourSpace} {γ : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {ξ ξ' : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (he : e.IsSmoothOn U) (hγ : ContDiffOn ℝ ∞ γ U) (hu : ∀ x ∈ U, γ x ∈ unitary (GaugeAmbientAlgebra r s))
    (hA' : ContDiffOn ℝ ∞ A' U) (hξ' : ContDiffOn ℝ ∞ ξ' U)
    (hAA : ∀ x ∈ U, A x = gaugeTransform e γ A' x) (hΦΦ : ∀ x ∈ U, Φ x = P.groupAction (γ x) (Φ' x))
    (hξξ : ∀ x ∈ U, ξ x = InfinitesimalGaugeAlgebra.adjointAction (γ x) (ξ' x)) :
    ∀ x ∈ U, P.infinitesimalGaugeAction e A Φ ξ x = WithLp.toLp 2 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (γ x)) (P.infinitesimalGaugeAction e A' Φ' ξ' x).fst,
      P.groupAction (γ x) (P.infinitesimalGaugeAction e A' Φ' ξ' x).snd) := by
  intro x hx
  obtain ⟨htr, htA⟩ := hT.gaugeTransform_isTransition he hγ hu
  have hAA' : ∀ x ∈ U, A x = transitionPotential e id (fun y => ((1, 1, γ y) : SpinGaugeMonoid r s)) A' x := fun y hy => by
    rw [htA]; exact hAA y hy
  have hpar := (hT.isParallel_pullback_spinor_adjoint hP htr hAA').2.2
  have hc := (hI.covariantDeriv_eq_of_isParallel htr.isLocalIsometry hpar (contDiffOn_adjointPotential hA') hξ' (fun y hy => hξξ y hy) x hx).1
  rw [rotation_pureGauge_eq_one hAT] at hc
  refine withLp_prod_ext ?_ ?_
  · show -covariantDeriv e (adjointConnection A) ξ x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (γ x)) (-covariantDeriv e (adjointConnection A') ξ' x)
    rw [hc, map_neg]; rfl
  · show P.infinitesimalAction (ξ x) (Φ x) = P.groupAction (γ x) (P.infinitesimalAction (ξ' x) (Φ' x))
    rw [hξξ x hx, hΦΦ x hx]
    exact (congrArg (fun L : V →L[ℝ] V => L (Φ' x)) (hP.groupAction_mul_infinitesimalAction (hu x hx) (ξ' x))).symm

theorem deformationOperator_fst_of_gaugeTransform (hAT : LeftRightMulIsDoubleCover) (hT : ConnectionTransitionCovariance) (hI : NaturalUnderLocalIsometry) (hS : PrincipalSymbolEquivariance) (hDD : CodiffSelfDualIdentities)
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (t : GaugeFactor r s → ℝ)
    {e : Frame} {U : Set RealFourSpace} {γ : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V}
    {v v' : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V}
    (he : e.IsSmoothOn U) (hγ : ContDiffOn ℝ ∞ γ U) (hu : ∀ x ∈ U, γ x ∈ unitary (GaugeAmbientAlgebra r s))
    (hv' : ContDiffOn ℝ ∞ v' U)
    (hAA : ∀ x ∈ U, A x = gaugeTransform e γ A' x) (hΦΦ : ∀ x ∈ U, Φ x = P.groupAction (γ x) (Φ' x))
    (hvv : ∀ x ∈ U, v x = WithLp.toLp 2 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (γ x)) (v' x).fst, P.groupAction (γ x) (v' x).snd)) :
    ∀ x ∈ U, (P.deformationOperator t e A Φ v x).fst.fst = InfinitesimalGaugeAlgebra.adjointAction (γ x) (P.deformationOperator t e A' Φ' v' x).fst.fst := by
  intro x hx
  obtain ⟨htr, htA⟩ := hT.gaugeTransform_isTransition he hγ hu
  have hAA' : ∀ x ∈ U, A x = transitionPotential e id (fun y => ((1, 1, γ y) : SpinGaugeMonoid r s)) A' x := fun y hy => by
    rw [htA]; exact hAA y hy
  have hpar := (hT.isParallel_pullback_spinor_adjoint hP htr hAA').2.2
  have hw' : ContDiffOn ℝ ∞ (fun y => (v' y).fst) U :=
    (WithLp.fstL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hv'
  have hww : ∀ y ∈ U, (v y).fst = pullbackTensorMap (SpinGaugeMonoid.frameChange (fun y => ((1, 1, γ y) : SpinGaugeMonoid r s)) y)
      (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (fun y => ((1, 1, γ y) : SpinGaugeMonoid r s)) y)) ((v' (id y)).fst) := fun y hy => by
    rw [rotation_pureGauge_eq_one hAT, hvv y hy]; rfl
  have hdv := hI.divergence_eq_of_isParallel htr.isLocalIsometry hpar hw' hww x hx
  have hz := hS.zerothOrderDeformation_equivariant (k := ((1, 1, γ x) : SpinGaugeMonoid r s)) t (Φ' x) (v' x).fst (v' x).snd hP (mk_one_one_mem_unitary (hu x hx))
  have e1 : P.deformationOperator t e A Φ v x = WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A) (fun y => (v y).fst) x,
      P.chiralOperator e A (fun y => (v y).snd) x) + P.zerothOrderDeformation t (Φ x) (v x) := rfl
  have e2 : P.deformationOperator t e A' Φ' v' x = WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A') (fun y => (v' y).fst) x,
      P.chiralOperator e A' (fun y => (v' y).snd) x) + P.zerothOrderDeformation t (Φ' x) (v' x) := rfl
  have hvx : v x = WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star (1 : ℍ)) (star (1 : ℍ))) (InfinitesimalGaugeAlgebra.adjointAction (γ x)) (v' x).fst,
      P.positiveAction ((1, 1, γ x) : SpinGaugeMonoid r s) (v' x).snd) := by
    rw [hvv x hx, star_one, hAT.2.1, positiveAction_one_one P hP]
  have hΦx : Φ x = P.positiveAction ((1, 1, γ x) : SpinGaugeMonoid r s) (Φ' x) := by rw [positiveAction_one_one P hP]; exact hΦΦ x hx
  rw [e1, e2, WithLp.add_fst, WithLp.add_fst, WithLp.add_fst, WithLp.add_fst, hvx, hΦx, hz]
  show (codiffSelfDualOperator e (adjointConnection A) (fun y => (v y).fst) x).fst + InfinitesimalGaugeAlgebra.adjointAction (γ x) _ =
    InfinitesimalGaugeAlgebra.adjointAction (γ x) ((codiffSelfDualOperator e (adjointConnection A') (fun y => (v' y).fst) x).fst + _)
  rw [(hDD.firstOrderOperator_eq_divergence_antisymmetrize e (adjointConnection A) _ x).1, (hDD.firstOrderOperator_eq_divergence_antisymmetrize e (adjointConnection A') _ x).1, hdv, map_add, map_neg, withLp_toLp_fst_snd]
  rfl

end AtlasGaugeEquivariance
end MonopoleEquations
