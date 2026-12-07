import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SameSpinTransitionNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem chiralOperatorAdjoint_congr (e : Frame) {A A' : GaugePotential r s} {Ψ Ψ' : RealFourSpace → V} {x : RealFourSpace} (hA : A x = A' x)
    (hΨ : Ψ =ᶠ[𝓝 x] Ψ') : P.chiralOperatorAdjoint e A Ψ x = P.chiralOperatorAdjoint e A' Ψ' x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, QuaternionicRepresentation.negativeSpinorConnection, hA, hΨ.fderiv_eq,
    hΨ.eq_of_nhds]

theorem gaugeTransform_congr_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

theorem hasSameSpinTransitions_of_common_left {B B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h₁ : HasSameSpinTransitions B B₁) (h₂ : HasSameSpinTransitions B B₂) : HasSameSpinTransitions B₁ B₂ :=
  fun a b x hx => ⟨(h₂ a b x hx).1.trans (h₁ a b x hx).1.symm, (h₂ a b x hx).2.trans (h₁ a b x hx).2.symm⟩

theorem operation_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (hs : HasSameSpinTransitions B B') {o : LinearBundleMap 𝒜 r s V} (ho : o.IsAdmissible B) : o.IsAdmissible B' := by
  have key : ∀ ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ), (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ →
      (B'.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ := fun ϖ h => ⟨h.1, fun a b x hx => by
    rw [h.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (hs a b x hx).1]⟩
  cases o with
  | smulByFunction f => exact ho
  | imaginaryQuaternionMul ϖ => exact key ϖ ho
  | selfDualToScalar ϖ => exact key ϖ ho
  | scalarToSelfDual ϖ => exact key ϖ ho
  | couplingScale c => exact ho
  | blockProjection π => exact ho

theorem word_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (hs : HasSameSpinTransitions B B') : ∀ {w : OperatorWord 𝒜 r s V}, w.IsAdmissible B → w.IsAdmissible B'
  | .field, _ => trivial
  | .constant _, _ => trivial
  | .applyMap _ _, h => ⟨operation_isAdmissible_of_hasSameSpinTransitions hs h.1, word_isAdmissible_of_hasSameSpinTransitions hs h.2⟩
  | .momentMap _ _, h => ⟨word_isAdmissible_of_hasSameSpinTransitions hs h.1, word_isAdmissible_of_hasSameSpinTransitions hs h.2⟩
  | .action _ _, h => ⟨word_isAdmissible_of_hasSameSpinTransitions hs h.1, word_isAdmissible_of_hasSameSpinTransitions hs h.2⟩

theorem thickening_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (hs : HasSameSpinTransitions B B') {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) : p.IsAdmissible B' :=
  ⟨hp.1, fun i => word_isAdmissible_of_hasSameSpinTransitions hs (hp.2.1 i), hp.2.2⟩

def ambientStarCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => Prod.ext (funext fun i => Quaternion.star_smul c (a.1 i))
      (funext fun j => by
        show star (c • a.2 j) = c • star (a.2 j)
        rw [star_smul, star_trivial]) }

theorem unitaryOn_star {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨(ambientStarCLM r s).contDiff.comp_contDiffOn hg.contDiffOn, fun x hx => Unitary.star_mem (hg.mem_unitary x hx)⟩

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem fst_eq_orthogonalSumFst (u : OrthogonalSum W W') : u.fst = orthogonalSumFst W W' u := rfl
end

theorem orthogonalSumFst_deformationDomainAction (g : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    orthogonalSumFst _ _ (P.positiveGaugeAction g u) = P.groupAction g (orthogonalSumFst _ _ u) := rfl

theorem differentiableAt_pair_zero {f : RealFourSpace → V} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (orthogonalSumMk (f y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : DeformationTargetFiber r s V)) x := by
  have : (fun y => (orthogonalSumMk (f y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : DeformationTargetFiber r s V)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).symm ∘ fun y => (f y, (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) :=
    rfl
  rw [this]
  exact (ContinuousLinearEquiv.differentiableAt _).comp x (hf.prodMk (differentiableAt_const _))

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem isBundleIsomorphism_symm_star [Fact AtlasPropertiesHold] {B₁ B₂ : LiftedPrincipalBundle P 𝒜} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hi : IsBundleIsomorphism B₁ B₂ h) :
    IsBundleIsomorphism B₂ B₁ (fun a x => star (h a x)) := by
  have AA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  refine ⟨fun a => unitaryOn_star (hi.1 a), fun a b x hx => ?_⟩
  have hxa : x ∈ 𝒜.chartTarget a := AA.overlap_subset a b hx
  have hyb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := AA.overlap_subset b a (AA.transition_mem_overlap a b x hx)
  have ua := (hi.1 a).mem_unitary x hxa
  have ub := (hi.1 b).mem_unitary _ hyb
  have e := hi.2 a b x hx
  calc star (h a x) * SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x
      = star (h a x) * (SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * h b (𝒜.transition a b x)) * star (h b (𝒜.transition a b x)) := by
        rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem ub, mul_one]
    _ = star (h a x) * (h a x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x) * star (h b (𝒜.transition a b x)) := by rw [e]
    _ = SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x * star (h b (𝒜.transition a b x)) := by
        rw [← mul_assoc (star (h a x)), Unitary.star_mul_self_of_mem ua, one_mul]

end SameSpinTransitionNaturality
end MonopoleEquations
