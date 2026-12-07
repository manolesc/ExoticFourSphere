import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartTargetSmoothSections
open scoped ContDiff Topology Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueSmoothExtension

theorem adjointChiralCodiffOperator_congr_of_eventuallyEq {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (e : Frame) (A : GaugePotential r s) {χ χ' : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (h : χ =ᶠ[𝓝 x] χ') :
    P.adjointChiralCodiffOperator e A χ x = P.adjointChiralCodiffOperator e A χ' x := by
  have h1 : (fun y => (χ y).fst) =ᶠ[𝓝 x] (fun y => (χ' y).fst) := h.fun_comp WithLp.fst
  have h2 : (fun y => (χ y).snd) =ᶠ[𝓝 x] (fun y => (χ' y).snd) := h.fun_comp WithLp.snd
  simp only [QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.chiralOperatorAdjoint, codiffSelfDualOperator, Pi.neg_apply, (firstOrderOperator_congr (e := e) (Γ := P.negativeSpinorConnection e A) h1 P.adjointSymbol).eq_of_nhds,
    (firstOrderOperator_congr (e := e) (Γ := (adjointConnection A).cotangentTensor e) h2 (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s))).eq_of_nhds]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem eval_comp_eval_apply_of_mem_chartTarget (𝒟 : DeformationPath B) {Dp : AffineFirstOrderOperator B.configCocycle.smoothSections B.positiveFieldCocycle.smoothSections B.negativeFieldCocycle.smoothSections} {Dm : AffineFirstOrderOperator B.configCocycle.smoothSections B.negativeFieldCocycle.smoothSections B.positiveFieldCocycle.smoothSections}
    (hD : 𝒟.IsDeformationOperatorPair Dp Dm) (t : ℝ) (u : B.configCocycle.smoothSections) (v : B.positiveFieldCocycle.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (Dm.eval t u (Dp.eval t u v)).1 a x = P.adjointChiralCodiffOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a)
      (P.unperturbedDeformationOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (v.1 a)) x := by
  rw [hD.eval_negative_eqOn t u (Dp.eval t u v) a hx]
  exact adjointChiralCodiffOperator_congr_of_eventuallyEq P _ _ (Filter.eventuallyEq_of_mem ((isOpen_chartTarget a).mem_nhds hx) (hD.eval_positive_eqOn t u v a))

theorem smul_add_eval_eval_eq_iff (hM : LocalOperatorsExist) (hWp : B.positiveFieldCocycle.IsOrthogonalCocycle) (𝒟 : DeformationPath B)
    {Dp : AffineFirstOrderOperator B.configCocycle.smoothSections B.positiveFieldCocycle.smoothSections B.negativeFieldCocycle.smoothSections} {Dm : AffineFirstOrderOperator B.configCocycle.smoothSections B.negativeFieldCocycle.smoothSections B.positiveFieldCocycle.smoothSections}
    (hD : 𝒟.IsDeformationOperatorPair Dp Dm) (m t : ℝ) (u : B.configCocycle.smoothSections) (v S : B.positiveFieldCocycle.smoothSections) (f : 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (hf : 𝒜.EqOnTargets S.1 f) :
    m • v + Dm.eval t u (Dp.eval t u v) = S ↔ (𝒟.metric t).IsShiftedCompositeOperatorSolution m (𝒟.configuration t u.1).potential f v.1 := by
  constructor
  · intro h
    refine ⟨v.2, fun a x hx => ?_⟩
    rw [← hf a hx, ← h, smoothSections_add_apply, smoothSections_smul_apply, eval_comp_eval_apply_of_mem_chartTarget 𝒟 hD t u v a hx]
  · intro h
    refine smoothSections_eq_of_eqOnTargets hM hWp fun a x hx => ?_
    rw [smoothSections_add_apply, smoothSections_smul_apply, eval_comp_eval_apply_of_mem_chartTarget 𝒟 hD t u v a hx, hf a hx]
    exact h.2 a x hx

end WordValueSmoothExtension
end MonopoleEquations
