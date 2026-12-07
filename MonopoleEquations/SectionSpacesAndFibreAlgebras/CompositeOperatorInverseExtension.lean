import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartTargetEvaluationIdentities
open scoped ContDiff Topology Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueSmoothExtension
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem good_of_isEquivalentToCoordinateNorm (hRel : CoordinateScaleCompactInjective) (hCo : CoordinateScaleComplete) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) : σ.IsAdmissible :=
  ⟨(hRel X 𝒜 W κ hκ σ hσ).1, (hRel X 𝒜 W κ hκ σ hσ).2, hCo X 𝒜 W κ hκ σ hσ⟩

theorem exists_extendsSmoothly_shiftedCompositeOperatorInverse (hR : ExistsSmoothResolvent) (hVR : VolumeDensityRatioWeight) (hE : DeformationOperatorsAdjointHypoelliptic) (hC : ExistsCoordinateScale) (hRel : CoordinateScaleCompactInjective)
    (hCo : CoordinateScaleComplete) (hM : LocalOperatorsExist) (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B)
    (hX : B.configCocycle.IsOrthogonalCocycle) (hWp : B.positiveFieldCocycle.IsOrthogonalCocycle) (hWneg : B.negativeFieldCocycle.IsOrthogonalCocycle)
    (σX : InnerProductScale B.configCocycle.smoothSections) (hσX : IsEquivalentToCoordinateNorm σX) (σ0 : InnerProductScale B.positiveFieldCocycle.smoothSections) (h0 : IsEquivalentToCoordinateNorm σ0)
    (hl2 : ZerothInnerEqIntegral (𝒟.metric 0).frameGeometry σ0)
    {Dp : AffineFirstOrderOperator B.configCocycle.smoothSections B.positiveFieldCocycle.smoothSections B.negativeFieldCocycle.smoothSections} {Dm : AffineFirstOrderOperator B.configCocycle.smoothSections B.negativeFieldCocycle.smoothSections B.positiveFieldCocycle.smoothSections}
    (hD : 𝒟.IsDeformationOperatorPair Dp Dm)
    (hVal : ∀ σ' : InnerProductScale B.negativeFieldCocycle.smoothSections, IsEquivalentToCoordinateNorm σ' → Dp.IsAdmissible σX σ0 σ' ∧ Dm.IsAdmissible σX σ' σ0)
    (m : ℝ) (hm : 0 < m) (S : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections) (hS : σX.ExtendsSmoothly σ0 S) :
    ∃ F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections, σX.ExtendsSmoothly σ0 F ∧ ∀ t u (f : 𝒜.LocalFamily (DeformationDomainFiber r s V)),
      𝒜.EqOnTargets (S t u).1 f → (F t u).1 = (𝒟.metric t).shiftedCompositeOperatorInverse m (𝒟.configuration t u.1).potential f := by
  obtain ⟨σ', h', -⟩ := (hC X 𝒜 (DeformationTargetFiber r s V) B.negativeFieldCocycle hWneg).1 (𝒟.metric 0).frameGeometry
  have hpos : ∀ t, ∃ (w : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) (c : ℝ), 0 < c ∧ σ0.IsBoundedLinear σ0 0 0 w ∧
      (∀ v, c * σ0.innerForm 0 v v ≤ σ0.innerForm 0 (w v) v) ∧
      ∀ u v, 0 ≤ σ0.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v)) := by
    intro t
    obtain ⟨wv, -, hw⟩ := hVR X 𝒜 r s V P hP B 𝒟 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWp
    obtain ⟨hpath, hl⟩ := hw σ0 h0
    obtain ⟨hip, c, hc, hcw⟩ := hl hl2 t
    obtain ⟨σt, ht, hlt⟩ := (hC X 𝒜 (DeformationTargetFiber r s V) B.negativeFieldCocycle hWneg).1 (𝒟.metric t).frameGeometry
    refine ⟨wv t, c, hc, (hpath 0).1 t, hcw, fun u v => ?_⟩
    rw [hip, ← (hE X 𝒜 r s V P hP B 𝒟 Dp Dm hD t).1 u v (Dp.eval t u v)]
    have := σt.inner_zero_self_nonneg (Dp.eval t u v)
    rw [hlt] at this
    exact this
  obtain ⟨huniq, hlift⟩ := hR B.configCocycle.smoothSections σX B.positiveFieldCocycle.smoothSections σ0 B.negativeFieldCocycle.smoothSections σ' Dp Dm m
    (good_of_isEquivalentToCoordinateNorm hRel hCo hX hσX) (good_of_isEquivalentToCoordinateNorm hRel hCo hWp h0) (good_of_isEquivalentToCoordinateNorm hRel hCo hWneg h')
    (hVal σ' h').1 (hVal σ' h').2 hm
    (fun t => (hE X 𝒜 r s V P hP B 𝒟 Dp Dm hD t).2 σ0 σ' h0 h') hpos
  let F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections := fun t u => (huniq t u (S t u)).exists.choose
  have hF : ∀ t u, m • F t u + Dm.eval t u (Dp.eval t u (F t u)) = S t u := fun t u =>
    (huniq t u (S t u)).exists.choose_spec
  refine ⟨F, hlift S F hS hF, fun t u f hf => ?_⟩
  have h1 := (smul_add_eval_eval_eq_iff hM hWp 𝒟 hD m t u (F t u) (S t u) f hf).1 (hF t u)
  have h2 : (𝒟.metric t).IsShiftedCompositeOperatorSolution m (𝒟.configuration t u.1).potential f ((𝒟.metric t).shiftedCompositeOperatorInverse m (𝒟.configuration t u.1).potential f) :=
    Classical.epsilon_spec (p := (𝒟.metric t).IsShiftedCompositeOperatorSolution m (𝒟.configuration t u.1).potential f) ⟨_, h1⟩
  let G : B.positiveFieldCocycle.smoothSections := ⟨_, h2.1⟩
  have h3 := (smul_add_eval_eval_eq_iff hM hWp 𝒟 hD m t u G (S t u) f hf).2 h2
  exact congrArg Subtype.val ((huniq t u (S t u)).unique (hF t u) h3)

end WordValueSmoothExtension
end MonopoleEquations
