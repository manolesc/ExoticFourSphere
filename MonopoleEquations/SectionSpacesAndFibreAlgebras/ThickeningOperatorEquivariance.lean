import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConstantBundleMapSections
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointCoefficients

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem chiralOperatorAdjoint_add_potential (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e (fun y => A y + α y) ψ x = P.chiralOperatorAdjoint e A ψ x - ∑ i, P.adjointSymbol i (P.infinitesimalAction (α x i) (ψ x)) := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, Finset.sum_add_distrib]
  abel

theorem negativeAction_gauge_eq_groupAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) :
    P.negativeAction ((1, 1, g) : SpinGaugeMonoid r s) = P.groupAction g := by
  show P.quaternionMul 1 * P.groupAction g = P.groupAction g
  rw [hP.quaternionMul_one, one_mul]

theorem positiveAction_gauge_eq_groupAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) :
    P.positiveAction ((1, 1, g) : SpinGaugeMonoid r s) = P.groupAction g := by
  show P.quaternionMul 1 * P.groupAction g = P.groupAction g
  rw [hP.quaternionMul_one, one_mul]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {Θ : B.SectionThickening p.numWords} {𝒮 : B.ScaledSystem}

theorem isConstantBundleMap_positiveField_positive : B.positiveFieldCocycle.IsConstantBundleMap B.positiveActionCocycle (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) := by
  intro a b x _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [LiftedPrincipalBundle.positiveFieldCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumFst]

theorem isConstantBundleMap_positiveField_equation : B.positiveFieldCocycle.IsConstantBundleMap B.equationCocycle (orthogonalSumProd (orthogonalSumSnd (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) ∘L orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))
    (0 : DeformationDomainFiber r s V →L[ℝ] V)) := by
  intro a b x _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [LiftedPrincipalBundle.positiveFieldCocycle, LiftedPrincipalBundle.equationCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]

theorem thickeningMaps_lift_and_equivariant (hM : LocalOperatorsExist) (hW : FibreAlgebraOperationsContinuousLinear) (hLA : SmoothLiftCalculus) (hCE : ExistsCoordinateScale) (hCD : CoordinateScaleDifferentialBounds) (hWL : ExistsWordValueLift)
    (hWD : WordValueDerivGaugeCovariant) (hGD : GeometricSystemCorrespondence) (hDG : DeformationOperatorGlobalProperties) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (hT : 𝒟.IsGeometricThickening p Θ)
    (hp : p.IsAdmissible B) (hY : B.equationCocycle.IsOrthogonalCocycle) (hPv : B.positiveActionCocycle.IsOrthogonalCocycle) :
    (∀ i, 𝒮.configScale.ExtendsSmoothly Θ.targetScale (Θ.thickeningSection i) ∧ 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale (Θ.thickeningEquationSection i)) ∧
    ∀ i t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, Θ.thickeningSection i t (𝒮.gaugeAction t g u) = Θ.targetRep g (Θ.thickeningSection i t u) ∧
      Θ.thickeningEquationSection i t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (Θ.thickeningEquationSection i t u) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -⟩ := hW r s V P hP
  have hWp : B.positiveFieldCocycle.IsOrthogonalCocycle := (hDG r s V X P 𝒜 B (𝒟.metric 0) hP).1
  obtain ⟨σ, cσ, -⟩ := (hCE X 𝒜 _ B.positiveFieldCocycle hWp).1 (𝒟.metric 0).frameGeometry
  have hF : ∀ i, ∃ F, 𝒟.IsWordValue p.shift (p.word i) 𝒮.configScale σ F := fun i =>
    hWL X 𝒜 r s V P hP B 𝒟 p.shift hp.1 𝒮.configScale σ hG.configScale_isEquivalentToCoordinateNorm cσ (p.word i) (hp.2.1 i)
  choose F hF using hF
  obtain ⟨prP, hprP⟩ := exists_sectionMap_of_isConstantBundleMap hM hWp hPv _ isConstantBundleMap_positiveField_positive
  obtain ⟨prY, hprY⟩ := exists_sectionMap_of_isConstantBundleMap hM hWp hY _ isConstantBundleMap_positiveField_equation
  have eU : ∀ i, Θ.thickeningSection i = fun t u => prP (F i t u) := fun i => funext fun t => funext fun u =>
    smoothSections_ext hM hPv fun a x hx => by rw [hT.wordSection_apply i t u a x hx, hprP _ a x hx, (hF i).eqOn_wordValue t u a hx]; rfl
  have eUF : ∀ i, Θ.thickeningEquationSection i = fun t u => prY (F i t u) := fun i => funext fun t => funext fun u =>
    smoothSections_ext hM hY fun a x hx => by
      rw [hT.wordCurvature_apply i t u a x hx, hprY _ a x hx, (hF i).eqOn_wordValue t u a hx]; simp [orthogonalSumProd, orthogonalSumSnd]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i t g hg u => ?_⟩
  · rw [eU i]
    exact (hLA _ 𝒮.configScale _ σ _ Θ.targetScale _ Θ.targetScale).2.2.2.2.1 (F i) (fun _ => prP) (hF i).lifts fun k =>
      ⟨fun _ => isBoundedLinear_of_pointwise hCD hWp hPv cσ hT.isEquivalentToCoordinateNorm_positiveScale prP _ hprP k, contDiff_const⟩
  · rw [eUF i]
    exact (hLA _ 𝒮.configScale _ σ _ 𝒮.equationScale _ 𝒮.equationScale).2.2.2.2.1 (F i) (fun _ => prY) (hF i).lifts fun k =>
      ⟨fun _ => isBoundedLinear_of_pointwise hCD hWp hY cσ hG.equationScale_isEquivalentToCoordinateNorm prY _ hprY k, contDiff_const⟩
  obtain ⟨g', hg', hgg⟩ := (hG.mem_gaugeGroup_iff g).1 hg
  obtain ⟨-, -, -, h4, -⟩ := hGD X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  obtain ⟨hA, hΦ⟩ := h4 g' g hg' hgg u
  have hD := (hWD X 𝒜 r s V P hP B 𝒟 p.shift hp.1 𝒮.configScale σ hG.configScale_isEquivalentToCoordinateNorm cσ (p.word i) (hp.2.1 i) (F i) (hF i) t u).2
    g' (𝒮.gaugeAction t g u) hg' hA hΦ
  rw [eU i, eUF i]
  refine ⟨smoothSections_ext hM hPv fun a x hx => ?_, smoothSections_ext hM hY fun a x hx => ?_⟩
  · rw [hprP _ a x hx, hT.positiveAction_apply g _ a x hx, hprP _ a x hx, hD a x hx, hgg a x hx]
    unfold QuaternionicRepresentation.gaugeToFibreAlgebra
    rw [(hmk _ _ _ _).2.2.1]
    simp [QuaternionicRepresentation.positiveGaugeAction, orthogonalSumMk, orthogonalSumFst]
  · rw [hprY _ a x hx, hG.equationRep_apply g _ a x hx, hprY _ a x hx, hD a x hx, hgg a x hx]
    unfold QuaternionicRepresentation.gaugeToFibreAlgebra
    simp only [FibreAlgebra.actOnEquation]
    rw [(hmk _ _ _ _).2.1, (hmk _ _ _ _).2.2.2]
    simp [QuaternionicRepresentation.positiveGaugeAction, orthogonalSumMk, orthogonalSumProd, orthogonalSumSnd]

theorem thickeningOperator_equivariant (hM : LocalOperatorsExist) (hW : FibreAlgebraOperationsContinuousLinear) (hGD : GeometricSystemCorrespondence) (hTC : ConnectionTransitionCovariance) (hTE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary)
    (hG : 𝒟.IsGeometric 𝒮) (hT : 𝒟.IsGeometricThickening p Θ) (hPv : B.positiveActionCocycle.IsOrthogonalCocycle) :
    ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ψ, Θ.operator.eval t (𝒮.gaugeAction t g u) (Θ.sectionRep g ψ) = Θ.targetRep g (Θ.operator.eval t u ψ) := by
  intro t g hg u ψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -⟩ := hW r s V P hP
  obtain ⟨g', hg', hgg⟩ := (hG.mem_gaugeGroup_iff g).1 hg
  obtain ⟨-, -, -, h4, -⟩ := hGD X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  obtain ⟨hA, -⟩ := h4 g' g hg' hgg u
  refine smoothSections_ext hM hPv fun a x hx => ?_
  have happ : ∀ (v : B.configCocycle.smoothSections) (φ : B.negativeActionCocycle.smoothSections), (Θ.operator.eval t v φ).1 a x =
      P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t v.1).potential a) (φ.1 a) x := by
    intro v φ
    show (Θ.operator.baseOperator t φ + Θ.operator.coupling v φ).1 a x = _
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, hT.baseOperator_apply t φ a x hx, hT.coupling_apply v φ a x hx]
    show _ = P.chiralOperatorAdjoint _ (fun y => 𝒟.referencePotential t a y + (v.1 a y).fst) _ x
    rw [chiralOperatorAdjoint_add_potential, sub_eq_add_neg]
  rw [happ, hT.positiveAction_apply g _ a x hx, happ, hgg a x hx]
  obtain ⟨htr, htA⟩ := hTC.gaugeTransform_isTransition ((𝒟.metric t).frame_isSmoothOn a) (hg'.smooth a) (hg'.mem_unitary a)
  have hA' : ContDiffOn ℝ ∞ ((𝒟.configuration t u.1).potential a) (𝒜.chartTarget a) :=
    ((𝒟.isConnection_referencePotential t).smooth a).add ((orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn (u.2.1.1 a))
  have hAA : ∀ y ∈ 𝒜.chartTarget a, (𝒟.configuration t (𝒮.gaugeAction t g u).1).potential a y =
      transitionPotential ((𝒟.metric t).frame a) id (fun y => ((1 : ℍ), (1 : ℍ), g' a y)) ((𝒟.configuration t u.1).potential a) y :=
    fun y hy => by rw [htA]; exact hA a hy
  have hΦ : ∀ y ∈ 𝒜.chartTarget a, (Θ.sectionRep g ψ).1 a y =
      P.negativeAction (((1 : ℍ), (1 : ℍ), g' a y) : SpinGaugeMonoid r s) (ψ.1 a (id y)) := fun y hy => by
    rw [hT.negativeAction_apply g ψ a y hy, hgg a y hy, negativeAction_gauge_eq_groupAction P hP]
    unfold QuaternionicRepresentation.gaugeToFibreAlgebra
    rw [(hmk _ _ _ _).2.2.2]
    rfl
  have h5 := (hTE.chiralOperator_transition hP htr hA' (ψ.2.1.1 a) hAA).2 hΦ x hx
  rw [h5, positiveAction_gauge_eq_groupAction P hP]
  unfold QuaternionicRepresentation.gaugeToFibreAlgebra
  rw [(hmk _ _ _ _).2.2.1]
  rfl
end

end ChiralAdjointCoefficients
end MonopoleEquations
