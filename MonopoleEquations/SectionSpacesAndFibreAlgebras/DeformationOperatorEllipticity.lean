import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SectionIntegralCongr
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem integral_congr [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : 𝒜.EqOnTargets f g) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral FiniteAtlas.globalize
  congr 1
  funext p
  exact h (𝒜.chartIndex p) ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)

theorem smoothSections_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u v : κ.smoothSections} (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem sectionInner_congr [MeasurableSpace X] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {u u' v v' : 𝒜.LocalFamily W}
    (hu : 𝒜.EqOnTargets u u') (hv : 𝒜.EqOnTargets v v') : M.l2Inner u v = M.l2Inner u' v' := by
  unfold CompatibleMetric.l2Inner
  exact integral_congr _ fun a x hx => by simp only [hu a hx, hv a hx]

end SectionIntegralCongr
open SectionIntegralCongr

theorem deformationOperatorsAdjointHypoelliptic [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic]
    [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] : DeformationOperatorsAdjointHypoelliptic := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 Dp Dm hD t
  have hGl : DeformationOperatorGlobalProperties := Fact.out
  have hAl : DeformationOperatorLocalCalculus := Fact.out
  have hGr : ExistsResolventOnSections := Fact.out
  have hCo : ExistsCoordinateScale := Fact.out
  have hellip : FirstOrderSymmetricIsElliptic := Fact.out
  have hEH : EllipticRangeKernelDecomposition := Fact.out
  have hHS : HypoellipticConsequences := Fact.out
  obtain ⟨hWp, hnegOrth, -, -, -, -, -, -, hop⟩ := hGl r s V X P 𝒜 B (𝒟.metric t) hP
  obtain ⟨-, -, -, -, hadjA⟩ := hop (𝒟.referencePotential t) (𝒟.isConnection_referencePotential t)
  have hcp : ∀ α u χ, ⟪P.deformationOperatorPerturbation α u, χ⟫ = ⟪u, P.adjointOperatorPerturbation α χ⟫ :=
    (hAl r s V P (fun _ => 0) hP).2.2.2.2.2.1
  have hcfg : (𝒟.configuration t (0 : B.configCocycle.smoothSections).1).potential = 𝒟.referencePotential t := by
    funext a x
    simp [DeformationPath.configuration]
  have hcfg' : (𝒟.configuration t 0).potential = 𝒟.referencePotential t := by
    funext a x
    simp [DeformationPath.configuration]
  have hd0p : ∀ v, 𝒜.EqOnTargets (Dp.baseOperator t v).1 ((𝒟.metric t).localDeformationOperator (𝒟.referencePotential t) v.1) := by
    intro v
    have h := hD.eval_positive_eqOn t 0 v
    simpa [AffineFirstOrderOperator.eval, hcfg, hcfg'] using h
  have hd0m : ∀ w, 𝒜.EqOnTargets (Dm.baseOperator t w).1 ((𝒟.metric t).localDeformationAdjoint (𝒟.referencePotential t) w.1) := by
    intro w
    have h := hD.eval_negative_eqOn t 0 w
    simpa [AffineFirstOrderOperator.eval, hcfg, hcfg'] using h
  have adj0 : ∀ v w, (𝒟.metric t).l2Inner (Dp.baseOperator t v).1 w.1 = (𝒟.metric t).l2Inner v.1 (Dm.baseOperator t w).1 := by
    intro v w
    rw [sectionInner_congr _ (hd0p v) (fun _ _ _ => rfl), hadjA v.1 w.1 v.2.1 w.2.1,
      sectionInner_congr _ (fun _ _ _ => rfl) (fun a x hx => (hd0m w a hx).symm)]
  have adjβ : ∀ u v w, (𝒟.metric t).l2Inner (Dp.coupling u v).1 w.1 = (𝒟.metric t).l2Inner v.1 (Dm.coupling u w).1 := by
    intro u v w
    unfold CompatibleMetric.l2Inner
    refine integral_congr _ fun a x hx => ?_
    simp only [hD.coupling_positive_apply u v a x hx, hD.coupling_negative_apply u w a x hx]
    exact hcp _ _ _
  obtain ⟨σ0, hc0, hl0⟩ := (hCo X 𝒜 _ B.positiveFieldCocycle hWp).1 (𝒟.metric t).frameGeometry
  obtain ⟨σ1, hc1, hl1⟩ := (hCo X 𝒜 _ B.negativeFieldCocycle hnegOrth).1 (𝒟.metric t).frameGeometry
  refine ⟨fun u v w => ?_, fun σ σ' hσ hσ' => ?_⟩
  · have e1 : (𝒟.metric t).l2Inner (Dp.eval t u v).1 w.1 = σ1.innerForm 0 (Dp.eval t u v) w := (hl1 _ _).symm
    have e2 : (𝒟.metric t).l2Inner v.1 (Dm.eval t u w).1 = σ0.innerForm 0 v (Dm.eval t u w) := (hl0 _ _).symm
    rw [e1, e2]
    simp only [AffineFirstOrderOperator.eval, LinearMap.add_apply, map_add, LinearMap.add_apply]
    rw [hl1, hl1, hl0, hl0]
    exact congrArg₂ (· + ·) (adj0 v w) (adjβ u v w)
  · obtain ⟨Dp', Dm', T, hops, hdp, hdm, -⟩ := hGr r s V X P 𝒜 B (𝒟.metric t) hP 1 (𝒟.referencePotential t) one_pos (𝒟.isConnection_referencePotential t)
    have eP : Dp' = Dp.baseOperator t :=
      LinearMap.ext fun v => smoothSections_ext fun a x hx => (hops.deformation_eqOn v a hx).trans (hd0p v a hx).symm
    have eM : Dm' = Dm.baseOperator t :=
      LinearMap.ext fun v => smoothSections_ext fun a x hx => (hops.adjoint_eqOn v a hx).trans (hd0m v a hx).symm
    subst eP eM
    have adjσ : ∀ v w, σ1.innerForm 0 ((Dp.baseOperator t) v) w = σ0.innerForm 0 v ((Dm.baseOperator t) w) := by
      intro v w
      rw [hl1, hl0]
      exact adj0 v w
    have adjσ' : ∀ w v, σ0.innerForm 0 ((Dm.baseOperator t) w) v = σ1.innerForm 0 w ((Dp.baseOperator t) v) := by
      intro w v
      rw [σ0.inner_symm, ← adjσ, σ1.inner_symm]
    obtain ⟨g0, g1, ell, -⟩ := hellip X 𝒜 _ B.positiveFieldCocycle hWp _ B.negativeFieldCocycle hnegOrth (𝒟.metric t).frameGeometry σ0 σ1 hc0 hc1 hl0 hl1
      (Dp.baseOperator t) (Dm.baseOperator t) hdp hdm adjσ
    obtain ⟨-, -, ell', -⟩ := hellip X 𝒜 _ B.negativeFieldCocycle hnegOrth _ B.positiveFieldCocycle hWp (𝒟.metric t).frameGeometry σ1 σ0 hc1 hc0 hl1 hl0
      (Dm.baseOperator t) (Dp.baseOperator t) hdm hdp adjσ'
    obtain ⟨hy, -, -, ind⟩ := hEH _ σ0 _ σ1 (Dp.baseOperator t) (Dm.baseOperator t) g0 g1 ell
    obtain ⟨hy', -, -, ind'⟩ := hEH _ σ1 _ σ0 (Dm.baseOperator t) (Dp.baseOperator t) g1 g0 ell'
    have q0 := (hCo X 𝒜 _ B.positiveFieldCocycle hWp).2 σ0 σ hc0 hσ
    have q1 := (hCo X 𝒜 _ B.negativeFieldCocycle hnegOrth).2 σ1 σ' hc1 hσ'
    refine ⟨((hHS _ σ0 _ σ1 1 (Dp.baseOperator t) g0 g1 hy).2.2.2.2.2.2 σ σ' q0 q1).2.2,
      ((hHS _ σ1 _ σ0 1 (Dm.baseOperator t) g1 g0 hy').2.2.2.2.2.2 σ' σ q1 q0).2.2, ?_⟩
    rw [ind, ind']
    ring

instance instFactDeformationOperatorElliptic
    [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticRangeKernelDecomposition]
    [Fact HypoellipticConsequences] : Fact DeformationOperatorsAdjointHypoelliptic := ⟨deformationOperatorsAdjointHypoelliptic⟩

end MonopoleEquations
