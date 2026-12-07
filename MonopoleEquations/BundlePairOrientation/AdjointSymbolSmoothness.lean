import MonopoleEquations.BundlePairOrientation.FirstOrderOperatorGluing
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorConstruction

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isOpen_chartTarget [Fact AtlasPropertiesHold] (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) :=
  ((@Fact.out AtlasPropertiesHold _) 𝒜).isOpen_chartTarget a

include G in
theorem adjointRealCLM_intertwines_of_intertwines [Fact HasSmoothSectionCalculus] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (M N : W →L[ℝ] W')
    (h : M ∘L κ a b x = κ' a b x ∘L N) : adjointRealCLM M ∘L κ' a b x = κ a b x ∘L adjointRealCLM N := by
  have hA := (@Fact.out HasSmoothSectionCalculus _) G κ κ'
  have hA' := (@Fact.out HasSmoothSectionCalculus _) G κ' κ
  exact adjoint_comp_eq_comp_adjoint_of_comp_eq (Ti := κ b a (𝒜.transition a b x)) (hA.inner_apply_apply_eq hκ a b x hx) (hA'.inner_apply_apply_eq hκ' a b x hx)
    (fun t => by rw [← ContinuousLinearMap.mul_apply, (hA.apply_mul_apply_transition_eq_one hκ a b x hx).1]; rfl) M N h

theorem isConstantBundleMap_adjointRealCLM_principalSymbol [Fact HasSmoothSectionCalculus] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {γ : Fin 4 → W →L[ℝ] W'} (hom : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) :
    κ'.IsConstantBundleMap (κ.cotangentTensor G) (adjointRealCLM (principalSymbol γ)) := by
  intro a b x hx
  have hT : (κ.cotangentTensor G).IsOrthogonalCocycle := ((@Fact.out HasSmoothSectionCalculus _) G κ κ).cotangentTensor_isOrthogonalCocycle hκ
  exact (adjointRealCLM_intertwines_of_intertwines G hT hκ' hx (principalSymbol γ) (principalSymbol γ) (hom a b x hx).symm).symm

include G in
theorem exists_smoothSections_apply_eq [MeasurableSpace X] [BorelSpace X] [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties]
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (b : Fin 𝒜.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget b) (v : W) :
    ∃ u : κ.smoothSections, u.1 b y = v := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_chartTarget b) y hy
  let φ : ContDiffBump y := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : Metric.closedBall y (r / 2) ⊆ 𝒜.chartTarget b :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨h1, -, -⟩ := (@Fact.out ExtensionByZeroProperties _) X 𝒜 W κ hκ b (Metric.closedBall y (r / 2))
    (isCompact_closedBall y _) hsub
  have hf : ContDiff ℝ ∞ (fun z => φ z • v) := φ.contDiff.smul contDiff_const
  have hts : tsupport (fun z => φ z • v) ⊆ Metric.closedBall y (r / 2) :=
    (tsupport_smul_subset_left _ _).trans φ.tsupport_eq.subset
  obtain ⟨hm, hv⟩ := h1 _ hf hts
  refine ⟨⟨_, hm⟩, ?_⟩
  show κ.extendByZero b (fun z => φ z • v) b y = v
  rw [hv y hy]
  show φ y • v = v
  rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), one_smul]

theorem sub_orderZeroPart_comp_cocycle_eq [MeasurableSpace X] [BorelSpace X] [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] [Fact HasMetricConnectionCalculus]
    {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : κ.IsMetricConnection G Γ)
    {γ : Fin 4 → W →L[ℝ] W'} (hom : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    {B : 𝒜.LocalFamily (W →L[ℝ] W')}
    (hP : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = ∑ i, γ i ((G.frame a).directionalDeriv i (u.1 a) x) + B a x (u.1 a x)) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B a x - orderZeroPart Γ γ a x) ∘L κ a b x =
      κ' a b x ∘L (B b (𝒜.transition a b x) - orderZeroPart Γ γ b (𝒜.transition a b x)) := by
  intro a b x hx
  have hchart := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hy : 𝒜.transition a b x ∈ 𝒜.chartTarget b := hchart.overlap_subset b a (hchart.transition_mem_overlap a b x hx)
  have hxa : x ∈ 𝒜.chartTarget a := hchart.overlap_subset a b hx
  have hC := ((@Fact.out HasMetricConnectionCalculus _) G).2.2 κ Γ κ' (fun _ => 0) hκ hΓ
  ext1 v
  obtain ⟨u, hu⟩ := exists_smoothSections_apply_eq G hκ b hy v
  have key : ∀ c, ∀ z ∈ 𝒜.chartTarget c, (B c z - orderZeroPart Γ γ c z) (u.1 c z) =
      (P u).1 c z - covariantFirstOrderOperator (G.frame c) (Γ c) γ (u.1 c) z := by
    intro c z hz
    rw [hP u c z hz, firstOrderOperator_eq_sum_directionalDeriv_add]
    simp only [ContinuousLinearMap.sub_apply, orderZeroPart]
    abel
  have hsu : u.1 a x = κ a b x (u.1 b (𝒜.transition a b x)) := u.2.1.2 a b x hx
  have hsP : (P u).1 a x = κ' a b x ((P u).1 b (𝒜.transition a b x)) := (P u).2.1.2 a b x hx
  have hsD : covariantFirstOrderOperator (G.frame a) (Γ a) γ (u.1 a) x =
      κ' a b x (covariantFirstOrderOperator (G.frame b) (Γ b) γ (u.1 b) (𝒜.transition a b x)) := (hC.isSmoothSection_firstOrderOperator hom u.2.1).2 a b x hx
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hu, ← hsu, key a x hxa, key b _ hy, hsP, hsD, map_sub]

include G in
theorem isSmoothSection_adjointRealCLM_apply [Fact HasSmoothSectionCalculus] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {D : 𝒜.LocalFamily (W →L[ℝ] W')} (hD : 𝒜.IsSmooth D)
    (hc : ∀ a b, ∀ x ∈ 𝒜.overlap a b, D a x ∘L κ a b x = κ' a b x ∘L D b (𝒜.transition a b x))
    (v : κ'.smoothSections) : κ.IsSmoothSection fun a x => adjointRealCLM (D a x) (v.1 a x) := by
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · exact (adjointRealCLM.contDiff.comp_contDiffOn (hD a)).clm_apply (v.2.1.1 a)
  · have h := adjointRealCLM_intertwines_of_intertwines G hκ hκ' hx _ _ (hc a b x hx)
    have h2 := congrArg (fun F => F (v.1 b (𝒜.transition a b x))) h
    simp only [ContinuousLinearMap.comp_apply] at h2
    show adjointRealCLM (D a x) (v.1 a x) = κ a b x (adjointRealCLM (D b (𝒜.transition a b x)) (v.1 b (𝒜.transition a b x)))
    rw [v.2.1.2 a b x hx, h2]
end

end FirstOrderOperatorConstruction
end MonopoleEquations
