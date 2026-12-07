import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FoldChartGluing

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_continuousLinearMap_adjoint (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] :
    ∃ adj : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W), ∀ Z v w, ⟪Z v, w⟫ = ⟪v, adj Z w⟫ := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun Z => LinearMap.toContinuousLinearMap (LinearMap.adjoint Z.toLinearMap)
      map_add' := fun Z Z' => by ext w; simp
      map_smul' := fun c Z => by ext w; simp }, fun Z v w => ?_⟩
  simp [LinearMap.adjoint_inner_right]
end

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def IntertwinesCocycles (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (Z : 𝒜.LocalFamily (W →L[ℝ] W')) : Prop :=
  ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, Z a x (κ a b x v) = κ' a b x (Z b (𝒜.transition a b x) v)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem IntertwinesCocycles.isSmoothSection_map {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {Z : 𝒜.LocalFamily (W →L[ℝ] W')} (h : IntertwinesCocycles κ κ' Z)
    (hZ : 𝒜.IsSmooth Z) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) : κ'.IsSmoothSection fun a x => Z a x (u a x) :=
  ⟨fun a => (hZ a).clm_apply (hu.1 a), fun a b x hx => by
    show Z a x (u a x) = κ' a b x (Z b _ (u b _))
    rw [hu.2 a b x hx, h a b x hx]⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem IntertwinesCocycles.adjoint [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {Z : 𝒜.LocalFamily (W →L[ℝ] W')} {Zs : 𝒜.LocalFamily (W' →L[ℝ] W)} (h : IntertwinesCocycles κ κ' Z)
    (hs : ∀ a x v w, ⟪Z a x v, w⟫ = ⟪v, Zs a x w⟫) : IntertwinesCocycles κ' κ Zs := by
  intro a b x hx w
  have A := (Fact.out (p := HasSmoothSectionCalculus)) G κ κ'
  have A' := (Fact.out (p := HasSmoothSectionCalculus)) G κ' κ
  refine ext_inner_left ℝ fun v => ?_
  have hv : v = κ a b x (κ b a (𝒜.transition a b x) v) := by
    have := congrArg (fun L : W →L[ℝ] W => L v) (A.apply_mul_apply_transition_eq_one hκ a b x hx).1
    exact this.symm
  rw [hv, ← hs, h a b x hx, A'.inner_apply_apply_eq hκ' a b x hx, A.inner_apply_apply_eq hκ a b x hx, hs]

theorem exists_isAnticommutingSymbolOp_eq_firstOrderOperator_add [Fact LocalOperatorsExist] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : κ.IsMetricConnection G Γ)
    {γ : Fin 4 → W →L[ℝ] W'} (hγ : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ))
    (cl : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0)
    {Z : 𝒜.LocalFamily (W →L[ℝ] W')} (hZ : 𝒜.IsSmooth Z) (hE : IntertwinesCocycles κ κ' Z) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, IsAnticommutingSymbolOp G T ∧ ∀ v a, ∀ x ∈ 𝒜.chartTarget a,
      (T v).1 a x = covariantFirstOrderOperator (G.frame a) (Γ a) γ (v.1 a) x + Z a x (v.1 a x) := by
  have A' := (Fact.out (p := HasSmoothSectionCalculus)) G κ' κ
  have C := ((Fact.out (p := HasMetricConnectionCalculus)) G).2.2 κ Γ κ' (fun _ => 0) hκ hΓ
  obtain ⟨T, hT⟩ := ((Fact.out (p := LocalOperatorsExist)) X 𝒜 W κ hκ W' κ' hκ').2.2.1
    (fun u a x => covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) x + Z a x (u a x))
    (fun u => A'.isSmoothSection_add (C.isSmoothSection_firstOrderOperator hγ u.2.1) (hE.isSmoothSection_map hZ u.2.1))
    (fun u v a x hx => by
      have hu := (G.frame_isSmoothOn a).differentiableAt (u.2.1.1 a) hx
      have hv := (G.frame_isSmoothOn a).differentiableAt (v.2.1.1 a) hx
      have h1 : ∀ i, covariantDerivAlong (G.frame a) (Γ a) i ((u + v).1 a) x =
          covariantDerivAlong (G.frame a) (Γ a) i (u.1 a) x + covariantDerivAlong (G.frame a) (Γ a) i (v.1 a) x := fun i => covariantDerivAlong_add hu hv i
      have h2 : (u + v).1 a x = u.1 a x + v.1 a x := rfl
      simp only [covariantFirstOrderOperator, Pi.add_apply, h1, h2, map_add, Finset.sum_add_distrib]
      abel)
    (fun c u a x hx => by
      have h1 : ∀ i, covariantDerivAlong (G.frame a) (Γ a) i ((c • u).1 a) x =
          c • covariantDerivAlong (G.frame a) (Γ a) i (u.1 a) x := fun i => covariantDerivAlong_const_smul c i
      have h2 : (c • u).1 a x = c • u.1 a x := rfl
      simp only [covariantFirstOrderOperator, Pi.smul_apply, h1, h2, map_smul, smul_add, Finset.smul_sum])
  refine ⟨T, ⟨γ, fun a x => ∑ i, γ i ∘L Γ a x i + Z a x, fun a => ?_, cl, fun u a x hx => ?_⟩,
    fun v a x hx => hT v a hx⟩
  · exact (ContDiffOn.sum fun i _ =>
      contDiffOn_const.clm_comp (contDiffOn_coeff (hΓ.isMetricOn a).contDiffOn i)).add (hZ a)
  · rw [hT u a hx]
    simp only [covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib, add_apply,
      sum_apply, ContinuousLinearMap.comp_apply]
    abel

theorem exists_isAnticommutingSymbolOp_and_formalAdjoint [Fact LocalOperatorsExist] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegrationByPartsIdentities] [Fact IntegralPropertiesHold]
    (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : κ.IsMetricConnection G Γ)
    {Γ' : Fin 𝒜.numCharts → Connection W'} (hΓ' : κ'.IsMetricConnection G Γ')
    {γ : Fin 4 → W →L[ℝ] W'} {γs : Fin 4 → W' →L[ℝ] W} (hγ : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ))
    (dt : ∀ a, HasParallelAnticommutingSymbol (G.frame a) (𝒜.chartTarget a) (Γ a) (Γ' a) γ γs)
    (adj : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫)
    (c1 : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0)
    (c2 : ∀ i j w, γ i (γs j w) + γ j (γs i w) = if i = j then (2 : ℝ) • w else 0)
    {Z : 𝒜.LocalFamily (W →L[ℝ] W')} (hZ : 𝒜.IsSmooth Z) (hE : IntertwinesCocycles κ κ' Z) :
    ∃ (T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ts : κ'.smoothSections →ₗ[ℝ] κ.smoothSections) (Zs : 𝒜.LocalFamily (W' →L[ℝ] W)),
      IsAnticommutingSymbolOp G T ∧ IsAnticommutingSymbolOp G Ts ∧
      (∀ v w, G.integral (fun a x => ⟪(T v).1 a x, w.1 a x⟫) = G.integral fun a x => ⟪v.1 a x, (Ts w).1 a x⟫) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (T v).1 a x = covariantFirstOrderOperator (G.frame a) (Γ a) γ (v.1 a) x + Z a x (v.1 a x)) ∧
      (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (Ts w).1 a x = -covariantFirstOrderOperator (G.frame a) (Γ' a) γs (w.1 a) x + Zs a x (w.1 a x)) ∧
      ∀ a x v w, ⟪Z a x v, w⟫ = ⟪v, Zs a x w⟫ := by
  obtain ⟨ad, had⟩ := exists_continuousLinearMap_adjoint W W'
  have A := (Fact.out (p := HasSmoothSectionCalculus)) G κ κ'
  have A' := (Fact.out (p := HasSmoothSectionCalculus)) G κ' κ
  have C := ((Fact.out (p := HasMetricConnectionCalculus)) G).2.2 κ Γ κ' Γ' hκ hΓ
  have C' := ((Fact.out (p := HasMetricConnectionCalculus)) G).2.2 κ' Γ' κ Γ hκ' hΓ'
  have M := (Fact.out (p := IntegralPropertiesHold)) G
  have hγs : (κ'.cotangentTensor G).IsConstantBundleMap κ (principalSymbol γs) := C.hom_principalSymbol_adjoint hκ' adj hγ
  have hsy : principalSymbol (fun i => -γs i) = -principalSymbol γs := by ext w; simp
  have hZs : 𝒜.IsSmooth fun a x => ad (Z a x) := fun a => ad.contDiff.comp_contDiffOn (hZ a)
  have hEs : IntertwinesCocycles κ' κ fun a x => ad (Z a x) := hE.adjoint G hκ hκ' fun a x v w => had _ v w
  obtain ⟨T, hT, eT⟩ := exists_isAnticommutingSymbolOp_eq_firstOrderOperator_add G hκ hκ' hΓ hγ (fun i j v w => by
    rw [adj, adj, ← inner_add_right, c1]; split_ifs <;> simp [inner_smul_right]) hZ hE
  obtain ⟨Ts, hTs, eTs⟩ := exists_isAnticommutingSymbolOp_eq_firstOrderOperator_add G hκ' hκ hΓ' (γ := fun i => -γs i)
    (fun a b x hx => by
      rw [hsy, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, hγs a b x hx])
    (fun i j v w => by
      simp only [neg_apply, inner_neg_neg]
      rw [← adj, ← adj, ← inner_add_left, c2]
      by_cases h : i = j
      · subst h; simp [inner_smul_left]
      · simp [h, Ne.symm h]) hZs hEs
  have eTs' : ∀ w a, ∀ x ∈ 𝒜.chartTarget a,
      (Ts w).1 a x = -covariantFirstOrderOperator (G.frame a) (Γ' a) γs (w.1 a) x + ad (Z a x) (w.1 a x) := fun w a x hx => by
    rw [eTs w a x hx]; simp [covariantFirstOrderOperator]
  refine ⟨T, Ts, fun a x => ad (Z a x), hT, hTs, fun v w => ?_, eT, eTs', fun a x v w => had _ v w⟩
  have ib := ((Fact.out (p := IntegrationByPartsIdentities)) G κ Γ hκ hΓ).2.2 κ' Γ' γ γs hκ' hΓ' hγ dt v.1 w.1 v.2.1 w.2.1
  have f1 := (A'.isSmooth_inner hκ' (C.isSmoothSection_firstOrderOperator hγ v.2.1) w.2.1).1
  have f2 := (A'.isSmooth_inner hκ' (hE.isSmoothSection_map hZ v.2.1) w.2.1).1
  have f3 := (A.isSmooth_inner hκ v.2.1 (C'.isSmoothSection_firstOrderOperator hγs w.2.1)).1
  rw [M.integral_congr (g := fun a x => ⟪covariantFirstOrderOperator (G.frame a) (Γ a) γ (v.1 a) x, w.1 a x⟫ +
      ⟪Z a x (v.1 a x), w.1 a x⟫) (fun a x hx => by simp only [eT v a x hx, inner_add_left]),
    M.integral_congr (f := fun a x => ⟪v.1 a x, (Ts w).1 a x⟫) (g := fun a x => ⟪Z a x (v.1 a x), w.1 a x⟫ -
      ⟪v.1 a x, covariantFirstOrderOperator (G.frame a) (Γ' a) γs (w.1 a) x⟫) (fun a x hx => by
        simp only [eTs' w a x hx, inner_add_right, inner_neg_right, had]; ring),
    M.integral_add f1 f2, M.integral_sub f2 f3, ib]
  ring

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem isConstantBundleMap_orthogonalSum {W₂ W₂' : Type} [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    [NormedAddCommGroup W₂'] [InnerProductSpace ℝ W₂'] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    {κ₂ : TransitionCocycle 𝒜 W₂} {κ₂' : TransitionCocycle 𝒜 W₂'} {γ : Fin 4 → W →L[ℝ] W'} {γ₂ : Fin 4 → W₂ →L[ℝ] W₂'}
    (h : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) (h₂ : (κ₂.cotangentTensor G).IsConstantBundleMap κ₂' (principalSymbol γ₂)) :
    ((κ.orthogonalSum κ₂).cotangentTensor G).IsConstantBundleMap (κ'.orthogonalSum κ₂')
      (principalSymbol fun i => orthogonalSumProd (γ i ∘L orthogonalSumFst W W₂) (γ₂ i ∘L orthogonalSumSnd W W₂)) := by
  intro a b x hx
  ext w : 1
  have e1 := congrArg (fun L => L (pullbackTensorMap 1 (orthogonalSumFst W W₂) w)) (h a b x hx)
  have e2 := congrArg (fun L => L (pullbackTensorMap 1 (orthogonalSumSnd W W₂) w)) (h₂ a b x hx)
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, TransitionCocycle.cotangentTensor] at e1 e2
  simp only [cotangentTensorMap_one_apply] at e1 e2
  simp only [cotangentTensorMap_apply, cotangentTensorMap_one_apply] at e1 e2
  have p1 : ∀ z z' : OrthogonalSum W' W₂', orthogonalSumFst _ _ z = orthogonalSumFst _ _ z' → orthogonalSumSnd _ _ z = orthogonalSumSnd _ _ z' → z = z' :=
    fun z z' h1 h2 => WithLp.ofLp_injective 2 (Prod.ext h1 h2)
  apply p1
  · simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, TransitionCocycle.cotangentTensor, TransitionCocycle.orthogonalSum, cotangentTensorMap_apply, map_sum,
      map_smul] at e1 ⊢
    simpa using e1
  · simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, TransitionCocycle.cotangentTensor, TransitionCocycle.orthogonalSum, cotangentTensorMap_apply, map_sum,
      map_smul] at e2 ⊢
    simpa using e2

end FoldChartGluing
end MonopoleEquations
