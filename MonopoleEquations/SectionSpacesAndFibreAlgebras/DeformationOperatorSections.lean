import MonopoleEquations.SectionSpacesAndFibreAlgebras.CommutatorConnection
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SpinGaugeOperatorTuple

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}
theorem exists_sectionMap_firstOrderOperator [Fact LocalOperatorsExist] (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (Γ : Fin 𝒜.numCharts → Connection W)
    (γ : Fin 4 → W →L[ℝ] W') (f : 𝒜.LocalFamily W → 𝒜.LocalFamily W') (hs : ∀ u : κ.smoothSections, κ'.IsSmoothSection (f u.1))
    (hf : ∀ (u : κ.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a, f u.1 a x = covariantFirstOrderOperator (G.frame a) (Γ a) γ (u.1 a) x) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = f u.1 a x := by
  refine ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ').2.2.1 f hs (fun u v a x hx => ?_) fun c u a x hx => ?_
  · change f (u + v).1 a x = f u.1 a x + f v.1 a x
    rw [hf _ a x hx, hf _ a x hx, hf _ a x hx, covariantFirstOrderOperator, covariantFirstOrderOperator, covariantFirstOrderOperator, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, ← covariantDerivAlong_add ((G.frame_isSmoothOn a).differentiableAt (u.2.1.1 a) hx) ((G.frame_isSmoothOn a).differentiableAt (v.2.1.1 a) hx)]
    rfl
  · change f (c • u).1 a x = c • f u.1 a x
    rw [hf _ a x hx, hf _ a x hx, covariantFirstOrderOperator, covariantFirstOrderOperator, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, ← covariantDerivAlong_const_smul]
    rfl
theorem exists_sectionMap_of_equivariant_linear [Fact LocalOperatorsExist] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {f : W → W'}
    (hL : ∃ L : W →L[ℝ] W', ∀ w, L w = f w)
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, κ' a b x (f v) = f (κ a b x v)) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = f (u.1 a x) := by
  obtain ⟨L, hL⟩ := hL
  obtain rfl : ⇑L = f := funext hL
  exact ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ').2.2.2.1 L fun a b x hx =>
    ContinuousLinearMap.ext (h a b x hx)
theorem exists_sectionBilinMap_of_equivariant_bilinear [Fact LocalOperatorsExist] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle) {f : W → W' → W''}
    (hL : ∃ L : W →L[ℝ] W' →L[ℝ] W'', ∀ v w, L v w = f v w)
    (h : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, f (κ a b x v) (κ' a b x w) = κ'' a b x (f v w)) :
    ∃ Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, ∀ u v a, ∀ x ∈ 𝒜.chartTarget a,
      (Q u v).1 a x = f (u.1 a x) (v.1 a x) := by
  obtain ⟨L, hL⟩ := hL
  obtain rfl : (fun v w => L v w) = f := funext fun v => funext (hL v)
  exact ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ').2.2.2.2 _ _ hκ'' L h
theorem exists_section_of_isSmoothSection [Fact LocalOperatorsExist] (hκ : κ.IsOrthogonalCocycle) {f : 𝒜.LocalFamily W} (hf : κ.IsSmoothSection f) :
    ∃ u : κ.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = f a x :=
  ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hκ).2.1 f hf
omit [MeasurableSpace X] [BorelSpace X] in
theorem isSmoothSection_components_of_orthogonalSum [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {u : 𝒜.LocalFamily (OrthogonalSum (OrthogonalSum W W') W'')}
    (hu : ((κ.orthogonalSum κ').orthogonalSum κ'').IsSmoothSection u) : κ.IsSmoothSection (fun a x => (u a x).fst.fst) ∧
    (κ'.orthogonalSum κ'').IsSmoothSection fun a x => WithLp.toLp 2 ((u a x).fst.snd, (u a x).snd) := by
  have h : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have h1 := (h G _ _).isSmoothSection_map (h G (κ.orthogonalSum κ') κ'').hom_orthogonalSumFst hu
  exact ⟨(h G _ _).isSmoothSection_map (h G κ κ').hom_orthogonalSumFst h1, (h G κ' κ'').isSmoothSection_pair ((h G _ _).isSmoothSection_map (h G κ κ').hom_orthogonalSumSnd h1)
    ((h G _ _).isSmoothSection_map (h G (κ.orthogonalSum κ') κ'').hom_orthogonalSumSnd hu)⟩
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
omit [FiniteDimensional ℝ V] in
theorem deformationZeroOrderPart_zero (t : GaugeFactor r s → ℝ) (u : ConfigurationFibre r s V) : P.zerothOrderDeformation t 0 u = 0 := by
  refine orthogonalSum_ext (orthogonalSum_ext ?_ ?_) ?_
  · change -P.infinitesimalActionDual 0 u.snd = 0
    ext α; simp [QuaternionicRepresentation.infinitesimalActionDual]
  · change -(2 : ℝ) • P.scaledMomentMap t 0 u.snd = 0
    ext a α; simp [QuaternionicRepresentation.scaledMomentMap]
  · change ∑ i, P.symbol i (P.infinitesimalAction (u.fst i) 0) = 0
    simp

def configurationSymbol (P : QuaternionicRepresentation r s V) (i : Fin 4) : ConfigurationFibre r s V →L[ℝ] OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V :=
  orthogonalSumProd (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst _ _) (P.symbol i ∘L orthogonalSumSnd _ _)
omit [FiniteDimensional ℝ V] in
theorem deformationOperator_zero_eq_sum [Fact DeformationExpansion] (t : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) {u : RealFourSpace → ConfigurationFibre r s V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : P.deformationOperator t e A 0 u x =
      ∑ i, configurationSymbol P i (covariantDerivAlong e (((adjointConnection A).cotangentTensor e).orthogonalSum (P.positiveSpinorConnection e A)) i u x) := by
  rw [(Fact.out : DeformationExpansion).deformationOperator_eq_firstOrderOperator_add t hu, Pi.zero_apply, deformationZeroOrderPart_zero, add_zero]; rfl

theorem exists_sectionMaps_deformationOperator_components [Fact BundleCocyclesOrthogonal] [Fact LocalOperatorsExist] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact DeformationExpansion] (hP : P.IsQuaternionicUnitary)
    (𝒟 : DeformationPath B) (t : ℝ) :
    (∃ T : B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x =
      WithLp.toLp 2 ((𝒟.deformationOperator t u.1 a x).fst.snd, (𝒟.deformationOperator t u.1 a x).snd)) ∧
    ∃ T : B.configCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = (𝒟.deformationOperator t u.1 a x).fst.fst := by
  obtain ⟨vX, vY, vL, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have h := (‹Fact HasSmoothOperations›.out (𝒟.metric t) (𝒟.coupling t) hP :)
  have hc : (𝒟.metric t).IsSmoothConfiguration ⟨𝒟.referencePotential t, 0⟩ :=
    ⟨𝒟.isConnection_referencePotential t, (‹Fact HasSmoothSectionCalculus›.out (𝒟.metric t).frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_zero⟩
  have hs := fun u : B.configCocycle.smoothSections => isSmoothSection_components_of_orthogonalSum (𝒟.metric t).frameGeometry (h.isSmoothSection_deformationOperator hc u.2.1)
  have hd : ∀ (u : B.configCocycle.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a, 𝒟.deformationOperator t u.1 a x = _ := fun u a x hx =>
    deformationOperator_zero_eq_sum (P := P) (𝒟.coupling t) ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (((𝒟.metric t).frame_isSmoothOn a).differentiableAt (u.2.1.1 a) hx)
  constructor
  · refine exists_sectionMap_firstOrderOperator (𝒟.metric t).frameGeometry vX vY
      (fun a => ((adjointConnection (𝒟.referencePotential t a)).cotangentTensor ((𝒟.metric t).frame a)).orthogonalSum (P.positiveSpinorConnection ((𝒟.metric t).frame a) (𝒟.referencePotential t a)))
      (fun i => orthogonalSumProd (orthogonalSumSnd _ _ ∘L orthogonalSumFst _ _) (orthogonalSumSnd _ _) ∘L configurationSymbol P i)
      (fun u a x => WithLp.toLp 2 ((𝒟.deformationOperator t u a x).fst.snd, (𝒟.deformationOperator t u a x).snd))
      (fun u => (hs u).2) fun u a x hx => ?_
    change orthogonalSumProd (orthogonalSumSnd _ _ ∘L orthogonalSumFst _ _) (orthogonalSumSnd _ _) (𝒟.deformationOperator t u.1 a x) = _
    rw [hd u a x hx, map_sum]; rfl
  · refine exists_sectionMap_firstOrderOperator (𝒟.metric t).frameGeometry vX vL
      (fun a => ((adjointConnection (𝒟.referencePotential t a)).cotangentTensor ((𝒟.metric t).frame a)).orthogonalSum (P.positiveSpinorConnection ((𝒟.metric t).frame a) (𝒟.referencePotential t a)))
      (fun i => (orthogonalSumFst _ _ ∘L orthogonalSumFst _ _) ∘L configurationSymbol P i)
      (fun u a x => (𝒟.deformationOperator t u a x).fst.fst)
      (fun u => (hs u).1) fun u a x hx => ?_
    change (orthogonalSumFst _ _ ∘L orthogonalSumFst _ _) (𝒟.deformationOperator t u.1 a x) = _
    rw [hd u a x hx, map_sum]; rfl

theorem exists_section_equationValue [Fact BundleCocyclesOrthogonal] [Fact LocalOperatorsExist] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary)
    (𝒟 : DeformationPath B) (t : ℝ) : ∃ f : B.equationCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f.1 a x =
      WithLp.toLp 2 (selfDualFieldStrength ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x - 𝒟.perturbation t a x, 0) := by
  obtain ⟨-, vY, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have h := (‹Fact HasSmoothOperations›.out (𝒟.metric t) (𝒟.coupling t) hP :)
  have hc := ‹Fact HasSmoothSectionCalculus›.out (𝒟.metric t).frameGeometry (B.selfDualCocycle B.adjointCocycle) B.negativeActionCocycle
  exact exists_section_of_isSmoothSection vY (hc.isSmoothSection_pair (hc.isSmoothSection_sub (h.isSmoothSection_selfDualFieldStrength (𝒟.isConnection_referencePotential t)) (𝒟.isSmoothSection_perturbation t))
    (‹Fact HasSmoothSectionCalculus›.out (𝒟.metric t).frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmoothSection_zero)
end SpinGaugeOperatorTuple
end MonopoleEquations
