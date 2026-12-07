import MonopoleEquations.ConnectionsAndCurvature.WeightedSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FactorwiseMomentMap
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem factorInner_self_nonneg (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f ξ ξ := by
  unfold factorInner
  refine Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w :=
  Finset.sum_nonneg fun a _ => factorInner_self_nonneg f (w a)

theorem factorNormSq_eq_zero {f : GaugeFactor r s} {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)}
    (h : ∀ (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), α.factor = f → w a α = 0) : factorNormSq f w = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun α _ => ?_
  split_ifs with hα
  · rw [h a α hα, mul_zero]
  · rfl

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (b : Fin 3) :
    selfDualTensorMap 1 κ w b = κ (w b) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul, Finset.sum_ite_eq]

def singleFactorElement (f : Fin r) (p : ℍ) : GaugeAmbientAlgebra r s := (Function.update 1 f p, 1)

theorem singleFactorElement_mem_unitary {f : Fin r} {p : ℍ} (hp : ‖p‖ = 1) : singleFactorElement (s := s) f p ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => by simp [singleFactorElement]⟩
  by_cases h : a = f
  · subst h; simp [singleFactorElement, hp]
  · simp [singleFactorElement, h]

theorem sp_component_eq_zero_of_adjointAction_eq {f : Fin r} {ξ : InfinitesimalGaugeAlgebra r s} (h : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), InfinitesimalGaugeAlgebra.adjointAction g ξ = ξ)
    (m : Fin 3) : ξ (.inl (f, m)) = 0 := by
  have e : ∀ (g : GaugeAmbientAlgebra r s) (k : Fin 3), InfinitesimalGaugeAlgebra.adjointAction g ξ = ξ →
      ∑ l, conjImMatrix (g.1 f) k l * ξ (.inl (f, l)) = ξ (.inl (f, k)) :=
    fun g k hg => by rw [← InfinitesimalGaugeAlgebra.adjointAction_inl, hg]
  have hi := h _ (singleFactorElement_mem_unitary (s := s) (f := f) (norm_imaginaryUnits 0))
  have hj := h _ (singleFactorElement_mem_unitary (s := s) (f := f) (norm_imaginaryUnits 1))
  have i1 := e _ 1 hi
  have i2 := e _ 2 hi
  have j0 := e _ 0 hj
  simp [singleFactorElement, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at i1 i2 j0
  fin_cases m <;> simp <;> linarith

theorem comm_infinitesimalAction_of_comm_groupAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (c : V →L[ℝ] V)
    (hact : ∀ g, c * P.groupAction g = P.groupAction g * c) (ξ : InfinitesimalGaugeAlgebra r s) :
    c * P.infinitesimalAction ξ = P.infinitesimalAction ξ * c := by
  have hd : DifferentiableAt ℝ P.groupAction 1 := (hP.contDiff_groupAction.differentiable (by simp)).differentiableAt
  have hD : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) 1 := hd.hasFDerivAt
  let Lc : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.mul ℝ (V →L[ℝ] V) c
  let Rc : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip c
  have h1 : HasFDerivAt (fun g => c * P.groupAction g) (Lc ∘L fderiv ℝ P.groupAction 1) 1 := Lc.hasFDerivAt.comp 1 hD
  have h2 : HasFDerivAt (fun g => P.groupAction g * c) (Rc ∘L fderiv ℝ P.groupAction 1) 1 := Rc.hasFDerivAt.comp 1 hD
  have heq : (fun g => c * P.groupAction g) = fun g => P.groupAction g * c := funext hact
  rw [heq] at h1
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction, Lc, Rc] using this

theorem polarizedMomentMap_proj_eq_proj_proj {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (b : Fin 3)
    (x y : V) : P.polarizedMomentMap b (π x) y = P.polarizedMomentMap b (π x) (π y) := by
  obtain ⟨idem, symm, hq, hact⟩ := hπ
  have hrho := comm_infinitesimalAction_of_comm_groupAction P hP π hact
  have hπx : ∀ T : V →L[ℝ] V, π * T = T * π → ∀ x, T (π x) = π (T x) :=
    fun T h x => (ContinuousLinearMap.ext_iff.1 h x).symm
  have hππ : ∀ x, π (π x) = π x := fun x => ContinuousLinearMap.ext_iff.1 idem x
  refine ext_inner_right ℝ fun ξ => ?_
  rw [QuaternionicRepresentation.inner_polarizedMomentMap, QuaternionicRepresentation.inner_polarizedMomentMap, hπx _ (hrho ξ), hπx _ (hq _), symm, symm, hππ]

theorem polarizedMomentMap_proj_self_eq_momentMap {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (b : Fin 3)
    (v : V) : P.polarizedMomentMap b (π v) v = P.momentMap (π v) b := by
  rw [polarizedMomentMap_proj_eq_proj_proj hP hπ b v v, QuaternionicRepresentation.momentMap]

theorem polarizedMomentMap_weightOperator_eq_zero_of_forall_momentMap {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (E : BlockWeightedExtension V) (hB : P.IrreducibleDecomposition E.numBlocks E.blockProjection)
    (n : Fin E.numBlocks → ℝ) (b : Fin 3) (v : V) (α : GaugeAlgebraBasisIndex r s)
    (h : ∀ β, P.momentMap (E.blockProjection β v) b α = 0) : P.polarizedMomentMap b (E.weightOperator n v) v α = 0 := by
  have e : P.polarizedMomentMap b (E.weightOperator n v) v = ∑ β, E.blockWeight n β • P.momentMap (E.blockProjection β v) b := by
    simp only [BlockWeightedExtension.weightOperator, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, map_sum, map_smul]
    simp only [← polarizedMomentMap_proj_self_eq_momentMap hP (hB.isEquivariantProjection _) b v]
  rw [e]
  simp [h]

end FactorwiseMomentMap

open FactorwiseMomentMap

theorem exists_momentMap_projection_ne_zero_of_topologicalCharge_pos [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] : ∀ {X : Type} [TopologicalSpace X]
    [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (E : BlockWeightedExtension V)
    {t : GaugeFactor r s → ℝ} {η} {c : Configuration 𝒜 r s V}, P.IsQuaternionicUnitary → P.IrreducibleDecomposition E.numBlocks E.blockProjection → E.IsSolution M t η c →
    (∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η a x) = η a x) →
    ∀ f : Fin r, 0 < M.topologicalCharge (.inl f) c.potential →
    ∃ β a, ∃ x ∈ 𝒜.chartTarget a, ∃ i m, P.momentMap (E.blockProjection β (c.matterField a x)) i (.inl (f, m)) ≠ 0 := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M E t η c hP hB hc hη f hlev
  by_contra hno
  push Not at hno
  have fMe : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have fE : IntegratedEnergyIdentities := @Fact.out IntegratedEnergyIdentities _
  have hMe : M.frameGeometry.IntegralProperties := fMe M.frameGeometry
  have hL := (fE M t hP).2.1 c.potential hc.isSmoothConfiguration.isConnection (.inl f)
  have izero : M.frameGeometry.integral (fun _ _ => (0 : ℝ)) = 0 := by simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
  have hP0 : M.frameGeometry.integral (fun a x => factorNormSq (.inl f) (selfDualFieldStrength (M.frame a) (c.potential a) x)) = 0 := by
    rw [hMe.integral_congr (g := fun _ _ => (0 : ℝ)) (fun a x hx => by
      show factorNormSq (.inl f) (selfDualFieldStrength (M.frame a) (c.potential a) x) = 0
      refine factorNormSq_eq_zero fun b α hα => ?_
      rcases α with ⟨f', m⟩ | b'
      · have hf : f' = f := by simpa [GaugeAlgebraBasisIndex.factor] using hα
        subst hf
        have h1 := sub_eq_iff_eq_add.1 (hc.curvature_eq a hx)
        have hz := sp_component_eq_zero_of_adjointAction_eq (f := f') (ξ := η a x b) (fun g hg => by
          have := congrArg (fun w : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => w b) (hη a x g hg)
          simpa only [selfDualTensorMap_one_apply] using this) m
        have hm : P.polarizedMomentMap b (E.weightOperator (E.blockSqNorms M c) (c.matterField a x)) (c.matterField a x) (.inl (f', m)) = 0 :=
          polarizedMomentMap_weightOperator_eq_zero_of_forall_momentMap hP E hB _ b _ _ fun β => hno β a x hx b m
        rw [h1]
        show η a x b (.inl (f', m)) +
          InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap b (E.weightOperator (E.blockSqNorms M c) (c.matterField a x)) (c.matterField a x)) (.inl (f', m)) = 0
        rw [InfinitesimalGaugeAlgebra.couplingScale_apply, hz, hm]; simp
      · simp [GaugeAlgebraBasisIndex.factor] at hα), izero]
  have hMn : 0 ≤ M.frameGeometry.integral (fun a x => factorNormSq (.inl f) (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) :=
    hMe.integral_nonneg fun a x _ => factorNormSq_nonneg _ _
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  have := mul_pos hpi hlev
  linarith

theorem eq_zero_and_eq_zero_of_infinitesimalGaugeAction_eq_zero {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {x : RealFourSpace}
    (h : P.infinitesimalGaugeAction e A Φ ξ x = 0) : covariantDeriv e (adjointConnection A) ξ x = 0 ∧ P.infinitesimalAction (ξ x) (Φ x) = 0 := by
  have h2 := congrArg WithLp.ofLp h
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.mk_eq_zero, neg_eq_zero] at h2
  exact h2

theorem weightedSolutionGenericOnSphere [Fact SphereStabilizerStructure] [Fact ParallelProjectionTrivialOnNonzeroLevel] [Fact MomentMapNeZeroAndCentralTrivial] [Fact IntegralPropertiesHold]
    [Fact IntegratedEnergyIdentities] : WeightedSolutionGenericOnSphere := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M E t η c hP hT hB hfin hsol hη hpos hblk
  have hpot : M.IsConnection c.potential := hsol.isSmoothConfiguration.isConnection
  have hne : ∀ f : Fin r, M.topologicalCharge (.inl f) c.potential ≠ 0 := fun f => (hpos f).ne'
  have hS := Fact.out (p := SphereStabilizerStructure) M hP hT hpot
  have hG := (inferInstance : Fact MomentMapNeZeroAndCentralTrivial).out
  have hv : ∀ β, ∃ w, (∃ a, ∃ x ∈ 𝒜.chartTarget a, c.matterField a x = w) ∧ E.blockProjection β w ≠ 0 := fun β => by
    obtain ⟨a, x, hx, h⟩ := hblk β
    exact ⟨_, ⟨a, x, hx, rfl⟩, h⟩
  choose v hvΦ hvne using hv
  have hcen := hG.ker_of_central_fixes_blocks (P := P) (π := E.blockProjection) (v := v) hP (fun β g => (hB.isEquivariantProjection β).2.2.2 g)
    (fun β => (hB.isEquivariantProjection β).1) hB.sum_eq_one hB.irreducible (fun β a => (hB.isEquivariantProjection β).2.2.1 a) hvne
  refine ⟨?_, ⟨?_, ?_⟩, fun f => exists_momentMap_projection_ne_zero_of_topologicalCharge_pos M E hP hB hsol hη f (hpos f), hblk⟩
  · intro p hp1 hp2 hp3 f
    exact (Fact.out (p := ParallelProjectionTrivialOnNonzeroLevel) M hP hT hpot p hp1 hp2 hp3 f (hne f))
  · intro ξ hξ h0
    have hcov : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (ξ a) x = 0 :=
      fun a x hx => (eq_zero_and_eq_zero_of_infinitesimalGaugeAction_eq_zero (h0 a x hx)).1
    have hrho : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalAction (ξ a x) (c.matterField a x) = 0 :=
      fun a x hx => (eq_zero_and_eq_zero_of_infinitesimalGaugeAction_eq_zero (h0 a x hx)).2
    obtain ⟨hinl, hinr⟩ := hS.2.1 ξ hξ.1 hcov
    obtain ⟨T⟩ := hT
    have p : X := (T.chart 0).symm 0
    have hx0 : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
      (𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec
    set a0 := 𝒜.chartIndex p
    set x0 := 𝒜.chart a0 p
    have hconst : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ξ a x = ξ a0 x0 := fun a x hx => by
      ext α
      rcases α with ⟨f, m⟩ | b
      · rw [hinl f (hne f) a x hx m, hinl f (hne f) a0 x0 hx0 m]
      · obtain ⟨cb, hcb⟩ := hinr b
        rw [hcb a x hx, hcb a0 x0 hx0]
    have h00 : ξ a0 x0 = 0 := hcen.2 hfin _ (fun f m => hinl f (hne f) a0 x0 hx0 m) fun β => by
      obtain ⟨a, x, hx, hax⟩ := hvΦ β
      rw [← hax, ← hconst a x hx]
      exact hrho a x hx
    funext a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [hconst a x hx, h00]; rfl
    · exact hξ.2 a x hx
  · intro g hg hA hΦ
    obtain ⟨z, hz, hz1, hgz⟩ := hS.2.2 g hg (fun a x hx => (hA a hx).symm) hne
    have hfix : ∀ β, P.groupAction z (v β) = v β := fun β => by
      obtain ⟨a, x, hx, hax⟩ := hvΦ β
      rw [← hax]
      have := hΦ a hx
      simp only [CompatibleMetric.applyGauge, hgz a x hx] at this
      exact this.symm
    intro a x hx
    rw [hgz a x hx]
    exact hcen.1 z hz hz1 hfix

instance instFactWeightedSolutionGenericOnSphere
    [Fact SphereStabilizerStructure] [Fact ParallelProjectionTrivialOnNonzeroLevel] [Fact MomentMapNeZeroAndCentralTrivial] [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] :
    Fact WeightedSolutionGenericOnSphere := ⟨weightedSolutionGenericOnSphere⟩

end MonopoleEquations
