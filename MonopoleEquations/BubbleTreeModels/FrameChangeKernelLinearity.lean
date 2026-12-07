import MonopoleEquations.BubbleTreeModels.ThickenedVertexInnerProduct
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLinearity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orthogonalSum_fst_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {ι : Type*} (s : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem firstOrderOperator_sum_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {k : ℕ}
    (u : Fin k → RealFourSpace → W) (c : Fin k → ℝ) (x : RealFourSpace) (hu : ∀ b, DifferentiableAt ℝ (u b) x) :
    covariantFirstOrderOperator e Γ γ (fun y => ∑ b, c b • u b y) x = ∑ b, c b • covariantFirstOrderOperator e Γ γ (u b) x := by
  have hd : fderiv ℝ (fun y => ∑ b, c b • u b y) x = ∑ b, c b • fderiv ℝ (u b) x := by
    rw [fderiv_fun_sum (A := fun b y => c b • u b y) fun b _ => (hu b).const_smul (c b)]
    exact Finset.sum_congr rfl fun b _ => fderiv_fun_const_smul (hu b) (c b)
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hd]
  simp only [sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib]

theorem chiralOperatorAdjoint_sum_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {k : ℕ} (u : Fin k → RealFourSpace → V) (c : Fin k → ℝ)
    (x : RealFourSpace) (hu : ∀ b, DifferentiableAt ℝ (u b) x) :
    P.chiralOperatorAdjoint e A (fun y => ∑ b, c b • u b y) x = ∑ b, c b • P.chiralOperatorAdjoint e A (u b) x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_sum_smul _ _ _ u c x hu, smul_neg, Finset.sum_neg_distrib]

theorem continuous_memLp_of_mem_chiralAdjointL2Kernel {v : TwoChartConnection r s} {P : QuaternionicRepresentation r s V} {ψ : RealFourSpace → V} (h : ψ ∈ v.chiralAdjointL2Kernel P) : Continuous ψ ∧ MemLp ψ 2 :=
  ⟨h.1.continuous, (memLp_two_iff_integrable_sq_norm h.1.continuous.aestronglyMeasurable).2 h.2.2⟩

theorem sum_smul_mem_chiralAdjointL2Kernel {v : TwoChartConnection r s} (P : QuaternionicRepresentation r s V) {k : ℕ} {ψ : Fin k → RealFourSpace → V} (hψ : ∀ b, ψ b ∈ v.chiralAdjointL2Kernel P)
    (c : Fin k → ℝ) : (fun y => ∑ b, c b • ψ b y) ∈ v.chiralAdjointL2Kernel P := by
  refine ⟨ContDiff.sum fun b _ => (hψ b).1.const_smul (c b), fun y => ?_, ?_⟩
  · rw [chiralOperatorAdjoint_sum_smul P _ _ ψ c y fun b => ((hψ b).1.differentiable (by norm_num)) y]
    simp [fun b => (hψ b).2.1 y]
  · have hm : MemLp (fun y => ∑ b, c b • ψ b y) 2 :=
      memLp_finsetSum _ fun b _ => (continuous_memLp_of_mem_chiralAdjointL2Kernel (hψ b)).2.const_smul _
    exact (memLp_two_iff_integrable_sq_norm hm.1).1 hm

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem wordCombination_sum_smul (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V) {k : ℕ}
    (γ : Fin k → StandardInnerSpace p.numWords) (c : Fin k → ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    p.wordCombination M c0 (∑ b, c b • γ b) a x = ∑ b, c b • p.wordCombination M c0 (γ b) a x := by
  simp only [ThickeningChoice.wordCombination, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_smul]

theorem sum_smul_mem_thickeningSubspace [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V)
    {k : ℕ} {χ : Fin k → ThickenedTargetSpace 𝒜 V p.numWords} (hχ : ∀ b, χ b ∈ p.chiralAdjointSolutionSet M c0) (c : Fin k → ℝ) :
    ∑ b, c b • χ b ∈ p.chiralAdjointSolutionSet M c0 := by
  refine ⟨?_, fun a x hx => ?_⟩
  · simp only [fst_finset_sum, Prod.smul_fst]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hχ b).1
  · have e1 : (∑ b, c b • χ b).1 a = fun y => ∑ b, c b • (χ b).1 a y := by
      funext y; simp [fst_finset_sum, Finset.sum_apply]
    have hd : ∀ b, DifferentiableAt ℝ ((χ b).1 a) x := fun b =>
      (((hχ b).1.1.1 a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by norm_num)
    rw [e1, chiralOperatorAdjoint_sum_smul P _ _ _ c x hd]
    have e2 : (∑ b, c b • χ b).2.1 = ∑ b, c b • (χ b).2.1 := by simp [snd_fst_finset_sum]
    rw [e2, wordCombination_sum_smul, orthogonalSum_fst_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [(hχ b).2 a x hx]; simp


section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ}

def frameVector (T : BubbleTree B p.numWords k) (i : Fin k) : ThickenedVertexSpace 𝒜 V p.numWords T.numVertices := (T.baseComponent i, T.bubbleComponent i)

theorem frameVector_changeFrame (T : BubbleTree B p.numWords k) (g : StandardInnerSpaceEnd k) (i : Fin k) :
    @Eq (ThickenedVertexSpace 𝒜 V p.numWords T.numVertices) (frameVector (T.changeFrame g) i) (∑ b, g.entry i b • frameVector T b) := by
  refine Prod.ext ?_ ?_
  · simp [frameVector, BubbleTree.changeFrame, fst_finset_sum]
  · rw [Prod.snd_sum]
    funext v
    exact (Finset.sum_apply (M := fun _ => RealFourSpace → V) v Finset.univ (fun c => (g.entry i c • frameVector T c).2)).symm

theorem isSmoothSquareIntegrable_frameVector {T : BubbleTree B p.numWords k} (hT : T.IsAdmissible 𝒟 ε₀) (b : Fin k) : IsSmoothSquareIntegrable T.bundle.1 (frameVector T b) :=
  ⟨(hT.component_mem b).1.1, fun v => continuous_memLp_of_mem_chiralAdjointL2Kernel ((hT.component_mem b).2 v)⟩

theorem componentInner_changeFrame [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {T : BubbleTree B p.numWords k}
    (hT : T.IsAdmissible 𝒟 ε₀) (g : StandardInnerSpaceEnd k) (M : ℝ → CompatibleMetric B) (i j : Fin k) :
    (T.changeFrame g).componentInner M i j = ∑ b, g.entry j b * ∑ a, g.entry i a * T.componentInner M a b := by
  have h1 : (T.changeFrame g).componentInner M i j = thickenedInner (n := T.numVertices) (T.bundle.metric M T.configuration.time) (∑ a, g.entry i a • frameVector T a)
      (∑ b, g.entry j b • frameVector T b) := congrArg₂ (thickenedInner (n := T.numVertices) (T.bundle.metric M T.configuration.time)) (frameVector_changeFrame T g i) (frameVector_changeFrame T g j)
  rw [h1, thickenedInner_sum_smul_right hP _ (isSmoothSquareIntegrable_sum_smul (isSmoothSquareIntegrable_frameVector hT) _) (isSmoothSquareIntegrable_frameVector hT)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [thickenedInner_comm, thickenedInner_sum_smul_right hP _ (isSmoothSquareIntegrable_frameVector hT b) (isSmoothSquareIntegrable_frameVector hT)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [thickenedInner_comm]; rfl

theorem sum_transpose_mul_apply_of_mem_unitary {g : StandardInnerSpaceEnd k} (hg : g ∈ unitary (StandardInnerSpaceEnd k)) (c : Fin k → ℝ) (l : Fin k) :
    ∑ i, (∑ j, g.entry i j * c j) * g.entry i l = c l := by
  have : ∑ i, (∑ j, g.entry i j * c j) * g.entry i l = ∑ j, c j * ∑ i, g.entry i j * g.entry i l := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  simp [sum_entry_mul_entry_cols_of_mem_unitary hg]

theorem isAdmissible_changeFrame [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {T : BubbleTree B p.numWords k}
    (hT : T.IsAdmissible 𝒟 ε₀) {g : StandardInnerSpaceEnd k} (hg : g ∈ unitary (StandardInnerSpaceEnd k)) : (T.changeFrame g).IsAdmissible 𝒟 ε₀ where
  isSolution := hT.isSolution
  parent_lt_and_basePoint_eq := hT.parent_lt_and_basePoint_eq
  basePoint_mem_chart_source := hT.basePoint_mem_chart_source
  norm_spinFrame_eq_one_and_unitary := hT.norm_spinFrame_eq_one_and_unitary
  siblings_separated := hT.siblings_separated
  bubble_isInstanton := hT.bubble_isInstanton
  le_energy_or_flat_with_two_children := hT.le_energy_or_flat_with_two_children
  component_mem i := by
    refine ⟨sum_smul_mem_thickeningSubspace p _ _ (fun b => (hT.component_mem b).1) (g.entry i), fun v => ?_⟩
    have e : (T.changeFrame g).bubbleComponent i v = fun y => ∑ b, g.entry i b • T.bubbleComponent b v y := by
      funext y; simp [BubbleTree.changeFrame, Finset.sum_apply]
    rw [e]
    exact sum_smul_mem_chiralAdjointL2Kernel P (fun b => (hT.component_mem b).2 v) _
  componentInner_eq_ite i j := by
    rw [componentInner_changeFrame hP hT g 𝒟.metric i j]
    simp only [hT.componentInner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← sum_entry_mul_entry_rows_of_mem_unitary hg i j]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  exists_eq_sum_components ξ hξ ψ hψ := by
    obtain ⟨c, hc1, hc2⟩ := hT.exists_eq_sum_components ξ hξ ψ hψ
    refine ⟨fun i => ∑ j, g.entry i j * c j, ?_, fun v => ?_⟩
    · show ξ = ∑ i, (∑ j, g.entry i j * c j) • ∑ l, g.entry i l • T.baseComponent l
      rw [sum_smul_sum_smul_eq_sum_sum_mul_smul, hc1]
      exact Finset.sum_congr rfl fun l _ => by rw [sum_transpose_mul_apply_of_mem_unitary hg]
    · show ψ v = ∑ i, (∑ j, g.entry i j * c j) • ∑ l, g.entry i l • T.bubbleComponent l v
      rw [sum_smul_sum_smul_eq_sum_sum_mul_smul, hc2 v]
      exact Finset.sum_congr rfl fun l _ => by rw [sum_transpose_mul_apply_of_mem_unitary hg]

theorem stabilizedSectionCoords_changeFrame [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary)
    {T : BubbleTree B p.numWords k} (hT : T.IsAdmissible 𝒟 ε₀) (g : StandardInnerSpaceEnd k) : (T.changeFrame g).stabilizedSectionCoords 𝒟.metric = g (T.stabilizedSectionCoords 𝒟.metric) := by
  have hMA : HasSmoothOperations := @Fact.out HasSmoothOperations _
  have hCA : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hsec : (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)).1 ∈ T.bundle.1.negativeActionCocycle.smoothSections := by
    refine ⟨(hCA (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry T.bundle.1.negativeActionCocycle T.bundle.1.negativeActionCocycle).isSmoothSection_indicatorTarget
      ((hMA (T.bundle.metric 𝒟.metric T.configuration.time) (fun _ => 0) hP).isSmoothSection_chiralOperator hT.isSolution.isSmoothConfiguration.isConnection hT.isSolution.isSmoothConfiguration.isSmoothSection), fun a x hx => ?_⟩
    simp [StabilizedConfiguration.stabilizedSection, FiniteAtlas.indicatorTarget, Set.indicator_of_notMem hx]
  ext i
  rw [apply_eq_sum_entry_mul]
  simp only [BubbleTree.stabilizedSectionCoords, PiLp.toLp_apply]
  exact thickeningInner_sum_smul_right hP _ hsec (fun b => (hT.component_mem b).1.1) _

end

end FrameChangeLinearity
end MonopoleEquations
