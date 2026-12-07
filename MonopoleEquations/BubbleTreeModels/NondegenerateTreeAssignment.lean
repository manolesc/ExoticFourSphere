import MonopoleEquations.BubbleTreeModels.LocalModelRegularity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V}

structure NondegenerateAssignment (T : BubbleTree B p.numWords k) (𝒟 : DeformationPath B) (ε₀ : ℝ) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) : Prop where
  isQuaternionicUnitary : P.IsQuaternionicUnitary
  isAdmissible : T.IsAdmissible 𝒟 ε₀
  shape_isAdmissible : σ.IsAdmissible
  assignment_isAdmissible : T.IsParentCompatible σ as
  basePoint_mem_source : ∀ i v, as i = some v → T.basePoint v ∈ (𝒜.chart (σ.chartIndex i)).source
  root_isRegularOn : ∀ a, IsRegularOn (T.localModel 𝒟.metric C a none) (𝒜.chartTarget a)
  isRegularOn : ∀ i, IsRegularOn (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)) (localModelDomain 𝒜 (σ.chartIndex i) (as i))

structure ParametersInDomain {n : ℕ} (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin n)) (θ : σ.ParameterSpace r s) : Prop where
  scale_pos : ∀ i, 0 < (θ.2 i).2.1
  basePoint_mem_localModelDomain : ∀ i, (θ.2 i).1 ∈ localModelDomain 𝒜 (σ.chartIndex i) (as i)
  rootPoint_mem_chartTarget : ∀ a, (𝒜.chartTarget a).Nonempty → (θ.1 a).1 ∈ 𝒜.chartTarget a

variable {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin T.numVertices)} {S : Type*} [TopologicalSpace S] {τ : S → σ.ParameterSpace r s} {θ : σ.ParameterSpace r s}

theorem NondegenerateAssignment.isRegularOn_parentLocalModel (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (i : Fin σ.numNodes) :
    IsRegularOn (T.localModel 𝒟.metric C (σ.chartIndex i) (T.parentVertex σ as i)) (localModelDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i)) := by
  unfold BubbleTree.parentVertex
  cases hp : σ.parent i with
  | none => exact h.root_isRegularOn _
  | some j => rw [(h.shape_isAdmissible.2 i j hp).2]; exact h.isRegularOn j
theorem NondegenerateAssignment.neckCrossingVertex_eq_none_or_exists (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (i : Fin σ.numNodes) :
    (T.neckCrossingVertex σ as i = none ∧ as i = T.parentVertex σ as i) ∨
      ∃ c, T.neckCrossingVertex σ as i = some c ∧ as i = some c ∧ T.parent c = T.parentVertex σ as i := by
  unfold BubbleTree.neckCrossingVertex
  by_cases e : as i = T.parentVertex σ as i
  · exact .inl ⟨if_pos e, e⟩
  · obtain ⟨c, h1, h2⟩ := (h.assignment_isAdmissible i).resolve_left e
    exact .inr ⟨c, (if_neg e).trans h1, h1, h2⟩
theorem NondegenerateAssignment.attachingPointInChart_mem_localModelDomain (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) {i : Fin σ.numNodes} {c : Fin T.numVertices} (h1 : as i = some c)
    (h2 : T.parent c = T.parentVertex σ as i) : T.attachingPointInChart (σ.chartIndex i) c ∈ localModelDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i) := by
  rw [← h2, BubbleTree.attachingPointInChart]
  cases T.parent c with
  | none => exact (𝒜.chart _).map_source (h.basePoint_mem_source i c h1)
  | some j => trivial
theorem NondegenerateAssignment.footPoint_mem_localModelDomain (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (hθ : ParametersInDomain σ as θ) (i : Fin σ.numNodes) :
    T.footPoint σ as θ i ∈ localModelDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i) := by
  unfold BubbleTree.footPoint
  rcases h.neckCrossingVertex_eq_none_or_exists i with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
  · rw [h1, ← h2]; exact hθ.basePoint_mem_localModelDomain i
  · rw [h1]; exact h.attachingPointInChart_mem_localModelDomain h2 h3
theorem NondegenerateAssignment.parentBasePoint_mem_localModelDomain (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (hθ : ParametersInDomain σ as θ) (i : Fin σ.numNodes) :
    BubbleTree.parentBasePoint σ θ i ∈ localModelDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i) := by
  have := h.footPoint_mem_localModelDomain hθ i
  unfold BubbleTree.parentBasePoint
  unfold BubbleTree.parentVertex at this ⊢
  cases hp : σ.parent i with
  | none => rw [hp] at this; exact hθ.rootPoint_mem_chartTarget _ ⟨_, this⟩
  | some j => rw [(h.shape_isAdmissible.2 i j hp).2]; exact hθ.basePoint_mem_localModelDomain j

omit [MeasurableSpace X]
theorem parentScale_pos (hθ : ∀ i, 0 < (θ.2 i).2.1) (i : Fin σ.numNodes) : 0 < BubbleTree.parentScale σ θ i := by
  unfold BubbleTree.parentScale
  cases σ.parent i with
  | none => exact one_pos
  | some j => exact hθ j
theorem continuous_bubbleParameters_apply (hτ : Continuous τ) (i : Fin σ.numNodes) : Continuous fun t => (τ t).2 i :=
  (continuous_apply i).comp hτ.snd
theorem continuous_rootParameters_apply (hτ : Continuous τ) (a : Fin 𝒜.numCharts) : Continuous fun t => (τ t).1 a :=
  (continuous_apply a).comp hτ.fst
theorem continuous_parentScale (hτ : Continuous τ) (i : Fin σ.numNodes) : Continuous fun t => BubbleTree.parentScale σ (τ t) i := by
  unfold BubbleTree.parentScale
  cases σ.parent i with
  | none => exact continuous_const
  | some j => exact (continuous_bubbleParameters_apply hτ j).snd.fst
theorem continuous_parentBasePoint (hτ : Continuous τ) (i : Fin σ.numNodes) : Continuous fun t => BubbleTree.parentBasePoint σ (τ t) i := by
  unfold BubbleTree.parentBasePoint
  cases σ.parent i with
  | none => exact (continuous_rootParameters_apply hτ _).fst
  | some j => exact (continuous_bubbleParameters_apply hτ j).fst
theorem continuous_parentFrame (hτ : Continuous τ) (i : Fin σ.numNodes) : Continuous fun t => BubbleTree.parentFrame σ (τ t) i := by
  unfold BubbleTree.parentFrame
  cases σ.parent i with
  | none => exact (continuous_rootParameters_apply hτ _).snd
  | some j => exact (continuous_bubbleParameters_apply hτ j).snd.snd.snd
theorem continuous_footPoint (hτ : Continuous τ) (i : Fin σ.numNodes) : Continuous fun t => T.footPoint σ as (τ t) i := by
  unfold BubbleTree.footPoint
  cases T.neckCrossingVertex σ as i with
  | none => exact (continuous_bubbleParameters_apply hτ i).fst
  | some j => exact continuous_const
theorem continuous_scaleRatio (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t)) (i : Fin σ.numNodes) :
    Continuous fun t => T.scaleRatio σ as (τ t) i := by
  unfold BubbleTree.scaleRatio
  split_ifs
  · exact (continuous_bubbleParameters_apply hτ i).snd.fst.div (continuous_parentScale hτ i) fun t => (parentScale_pos (hI t).scale_pos i).ne'
  · exact continuous_const

variable [MeasurableSpace X]
theorem NondegenerateAssignment.continuous_parentInverseChart_footPoint [Fact LeftRightMulIsDoubleCover] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t))
    (i : Fin σ.numNodes) : Continuous fun t => T.parentInverseChart 𝒟.metric C σ as (τ t) i (T.footPoint σ as (τ t) i) := by
  unfold BubbleTree.parentInverseChart
  cases hp : σ.parent i with
  | none => exact continuous_footPoint hτ i
  | some j =>
    have := (h.isRegularOn j).continuous_inverse_linearPart (continuous_bubbleParameters_apply hτ j) (fun t => (hI t).basePoint_mem_localModelDomain j) fun t => (hI t).scale_pos j
    rw [← (h.shape_isAdmissible.2 i j hp).2] at this
    exact this.clm_apply ((continuous_footPoint hτ i).sub (continuous_bubbleParameters_apply hτ j).fst)
theorem NondegenerateAssignment.continuous_neckEnergy (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t))
    (i : Fin σ.numNodes) : Continuous fun t => T.neckEnergy 𝒟.metric C σ as (τ t) i := by
  have hN : 0 < σ.bound := one_pos.trans_le h.shape_isAdmissible.1
  exact ((h.isRegularOn_parentLocalModel i).continuous_localMass (continuous_footPoint hτ i) (fun t => h.footPoint_mem_localModelDomain (hI t) i) ((continuous_parentScale hτ i).div_const _)
    fun t => div_pos (parentScale_pos (hI t).scale_pos i) hN).sub ((h.isRegularOn i).continuous_localMass (continuous_bubbleParameters_apply hτ i).fst (fun t => (hI t).basePoint_mem_localModelDomain i)
      (continuous_const.mul (continuous_bubbleParameters_apply hτ i).snd.fst) fun t => mul_pos hN ((hI t).scale_pos i))
theorem NondegenerateAssignment.continuous_weightDensity [Fact LeftRightMulIsDoubleCover] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t)) :
    Continuous fun t => T.weightDensity 𝒟.metric C σ as (τ t) ε₀ := by
  simp only [BubbleTree.weightDensity, if_pos h.assignment_isAdmissible]
  refine (continuous_finsetProd _ fun a _ => ?_).fun_mul (continuous_finsetProd _ fun i _ => ?_)
  · split_ifs
    · exact (C.contDiff_innerCutoff_outerCutoff a).1.continuous.comp (continuous_rootParameters_apply hτ a).fst
    · exact continuous_unitBallBump.comp (continuous_rootParameters_apply hτ a).fst
  have g := h.isRegularOn i
  have y := (continuous_bubbleParameters_apply hτ i).fst
  have l := (continuous_bubbleParameters_apply hτ i).snd.fst
  refine Continuous.fun_mul (Continuous.fun_mul (Continuous.fun_mul (Continuous.fun_mul
    (Continuous.fun_mul ?_ ?_) ?_) ?_) ?_) ?_
  · exact g.innerCutoff_continuous_tsupport_subset_nonneg.1.comp' y
  · exact (continuous_comp_of_continuousOn g.frame_isSmoothOn.contDiffOn_volumeDensity.continuousOn y fun t => (hI t).basePoint_mem_localModelDomain i).div₀ (l.pow 5)
      fun t => pow_ne_zero _ ((hI t).scale_pos i).ne'
  · exact continuous_const.fun_sub ((continuous_smoothStepDown _ _).comp'
      (continuous_const.fun_mul (g.continuous_energySpread y (fun t => (hI t).basePoint_mem_localModelDomain i) l fun t => (hI t).scale_pos i)))
  · exact (continuous_smoothStepDown _ _).comp' (continuous_scaleRatio hτ hI i)
  · exact continuous_unitBallBump.comp' ((h.continuous_parentInverseChart_footPoint hτ hI i).fun_const_smul _)
  · exact (continuous_smoothStepDown _ _).comp' (h.continuous_neckEnergy hτ hI i)

end BubbleTreeContinuity
end MonopoleEquations
