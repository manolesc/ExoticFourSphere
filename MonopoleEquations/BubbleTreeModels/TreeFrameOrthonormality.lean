import MonopoleEquations.BubbleTreeModels.TreeCoverDistortionBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem vertexKind_isOrthonormal_and_isSmoothAntiSelfDual [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {Dt : TreeChartData B p.numWords p.extension.numConstraints}
    (hG : IsRegularCoverData 𝒟 p b ε Dt) (hO0 : (flatBubble : TwoChartConnection r s).chiralAdjointL2Kernel P = {0}) (κ : VertexKind Dt) (y : StandardInnerSpace κ.dim) (hy : y ∈ κ.domain) :
    (κ.connection y).IsOrthonormalKernelBasis P (κ.kernelBasis y) ∧ (κ.connection y).IsSmoothAntiSelfDual := by
  rcases κ with _ | ⟨j, e, i⟩
  · refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun ψ hψ => ?_⟩, flatBubble_isSmoothAntiSelfDual⟩
    change ψ ∈ (flatBubble : TwoChartConnection r s).chiralAdjointL2Kernel P at hψ
    rw [hO0] at hψ
    rw [Set.mem_singleton_iff.mp hψ]; exact Submodule.zero_mem _
  · have := (hG.vertex_admissible_of_mem j e i).1 y hy
    exact ⟨this.2.2, this.1⟩

theorem tree_frame_orthonormal_and_spanning [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ}
    {Dt : TreeChartData B p.numWords p.extension.numConstraints} (hG : IsRegularCoverData 𝒟 p b ε Dt) (hO0 : (flatBubble : TwoChartConnection r s).chiralAdjointL2Kernel P = {0}) {k : ℕ} (ix : CoverIndex Dt k)
    (x : StandardInnerSpace ix.paramDim) (hζ : ix.rootParamProj x ∈ (Dt.rootCharts ix.rootDim).domain ix.rootChartIndex) (hv : ∀ v, ix.vertexParamProj v x ∈ (ix.combinatorics.vertexKind v).domain) :
    (∀ i, (ix.tree x).baseComponent i ∈ p.chiralAdjointSolutionSet ((ix.tree x).bundle.metric 𝒟.metric (ix.tree x).configuration.time) (ix.tree x).configuration.configuration ∧
      ∀ v, (ix.tree x).bubbleComponent i v ∈ ((ix.tree x).bubble v).chiralAdjointL2Kernel P) ∧
    (∀ i j, (ix.tree x).componentInner 𝒟.metric i j = if i = j then 1 else 0) ∧
    ∀ ξ ∈ p.chiralAdjointSolutionSet ((ix.tree x).bundle.metric 𝒟.metric (ix.tree x).configuration.time) (ix.tree x).configuration.configuration, ∀ ψ : Fin (ix.tree x).numVertices → RealFourSpace → V,
      (∀ v, ψ v ∈ ((ix.tree x).bubble v).chiralAdjointL2Kernel P) →
      ∃ c : Fin k → ℝ, ξ = ∑ i, c i • (ix.tree x).baseComponent i ∧ ∀ v, ψ v = ∑ i, c i • (ix.tree x).bubbleComponent i v := by
  obtain ⟨hF1, hF2, hF3⟩ := ((hG.root_regular_of_mem ix.rootDim ix.rootChartIndex).1 _ hζ).2
  have hON : ∀ v, ((ix.combinatorics.vertexKind v).connection (ix.vertexParamProj v x)).IsOrthonormalKernelBasis P ((ix.combinatorics.vertexKind v).kernelBasis (ix.vertexParamProj v x)) :=
    fun v => (vertexKind_isOrthonormal_and_isSmoothAntiSelfDual hG hO0 _ _ (hv v)).1
  refine ⟨fun e => ?_, fun e e' => ?_, fun ξ hξ ψ hψ => ?_⟩
  · change ix.rootFrame x e ∈ _ ∧ ∀ v, ix.vertexFrame x e v ∈ _
    rcases h : ix.frameEquiv e with j | ⟨v', j⟩
    · simp only [CoverIndex.rootFrame, CoverIndex.vertexFrame, h]
      exact ⟨hF1 j, fun v => zero_mem_chiralAdjointL2Kernel P _⟩
    · simp only [CoverIndex.rootFrame, CoverIndex.vertexFrame, h]
      refine ⟨zero_mem_chiralAdjointSolutionSet p _ _, fun v => ?_⟩
      by_cases hvv : v' = v
      · subst hvv; simp only [if_true]; exact (hON v').1 j
      · simp only [hvv, if_false]; exact zero_mem_chiralAdjointL2Kernel P _
  · have hee : e = e' ↔ ix.frameEquiv e = ix.frameEquiv e' := ix.frameEquiv.injective.eq_iff.symm
    change ThickeningChoice.spinorParameterInner _ (ix.rootFrame x e) (ix.rootFrame x e') + ∑ v, ∫ y, ⟪ix.vertexFrame x e v y, ix.vertexFrame x e' v y⟫ = _
    rw [show (if e = e' then (1 : ℝ) else 0) = if ix.frameEquiv e = ix.frameEquiv e' then 1 else 0 from if_congr hee rfl rfl]
    rcases h : ix.frameEquiv e with j | ⟨v₁, j1⟩ <;> rcases h' : ix.frameEquiv e' with j' | ⟨v₂, j2⟩
    · simp only [CoverIndex.rootFrame, CoverIndex.vertexFrame, h, h', Pi.zero_apply, inner_zero_left, integral_zero,
        Finset.sum_const_zero, add_zero, Sum.inl.injEq]
      exact hF2 j j'
    · simp [CoverIndex.rootFrame, CoverIndex.vertexFrame, h, h', spinorParameterInner_zero_right]
    · simp [CoverIndex.rootFrame, CoverIndex.vertexFrame, h, h', spinorParameterInner_zero_left]
    · simp only [CoverIndex.rootFrame, CoverIndex.vertexFrame, h, h', spinorParameterInner_zero_left, zero_add]
      rw [Finset.sum_eq_single v₁]
      · by_cases hv12 : v₂ = v₁
        · subst hv12
          simp only [if_true, (hON v₂).2.1 j1 j2, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        · simp [hv12, Ne.symm hv12]
      · intro v _ hv; simp [Ne.symm hv]
      · simp
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hF3 ξ hξ)
    have hb : ∀ v, ∃ bv : Fin (ix.combinatorics.vertexKind v).numSections → ℝ, ∑ j, bv j • (ix.combinatorics.vertexKind v).kernelBasis (ix.vertexParamProj v x) j = ψ v :=
      fun v => (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((hON v).2.2 _ (hψ v))
    choose bb hbb using hb
    let c' : Fin ((Dt.rootCharts ix.rootDim).numFrameVectors ix.rootChartIndex) ⊕ (Σ v : Fin ix.combinatorics.numVertices, Fin (ix.combinatorics.vertexKind v).numSections) → ℝ :=
      fun t => match t with
        | .inl j => a j
        | .inr ⟨v, j⟩ => bb v j
    refine ⟨fun e => c' (ix.frameEquiv e), ?_, ?_⟩
    · change ξ = ∑ e, c' (ix.frameEquiv e) • ix.rootFrame x e
      rw [← Equiv.sum_comp ix.frameEquiv.symm]
      simp only [Equiv.apply_symm_apply, CoverIndex.rootFrame, Fintype.sum_sum_type, c', smul_zero,
        Finset.sum_const_zero, add_zero]
      exact ha.symm
    · show ∀ v : Fin ix.combinatorics.numVertices, ψ v = ∑ e, c' (ix.frameEquiv e) • ix.vertexFrame x e v
      intro v
      rw [← Equiv.sum_comp ix.frameEquiv.symm]
      simp only [Equiv.apply_symm_apply, CoverIndex.vertexFrame, Fintype.sum_sum_type, c', smul_zero,
        Finset.sum_const_zero, zero_add, Fintype.sum_sigma]
      rw [Finset.sum_eq_single v]
      · simp only [if_true]; exact (hbb v).symm
      · intro v' _ hv'; simp [hv']
      · simp

end BubbleTreeCover
end MonopoleEquations
