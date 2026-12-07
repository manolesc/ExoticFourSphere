import MonopoleEquations.BubbleTreeModels.RootGaugeTransformation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeReconstruction
variable {r s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}

theorem norm_eq_one_of_star_mul_self_eq_one {x : ℍ} (h : star x * x = 1) : ‖x‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg x]
theorem star_mul_self_eq_one_of_norm_eq_one {x : ℍ} (h : ‖x‖ = 1) : star x * x = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]; simp
theorem mul_star_self_eq_one_of_norm_eq_one {x : ℍ} (h : ‖x‖ = 1) : x * star x = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]; simp

section
variable [Fact LeftRightMulIsDoubleCover]
theorem leftRightMulCLM_apply_leftRightMulCLM (p q p' q' : ℍ) (v : RealFourSpace) : leftRightMulCLM p q (leftRightMulCLM p' q' v) = leftRightMulCLM (p * p') (q * q') v := by
  rw [(Fact.out : LeftRightMulIsDoubleCover).1]; rfl
theorem leftRightMulCLM_one_one_apply (v : RealFourSpace) : leftRightMulCLM 1 1 v = v := by rw [(Fact.out : LeftRightMulIsDoubleCover).2.1]; rfl
theorem norm_leftRightMulCLM_apply {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) : ‖leftRightMulCLM p q v‖ = ‖v‖ :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p q hp hq).1 v

theorem smul_leftRightMulCLM_inverse_apply {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {l : ℝ} (hl : 0 < l) (u : RealFourSpace) :
    l • leftRightMulCLM p q ((l • leftRightMulCLM p q).inverse u) = u := by
  have : (l • leftRightMulCLM p q).inverse = l⁻¹ • leftRightMulCLM (star p) (star q) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext1 v <;>
      simp [leftRightMulCLM_apply_leftRightMulCLM, star_mul_self_eq_one_of_norm_eq_one hp, star_mul_self_eq_one_of_norm_eq_one hq, mul_star_self_eq_one_of_norm_eq_one hp, mul_star_self_eq_one_of_norm_eq_one hq, leftRightMulCLM_one_one_apply, smul_smul, hl.ne']
  rw [this]
  simp [leftRightMulCLM_apply_leftRightMulCLM, mul_star_self_eq_one_of_norm_eq_one hp, mul_star_self_eq_one_of_norm_eq_one hq, leftRightMulCLM_one_one_apply, smul_smul, hl.ne']

def relativeSimilarity (y y₀ : RealFourSpace) (l l₀ : ℝ) (p p₀ : ℍ) : RealFourSpace × ℝ × ℍ :=
  (y - (l / l₀) • leftRightMulCLM (p * star p₀) 1 y₀, l / l₀, p * star p₀)

theorem similarityMap_relativeSimilarity_apply (y y₀ : RealFourSpace) (l : ℝ) {l₀ : ℝ} (hl : 0 < l₀) (p q : ℍ) {p₀ : ℍ} (hp : ‖p₀‖ = 1) (z : RealFourSpace) :
    similarityMap (relativeSimilarity y y₀ l l₀ p p₀) (y₀ + l₀ • leftRightMulCLM p₀ q z) = y + l • leftRightMulCLM p q z := by
  simp only [similarityMap, relativeSimilarity, map_add, map_smul, leftRightMulCLM_apply_leftRightMulCLM, smul_add, smul_smul, mul_assoc, star_mul_self_eq_one_of_norm_eq_one hp, mul_one, one_mul,
    div_mul_cancel₀ _ hl.ne']
  abel

omit [Fact LeftRightMulIsDoubleCover] in
theorem similarityMap_add_smul (w : RealFourSpace × ℝ × ℍ) (x v : RealFourSpace) (t : ℝ) :
    similarityMap w (x + t • v) = similarityMap w x + (w.2.1 * t) • leftRightMulCLM w.2.2 1 v := by
  simp only [similarityMap, map_add, map_smul, smul_add, smul_smul, add_assoc]

theorem similarityMap_injective {w : RealFourSpace × ℝ × ℍ} (h1 : 0 < w.2.1) (h2 : ‖w.2.2‖ = 1) : Function.Injective (similarityMap w) := by
  intro x y h
  simp only [similarityMap, add_right_inj] at h
  have h3 := smul_right_injective RealFourSpace h1.ne' h
  have := norm_leftRightMulCLM_apply h2 norm_one (x - y)
  rw [map_sub, h3, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
end

def vertexLeftSpin (T : BubbleTree B N k) (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) (ξ : BubbleParameters r s) : ℍ :=
  (T.spinFrame v).1 * (T.chartTransition a v).1 * ξ.2.2.1.1.1 0
def vertexRightSpin (T : BubbleTree B N k) (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) : ℍ := (T.spinFrame v).2 * (T.chartTransition a v).2.1

theorem localModel_linearPart_vertex_eq [Fact LeftRightMulIsDoubleCover] (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) (v : Fin T.numVertices)
    (ξ : BubbleParameters r s) : (T.localModel M C a (some v)).linearPart ξ = ξ.2.1 • leftRightMulCLM (vertexLeftSpin T a v ξ) (vertexRightSpin T a v) := by
  ext1 z
  simp [ChartPotentialData.linearPart, BubbleTree.localModel, leftRightMulCLM_apply_leftRightMulCLM, vertexLeftSpin, vertexRightSpin]
theorem localModel_chartMap_vertex_eq [Fact LeftRightMulIsDoubleCover] (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) (v : Fin T.numVertices)
    (ξ : BubbleParameters r s) (z : RealFourSpace) :
    (T.localModel M C a (some v)).affineChart ξ z = ξ.1 + ξ.2.1 • leftRightMulCLM (vertexLeftSpin T a v ξ) (vertexRightSpin T a v) z := by
  rw [ChartPotentialData.affineChart, localModel_linearPart_vertex_eq]; rfl

theorem chartTransition_mem_unitary (T : BubbleTree B N k) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (h1 : T.basePoint v ∈ (𝒜.chart (T.chartIndex v)).source)
    (h2 : T.basePoint v ∈ (𝒜.chart a).source) : T.chartTransition a v ∈ unitary (SpinGaugeMonoid r s) :=
  T.bundle.1.liftedTransition_mem_unitary _ _ _ ⟨(𝒜.chart _).map_source h1, by
    rw [mem_preimage, (𝒜.chart _).left_inv h1]; exact h2⟩

theorem norm_vertexLeftSpin_and_vertexRightSpin_eq_one (T : BubbleTree B N k) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (h1 : T.basePoint v ∈ (𝒜.chart (T.chartIndex v)).source)
    (h2 : T.basePoint v ∈ (𝒜.chart a).source) (hp : ‖(T.spinFrame v).1‖ = 1) (hq : ‖(T.spinFrame v).2‖ = 1) (ξ : BubbleParameters r s) :
    ‖vertexLeftSpin T a v ξ‖ = 1 ∧ ‖vertexRightSpin T a v‖ = 1 := by
  have u := (Unitary.mem_iff.1 (chartTransition_mem_unitary T h1 h2)).1
  have n1 : ‖(T.chartTransition a v).1‖ = 1 := norm_eq_one_of_star_mul_self_eq_one (congrArg Prod.fst u)
  have n2 : ‖(T.chartTransition a v).2.1‖ = 1 := norm_eq_one_of_star_mul_self_eq_one (congrArg (fun x : SpinGaugeMonoid r s => x.2.1) u)
  have n3 : ‖ξ.2.2.1.1.1 0‖ = 1 := norm_eq_one_of_star_mul_self_eq_one (congrArg (fun x : GaugeAmbientAlgebra 1 0 => x.1 0) (Unitary.mem_iff.1 ξ.2.2.1.2).1)
  simp [vertexLeftSpin, vertexRightSpin, n1, n2, n3, hp, hq]

abbrev treeShape (T : BubbleTree B N k) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ) : BubbleTreeShape 𝒜 := ⟨T.numVertices, T.parent, ch, R⟩

section
variable (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)

theorem admissible_and_mem_of_weight_ne_zero {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ}
    (h : T.weightDensity M C σ as θ ε₀ ≠ 0) : T.IsParentCompatible σ as ∧ (∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ.1 a).1 ∈ 𝒜.chartTarget a) ∧
      ∀ i v, as i = some v → T.basePoint v ∈ (𝒜.chart (σ.chartIndex i)).source := by
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  swap
  · exact (h rfl).elim
  refine ⟨hA, fun a ha => ?_, fun i v hv => ?_⟩
  · have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) a (Finset.mem_univ _)
    rw [if_pos ha] at this
    exact mem_chartTarget_of_innerCutoff_ne_zero C this
  · have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ _)
    have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul this))))
    rw [hv] at this
    by_contra hn
    exact this (if_neg hn)

theorem parentScale_pos {σ : BubbleTreeShape 𝒜} {θ : σ.ParameterSpace r s} (h : ∀ i, 0 < (θ.2 i).2.1) (i : Fin σ.numNodes) : 0 < BubbleTree.parentScale σ θ i := by
  unfold BubbleTree.parentScale
  cases σ.parent i with
  | none => exact one_pos
  | some j => exact h j

theorem scaleRatio_eq_zero_iff {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s}
    (h : ∀ i, 0 < (θ.2 i).2.1) (i : Fin σ.numNodes) : T.scaleRatio σ as θ i = 0 ↔ as i ≠ T.parentVertex σ as i := by
  unfold BubbleTree.scaleRatio
  split_ifs with h1
  · simpa [h1] using ⟨(h i).ne', (parentScale_pos h i).ne'⟩
  · simpa using h1

variable {b : Fin T.numVertices → Fin T.numVertices} (θ : (treeShape T ch R).ParameterSpace r s) {i : Fin T.numVertices}
  (hne : some (b i) ≠ T.parentVertex (treeShape T ch R) (fun i => some (b i)) i)
include hne
theorem neckCrossingVertex_treeShape_eq_some : T.neckCrossingVertex (treeShape T ch R) (fun i => some (b i)) i = some (b i) := if_neg hne
theorem footPoint_treeShape_eq_attachingPointInChart : T.footPoint (treeShape T ch R) (fun i => some (b i)) θ i = T.attachingPointInChart (ch i) (b i) := by
  rw [BubbleTree.footPoint, neckCrossingVertex_treeShape_eq_some T ch R hne]; rfl
theorem evalCoordinate_position_of_parent_eq_none (h : T.parent i = none) (m : Fin 4) :
    T.evalCoordinate M C (treeShape T ch R) (fun i => some (b i)) θ (.position i m : FrameInvariantCoordinate _ r s V) = T.attachingPointInChart (ch i) (b i) m := by
  simp only [BubbleTree.evalCoordinate, footPoint_treeShape_eq_attachingPointInChart T ch R θ hne, BubbleTree.parentInverseChart, h, Option.map_none, Option.getD_none]
theorem evalCoordinate_position_of_parent_eq_some {j : Fin T.numVertices} (h : T.parent i = some j) (m : Fin 4) :
    T.evalCoordinate M C (treeShape T ch R) (fun i => some (b i)) θ (.position i m : FrameInvariantCoordinate _ r s V) =
      ((T.localModel M C (ch i) (some (b j))).linearPart (θ.2 j)).inverse (T.attachingPointInChart (ch i) (b i) - (θ.2 j).1) m := by
  simp only [BubbleTree.evalCoordinate, footPoint_treeShape_eq_attachingPointInChart T ch R θ hne, BubbleTree.parentInverseChart, h, Option.map_some, Option.getD_some]
theorem gluingLink_treeShape_eq [Fact LeftRightMulIsDoubleCover] (z : RealFourSpace) : T.neckGaugeTransition M C (treeShape T ch R) (fun i => some (b i)) θ i z =
    star (θ.2 i).2.2.2.1 * (T.bubble (b i)).transportFromInfinity (θ.2 i).1
      (‖z‖⁻¹ • leftRightMulCLM (vertexLeftSpin T (ch i) (b i) (θ.2 i)) (vertexRightSpin T (ch i) (b i)) z) * star (T.gaugeIdentificationInChart (ch i) (b i)) *
      (T.localModel M C (ch i) (T.parentVertex (treeShape T ch R) (fun i => some (b i)) i)).radialGauge (BubbleTree.parentBasePoint (treeShape T ch R) θ i)
        (BubbleTree.parentFrame (treeShape T ch R) θ i) (T.attachingPointInChart (ch i) (b i)) := by
  simp only [BubbleTree.neckGaugeTransition, neckCrossingVertex_treeShape_eq_some T ch R hne]
  simp only [BubbleTree.localModel, leftRightMulCLM_apply_leftRightMulCLM, vertexLeftSpin, vertexRightSpin, mul_one]
end

end TreeReconstruction
end MonopoleEquations
