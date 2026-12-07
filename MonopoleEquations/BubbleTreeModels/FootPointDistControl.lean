import MonopoleEquations.BubbleTreeModels.VertexPairingDistControl
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.FootPointDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl MonopoleEquations.VertexPairingDistControl

theorem star_mul_self_and_mul_star_eq_one {p : ℍ} (h : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]
  simp

section
variable [hA : Fact LeftRightMulIsDoubleCover]
theorem leftRightMulCLM_comp_star_eq_id {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = .id ℝ RealFourSpace ∧ leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = .id ℝ RealFourSpace := by
  obtain ⟨hm, h1, -⟩ := hA.out
  constructor
  · change leftRightMulCLM p q * _ = 1
    rw [← hm, (star_mul_self_and_mul_star_eq_one hp).2, (star_mul_self_and_mul_star_eq_one hq).2, h1]
  · change leftRightMulCLM _ _ * leftRightMulCLM p q = 1
    rw [← hm, (star_mul_self_and_mul_star_eq_one hp).1, (star_mul_self_and_mul_star_eq_one hq).1, h1]
theorem inverse_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (leftRightMulCLM p q).inverse = leftRightMulCLM (star p) (star q) :=
  ContinuousLinearMap.inverse_eq (leftRightMulCLM_comp_star_eq_id hp hq).1 (leftRightMulCLM_comp_star_eq_id hp hq).2
theorem isInvertible_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse' _ _ (leftRightMulCLM_comp_star_eq_id hp hq).1 (leftRightMulCLM_comp_star_eq_id hp hq).2, rfl⟩

theorem inverse_linearPart {r s k : ℕ} {V : Type} (Λ : ChartPotentialData r s V k) (ξ : BubbleParameters r s) (h0 : ξ.2.1 ≠ 0)
    (hi : (Λ.frame ξ.1).IsInvertible) :
    (Λ.linearPart ξ).inverse = ξ.2.1⁻¹ • (leftRightMulCLM (star (ξ.2.2.1.1.1 0)) 1 ∘L (Λ.frame ξ.1).inverse) := by
  have hn := BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one ξ.2.2.1
  have hc := leftRightMulCLM_comp_star_eq_id hn (norm_one (α := ℍ))
  rw [star_one] at hc
  obtain ⟨E, hE⟩ := hi
  apply ContinuousLinearMap.inverse_eq
  · ext1 v
    have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (E.symm v)) hc.1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp [ChartPotentialData.linearPart, ← hE, this, smul_smul, h0]
  · ext1 v
    have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) hc.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp [ChartPotentialData.linearPart, ← hE, this, smul_smul, h0]
end

theorem norm_smul_comp_apply_sub_le {lam Λ La a δ R e : ℝ} {O G G' : RealFourSpace →L[ℝ] RealFourSpace} {w w' : RealFourSpace} (hl : |lam| ≤ Λ) (hO : ‖O‖ ≤ La)
    (hG : ‖G - G'‖ ≤ δ) (hw : ‖w‖ ≤ R) (hG' : ‖G'‖ ≤ a) (he : ‖w - w'‖ ≤ e) :
    ‖(lam • (O ∘L G)) w - (lam • (O ∘L G')) w'‖ ≤ Λ * (La * (δ * R + a * e)) := by
  have e1 : (lam • (O ∘L G)) w - (lam • (O ∘L G')) w' = lam • O ((G - G') w + G' (w - w')) := by
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, map_sub, map_add, smul_sub, smul_add]
    abel
  rw [e1, norm_smul, Real.norm_eq_abs]
  have h1 : ‖(G - G') w + G' (w - w')‖ ≤ δ * R + a * e :=
    (norm_add_le _ _).trans (add_le_add
      (((G - G').le_opNorm w).trans (mul_le_mul hG hw (norm_nonneg _) ((norm_nonneg _).trans hG)))
      ((G'.le_opNorm _).trans (mul_le_mul hG' he (norm_nonneg _) ((norm_nonneg _).trans hG'))))
  have h2 : ‖O ((G - G') w + G' (w - w'))‖ ≤ La * (δ * R + a * e) :=
    (O.le_opNorm _).trans (mul_le_mul hO h1 (norm_nonneg _) ((norm_nonneg _).trans hO))
  exact mul_le_mul hl h2 (norm_nonneg _) ((abs_nonneg _).trans hl)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

omit [MeasurableSpace X] in
theorem inter_closedBall_mem_nhdsWithin : F.domain ∩ closedBall x₀ 1 ∈ 𝓝[F.domain] x₀ := inter_mem self_mem_nhdsWithin
  (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))

def InverseFrameLocallyBoundedDistControlled (𝒟 : DeformationPath B) (F : DistControlledTreeFamilyData B p) (C : ChartCutoffs 𝒜) (x₀ : StandardInnerSpace F.paramDim) (a : Fin 𝒜.numCharts) (o : Option (Fin F.numVertices)) : Prop :=
  ∃ U ∈ 𝓝[F.domain] x₀, ∃ L, 0 ≤ L ∧ ∀ x ∈ U, ∀ x' ∈ U, ∀ y,
    ((F.tree x).localModel 𝒟.metric C a o).innerCutoff y ≠ 0 → ((F.tree x').localModel 𝒟.metric C a o).innerCutoff y ≠ 0 →
    (((F.tree x).localModel 𝒟.metric C a o).frame y).IsInvertible ∧ ‖(((F.tree x).localModel 𝒟.metric C a o).frame y).inverse‖ ≤ L ∧
    ‖(((F.tree x).localModel 𝒟.metric C a o).frame y).inverse - (((F.tree x').localModel 𝒟.metric C a o).frame y).inverse‖ ≤ L * dist x x'

theorem inverseFrameLocallyBoundedDistControlled_root (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : InverseFrameLocallyBoundedDistControlled 𝒟 F C x₀ a none := by
  have hQU : tsupport (C.innerCutoff a) ⊆ 𝒜.chartTarget a := (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a).trans (C.hasCompactSupport_outerCutoff a).2
  obtain ⟨L, -, hL⟩ := exists_isBoundedWithJointDistBound_frame_and_inverse hH hx₀ a (BubbleTreeContinuity.isCompact_tsupport_innerCutoff C a) hQU
  refine ⟨_, inter_closedBall_mem_nhdsWithin, L, hL.1, fun x hx x' hx' y hy _ => ?_⟩
  have hyQ : y ∈ tsupport (C.innerCutoff a) := subset_tsupport _ hy
  exact ⟨((𝒟.metric (F.time x)).frame_isSmoothOn a).isInvertible y (hQU hyQ), hL.2.1 x hx y hyQ, hL.norm_sub_le_mul_dist_of_mem hx hx' hyQ⟩

theorem isVertexInCutoffSupport_of_innerCutoff_ne_zero {x : StandardInnerSpace F.paramDim} {a : Fin 𝒜.numCharts} {v : Fin F.numVertices} {y : RealFourSpace}
    (hρ : ((F.tree x).localModel 𝒟.metric C a (some v)).innerCutoff y ≠ 0) : IsVertexInCutoffSupport F C x a v := by
  simp only [BubbleTree.localModel] at hρ
  split_ifs at hρ with h
  · exact ⟨h, hρ⟩
  · exact absurd rfl hρ

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem inverseFrameLocallyBoundedDistControlled_vertex [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts)
    (v : Fin F.numVertices) : InverseFrameLocallyBoundedDistControlled 𝒟 F C x₀ a (some v) := by
  obtain ⟨La, hLa0, hLa, hLa'⟩ := exists_norm_leftRightMulCLM_le_and_norm_sub_le
  obtain ⟨U, hU, Lk, hLk⟩ := exists_mem_nhdsWithin_norm_liftedTransition_sub_le hH C hx₀ a v
  refine ⟨U ∩ F.domain, inter_mem hU self_mem_nhdsWithin, max La (La * Lk), le_max_of_le_left hLa0,
    fun x hx x' hx' y hy hy' => ?_⟩
  set κ := fun x => F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v) with hκ
  have hu := SampleFunctionalBounds.norm_eq_one_of_mem_unitary_spinGaugeMonoid (liftedTransition_vertexChartPoint_mem_unitary hH hx.2 (isVertexInCutoffSupport_of_innerCutoff_ne_zero hy))
  have hu' := SampleFunctionalBounds.norm_eq_one_of_mem_unitary_spinGaugeMonoid (liftedTransition_vertexChartPoint_mem_unitary hH hx'.2 (isVertexInCutoffSupport_of_innerCutoff_ne_zero hy'))
  have s1 : ∀ {q : ℍ}, ‖q‖ = 1 → ‖star q‖ ≤ 1 := fun h => by rw [Quaternion.norm_star]; exact h.le
  show (leftRightMulCLM (1 * (κ x).1) (1 * (κ x).2.1)).IsInvertible ∧ ‖(leftRightMulCLM (1 * (κ x).1) (1 * (κ x).2.1)).inverse‖ ≤ _ ∧
    ‖(leftRightMulCLM (1 * (κ x).1) (1 * (κ x).2.1)).inverse - (leftRightMulCLM (1 * (κ x').1) (1 * (κ x').2.1)).inverse‖ ≤ _
  simp only [one_mul]
  rw [inverse_leftRightMulCLM hu.1 hu.2.1, inverse_leftRightMulCLM hu'.1 hu'.2.1]
  refine ⟨isInvertible_leftRightMulCLM hu.1 hu.2.1, (hLa _ _ (s1 hu.1) (s1 hu.2.1)).trans (le_max_left _ _), ?_⟩
  refine (hLa' _ _ _ _ (s1 hu.1) (s1 hu.2.1) (s1 hu'.1) (s1 hu'.2.1)).trans ?_
  have hk := (hLk x hx.1 x' hx'.1 (isVertexInCutoffSupport_of_innerCutoff_ne_zero hy) (isVertexInCutoffSupport_of_innerCutoff_ne_zero hy')).1
  have h2 : ‖(star (κ x).1, star (κ x).2.1) - (star (κ x').1, star (κ x').2.1)‖ ≤ ‖κ x - κ x'‖ := by
    rw [Prod.mk_sub_mk, ← star_sub, ← star_sub, Prod.norm_def, Quaternion.norm_star, Quaternion.norm_star]
    exact max_le (norm_fst_le (κ x - κ x')) ((norm_fst_le (κ x - κ x').2).trans (norm_snd_le (κ x - κ x')))
  calc La * _ ≤ La * (Lk * dist x x') := mul_le_mul_of_nonneg_left (h2.trans hk) hLa0
    _ = La * Lk * dist x x' := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem inverseFrameLocallyBoundedDistControlled_all [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts)
    (o : Option (Fin F.numVertices)) : InverseFrameLocallyBoundedDistControlled 𝒟 F C x₀ a o := by
  cases o with
  | none => exact inverseFrameLocallyBoundedDistControlled_root hH hx₀ C a
  | some v => exact inverseFrameLocallyBoundedDistControlled_vertex hH hx₀ C a v

omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem footPoint_eq_of_eq_parent {N k : ℕ} (T : BubbleTree B N k) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)
    (i : Fin σ.numNodes) (hc : as i = (σ.parent i).bind as) : T.footPoint σ as θ i = (θ.2 i).1 := by
  have h : T.neckCrossingVertex σ as i = none := if_pos hc
  unfold BubbleTree.footPoint; rw [h]; rfl
omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem footPoint_eq_of_eq_none {N k : ℕ} (T : BubbleTree B N k) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)
    (i : Fin σ.numNodes) (hi : as i = none) : T.footPoint σ as θ i = (θ.2 i).1 := by
  have h : T.neckCrossingVertex σ as i = none := by
    by_cases hc : as i = (σ.parent i).bind as
    · exact if_pos hc
    · exact (if_neg hc).trans hi
  unfold BubbleTree.footPoint; rw [h]; rfl
omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem footPoint_eq_attachingPointInChart {N k : ℕ} (T : BubbleTree B N k) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)
    (i : Fin σ.numNodes) (hc : as i ≠ (σ.parent i).bind as) {c : Fin T.numVertices} (hi : as i = some c) :
    T.footPoint σ as θ i = T.attachingPointInChart (σ.chartIndex i) c := by
  have h : T.neckCrossingVertex σ as i = some c := (if_neg hc).trans hi
  unfold BubbleTree.footPoint; rw [h]; rfl
omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem evalCoordinate_position_of_parent_eq_none {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (i : Fin σ.numNodes) (m : Fin 4) (hp : σ.parent i = none) :
    T.evalCoordinate M C σ as θ (.position i m) = T.footPoint σ as θ i m := by
  simp only [BubbleTree.evalCoordinate, BubbleTree.parentInverseChart, hp, Option.map_none, Option.getD_none]
omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem evalCoordinate_position_of_parent_eq_some {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (i : Fin σ.numNodes) (m : Fin 4) {j : Fin σ.numNodes}
    (hp : σ.parent i = some j) : T.evalCoordinate M C σ as θ (.position i m) =
      ((T.localModel M C (σ.chartIndex i) (as j)).linearPart (θ.2 j)).inverse (T.footPoint σ as θ i - (θ.2 j).1) m := by
  simp only [BubbleTree.evalCoordinate, BubbleTree.parentInverseChart, hp, Option.map_some, Option.getD_some]

def FootPointLocallyBoundedDistControlled (𝒟 : DeformationPath B) (F : DistControlledTreeFamilyData B p) (ε₀ : ℝ) (C : ChartCutoffs 𝒜) (x₀ : StandardInnerSpace F.paramDim) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin F.numVertices)) (K : Set (σ.ParameterSpace r s)) (i : Fin σ.numNodes) : Prop :=
  ∃ U ∈ 𝓝[F.domain] x₀, ∃ L, 0 ≤ L ∧ ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K,
    (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → (F.tree x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
    ‖(F.tree x).footPoint σ as θ i‖ ≤ L ∧ ‖(F.tree x).footPoint σ as θ i - (F.tree x').footPoint σ as θ i‖ ≤ L * dist x x'

theorem footPointLocallyBoundedDistControlled_all [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (hK : IsCompact K) (i : Fin σ.numNodes) :
    FootPointLocallyBoundedDistControlled 𝒟 F ε₀ C x₀ σ as K i := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_bound_basePoint_scale_of_isCompact hK i
  have triv : (∀ x θ, (F.tree x).footPoint σ as θ i = (θ.2 i).1) → FootPointLocallyBoundedDistControlled 𝒟 F ε₀ C x₀ σ as K i := fun e =>
    ⟨univ, univ_mem, Λ, hΛ0, fun x _ x' _ θ hθ _ _ => by
      rw [e x, e x', sub_self, norm_zero]; exact ⟨(hΛ θ hθ).1, by positivity⟩⟩
  by_cases hc : as i = (σ.parent i).bind as
  · exact triv fun x θ => footPoint_eq_of_eq_parent (F.tree x) σ as θ i hc
  cases hi : as i with
  | none => exact triv fun x θ => footPoint_eq_of_eq_none (F.tree x) σ as θ i hi
  | some c =>
    have e : ∀ x θ, (F.tree x).footPoint σ as θ i = (F.tree x).attachingPointInChart (σ.chartIndex i) c := fun x θ =>
      footPoint_eq_attachingPointInChart (F.tree x) σ as θ i hc hi
    cases hp : F.parent c with
    | none =>
      have e2 : ∀ x, (F.tree x).attachingPointInChart (σ.chartIndex i) c = 𝒜.chart (σ.chartIndex i) (F.basePoint x c) := fun x => if_pos hp
      obtain ⟨U, hU, Lk, hLk⟩ := exists_mem_nhdsWithin_norm_liftedTransition_sub_le hH C hx₀ (σ.chartIndex i) c
      obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_isCompact_of_continuousOn (f := fun u : RealFourSpace => u) (BubbleTreeContinuity.isCompact_tsupport_innerCutoff C (σ.chartIndex i)) continuousOn_id
      refine ⟨U, hU, max R Lk, le_max_of_le_left hR0, fun x hx x' hx' θ hθ hw hw' => ?_⟩
      have nok : ∀ x, (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → IsVertexInCutoffSupport F C x (σ.chartIndex i) c := fun x hw => by
        have hρ := ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1
        rw [hi] at hρ
        exact isVertexInCutoffSupport_of_innerCutoff_ne_zero hρ
      rw [e, e, e2, e2]
      exact ⟨(hR _ (subset_tsupport _ (nok x hw).2)).trans (le_max_left _ _),
        ((hLk x hx x' hx' (nok x hw) (nok x' hw')).2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
    | some u =>
      have e2 : ∀ x, (F.tree x).attachingPointInChart (σ.chartIndex i) c = F.attachPoint x c := fun x =>
        if_neg (by rw [show (F.tree x).parent c = F.parent c from rfl, hp]; simp)
      obtain ⟨L, hL0, hL⟩ := exists_abs_time_sub_le_mul_dist hH
      refine ⟨_, inter_closedBall_mem_nhdsWithin, ‖F.attachPoint x₀ c‖ + L, by positivity, fun x hx x' hx' θ _ _ _ => ?_⟩
      rw [e, e, e2, e2]
      have h1 := (hL x hx.1 x₀ hx₀).2 c
      have h2 : dist x x₀ ≤ 1 := hx.2
      refine ⟨?_, ((hL x hx.1 x' hx'.1).2 c).trans
        (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (F.attachPoint x₀ c)]) dist_nonneg)⟩
      have h3 := norm_le_norm_add_norm_sub' (F.attachPoint x c) (F.attachPoint x₀ c)
      nlinarith

end MonopoleEquations.FootPointDistControl

namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.VertexPairingDistControl MonopoleEquations.FootPointDistControl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}
  [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem coordinateLocallyDistControlled_position [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (hσ : σ.IsAdmissible) (hK : IsCompact K)
    (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) (i : Fin σ.numNodes) (m : Fin 4) :
    CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.position i m) := by
  obtain ⟨U, hU, L, hL0, hL⟩ := footPointLocallyBoundedDistControlled_all (C := C) (as := as) hH hx₀ hK i
  cases hp : σ.parent i with
  | none =>
    refine ⟨U, hU, L, fun x hx x' hx' θ hθ hw hw' => ?_⟩
    have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.position i m) = (F.tree x).footPoint σ as θ i m := fun x =>
      evalCoordinate_position_of_parent_eq_none (F.tree x) 𝒟.metric C σ as θ i m hp
    rw [e, e, ← PiLp.sub_apply, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ m).trans (hL x hx x' hx' θ hθ hw hw').2
  | some j =>
    obtain ⟨-, hch⟩ := hσ.2 i j hp
    obtain ⟨U2, hU2, L2, hL20, hL2⟩ := inverseFrameLocallyBoundedDistControlled_all (𝒟 := 𝒟) hH hx₀ C (σ.chartIndex i) (as j)
    obtain ⟨La, hLa0, hLa, -⟩ := exists_norm_leftRightMulCLM_le_and_norm_sub_le
    obtain ⟨Λ, hΛ0, hΛ⟩ := exists_bound_basePoint_scale_of_isCompact hK j
    obtain ⟨Λi, hΛi0, hΛi⟩ := exists_norm_le_of_isCompact_of_continuousOn (f := fun θ : σ.ParameterSpace r s => ((θ.2 j).2.1)⁻¹) hK
      (ContinuousOn.inv₀ (by fun_prop) fun θ hθ => (hKp θ hθ j).ne')
    refine ⟨U ∩ U2, inter_mem hU hU2, Λi * (La * (L2 * (L + Λ) + L2 * L)),
      fun x hx x' hx' θ hθ hw hw' => ?_⟩
    have hρ : ∀ x, (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
        ((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (as j)).innerCutoff (θ.2 j).1 ≠ 0 := fun x hw => by
      rw [hch]; exact ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 j).1
    have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.position i m) =
        (((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (as j)).linearPart (θ.2 j)).inverse
          ((F.tree x).footPoint σ as θ i - (θ.2 j).1) m := fun x =>
      evalCoordinate_position_of_parent_eq_some (F.tree x) 𝒟.metric C σ as θ i m hp
    obtain ⟨i1, -, d1⟩ := hL2 x hx.2 x' hx'.2 _ (hρ x hw) (hρ x' hw')
    obtain ⟨i2, b2, -⟩ := hL2 x' hx'.2 x hx.2 _ (hρ x' hw') (hρ x hw)
    obtain ⟨f1, f2⟩ := hL x hx.1 x' hx'.1 θ hθ hw hw'
    rw [e, e, inverse_linearPart _ _ (hKp θ hθ j).ne' i1, inverse_linearPart _ _ (hKp θ hθ j).ne' i2, ← PiLp.sub_apply,
      ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ m).trans ?_
    refine (norm_smul_comp_apply_sub_le (Λ := Λi) (La := La) (δ := L2 * dist x x') (R := L + Λ) (a := L2)
      (e := L * dist x x') ?_ ?_ d1 ?_ b2 ?_).trans (le_of_eq (by ring))
    · rw [← Real.norm_eq_abs]; exact hΛi θ hθ
    · exact hLa _ _ (by rw [Quaternion.norm_star]; exact (BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one _).le) (by simp)
    · exact (norm_sub_le _ _).trans (add_le_add f1 (hΛ θ hθ).1)
    · rw [sub_sub_sub_cancel_right]; exact f2

end MonopoleEquations.CoordinateDistControl
