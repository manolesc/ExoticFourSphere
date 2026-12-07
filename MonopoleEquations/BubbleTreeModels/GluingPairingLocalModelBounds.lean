import MonopoleEquations.BubbleTreeModels.ChartPairingDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.GluingPairingDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl

theorem norm_smul_sub_smul_le_of_abs_sub_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a a' e B : ℝ} {X X' : W}
    (h1 : |a - a'| ≤ e) (h2 : |a'| ≤ 1) (hX : a ≠ 0 → ‖X‖ ≤ 1) (hX' : a' ≠ 0 → ‖X'‖ ≤ 1)
    (hB : a ≠ 0 → a' ≠ 0 → ‖X - X'‖ ≤ B) (hB0 : 0 ≤ B) : ‖a • X - a' • X'‖ ≤ e + B := by
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  by_cases h : a = 0
  · by_cases h' : a' = 0
    · simp [h, h']; positivity
    · rw [h, zero_sub, abs_neg] at h1
      rw [h, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      nlinarith [hX' h', abs_nonneg a', norm_nonneg X']
  · by_cases h' : a' = 0
    · rw [h', sub_zero] at h1
      rw [h', zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      nlinarith [hX h, abs_nonneg a, norm_nonneg X]
    · have e1 : a • X - a' • X' = (a - a') • X + a' • (X - X') := by
        rw [sub_smul, smul_sub]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul h1 (hX h) (norm_nonneg _) he
      have := mul_le_mul h2 (hB h h') (norm_nonneg _) zero_le_one
      linarith

theorem exists_norm_segmentParallelTransport_sub_le [Fact SegmentParallelTransportProperties] {r s d : ℕ} {A : StandardInnerSpace d → GaugePotential r s} {S : Set (StandardInnerSpace d)} {Q : Set RealFourSpace}
    (hQ : Convex ℝ Q) (hQc : IsCompact Q) {L : ℝ} (hL : IsBoundedWithJointDistBound A S Q L)
    (hc : ∀ x ∈ S, ContinuousOn (A x) Q) : ∃ Lp, 0 ≤ Lp ∧ ∀ x ∈ S, ∀ x' ∈ S, ∀ p ∈ Q,
      (∀ q ∈ Q, segmentParallelTransport (A x) p q ∈ unitary (GaugeAmbientAlgebra r s)) ∧ ∀ q ∈ Q, ∀ q' ∈ Q,
      ‖segmentParallelTransport (A x) p q - segmentParallelTransport (A x') p q'‖ ≤ Lp * (dist x x' + ‖q - q'‖) := by
  obtain ⟨Dm, hD⟩ := exists_norm_sub_le_of_isCompact hQc
  have hL0 := hL.1
  refine ⟨8 * (|Dm| * L + L), by positivity, fun x hx x' hx' p hp => ⟨fun q hq =>
    segmentParallelTransport_mem_unitary ((hc x hx).mono (hQ.segment_subset hp hq)), fun q hq q' hq' => ?_⟩⟩
  have h := (norm_segmentParallelTransport_sub_le_of_convex hQ (hc x hx) (hc x' hx') (δ := L * dist x x') (Dm := |Dm|) hL.1
    (fun u hu u' hu' => (hL.2.2 x hx x' hx' u hu u' hu').trans (le_of_eq (by ring)))
    (fun u hu => hL.2.1 x' hx' u hu) (fun u hu u' hu' => (hD u hu u' hu').trans (le_abs_self _))
    hp hq hp hq').1
  simp only [sub_self, norm_zero, zero_add] at h
  refine h.trans ?_
  have := mul_nonneg hL0 (dist_nonneg (x := x) (y := x'))
  nlinarith

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c p => by ext <;> simp }
def quaternionCoordCLM (m : Fin 4) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => quaternionCoords p m
    map_add' := fun p q => by fin_cases m <;> simp [quaternionCoords]
    map_smul' := fun c p => by fin_cases m <;> simp [quaternionCoords] }
theorem contDiff_leftRightMulCLM : ContDiff ℝ 1 (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  refine (contDiff_piLp 2).2 fun m => ?_
  have e : (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2 v m) = fun pq => ∑ n, quaternionCoordCLM m (pq.1 * quaternionBasis n * star pq.2) * v n := by
    funext pq; simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoordCLM, piLpCLM]
  rw [e]
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ contDiff_const
  exact (quaternionCoordCLM m).contDiff.comp ((contDiff_fst.mul contDiff_const).mul (quaternionStarCLM.contDiff.comp contDiff_snd))

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}

omit [MeasurableSpace X] in
theorem isVertexInCutoffSupport_of_innerCutoff_ne_zero {x : StandardInnerSpace F.paramDim} {a : Fin 𝒜.numCharts} {v : Fin F.numVertices} {y : RealFourSpace}
    (h : ((F.tree x).localModel 𝒟.metric C a (some v)).innerCutoff y ≠ 0) : IsVertexInCutoffSupport F C x a v := by
  simp only [BubbleTree.localModel] at h
  by_cases hv : (F.tree x).basePoint v ∈ (𝒜.chart a).source
  · rw [if_pos hv] at h; exact ⟨hv, h⟩
  · exact (h (if_neg hv)).elim

theorem inter_closedBall_mem_nhdsWithin : F.domain ∩ closedBall x₀ 1 ∈ 𝓝[F.domain] x₀ := inter_mem self_mem_nhdsWithin
  (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))

theorem exists_localModel_potential_bounds [Fact SegmentParallelTransportProperties] [Fact FieldStrengthPullbackNaturality] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts)
    (o : Option (Fin F.numVertices)) (R : ℝ) : ∃ (Q : Set RealFourSpace) (rt : RealFourSpace → ℝ) (L : ℝ), 0 ≤ L ∧ (∀ u, |rt u| ≤ 1) ∧
      (∀ u u', |rt u - rt u'| ≤ L * ‖u - u'‖) ∧ (∀ u, rt u ≠ 0 → ‖u‖ ≤ R → u ∈ Q) ∧
      (∀ x, ((F.tree x).localModel 𝒟.metric C a o).outerCutoff = rt) ∧
      (∀ x u, ((F.tree x).localModel 𝒟.metric C a o).innerCutoff u ≠ 0 → ‖u‖ ≤ R → u ∈ Q) ∧
      ∀ x ∈ F.domain ∩ closedBall x₀ 1, ∀ x' ∈ F.domain ∩ closedBall x₀ 1, ∀ y ∈ Q,
        (∀ q ∈ Q, segmentParallelTransport ((F.tree x).localModel 𝒟.metric C a o).potential y q ∈ unitary (GaugeAmbientAlgebra r s)) ∧ ∀ q ∈ Q, ∀ q' ∈ Q,
        ‖segmentParallelTransport ((F.tree x).localModel 𝒟.metric C a o).potential y q - segmentParallelTransport ((F.tree x').localModel 𝒟.metric C a o).potential y q'‖ ≤
          L * (dist x x' + ‖q - q'‖) := by
  cases o with
  | none =>
    obtain ⟨Kq, hKc, hKcv, hsub, hKU⟩ := exists_isCompact_convex_superset_subset (isOpen_chartTarget a) (hS.hasConvexCharts a) (C.hasCompactSupport_outerCutoff a).1.isCompact (tsupport_outerCutoff_subset_chartTarget C a)
    obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_coordinatePotential hH hx₀ a hKc hKcv hKU
    obtain ⟨Lr, hLr0, hLr⟩ := exists_abs_outerCutoff_sub_le C a
    obtain ⟨Lp, hLp0, hLp⟩ := exists_norm_segmentParallelTransport_sub_le hKcv hKc hL fun x hx => (BubbleTreeContinuity.contDiffOn_coordinatePotential
      ((𝒟.metric (F.time x)).frame_isSmoothOn a) ((hH.tree_isAdmissible x hx.1).isSolution.isSmoothConfiguration.isConnection.smooth a)).continuousOn.mono hKU
    refine ⟨Kq, C.outerCutoff a, max Lr Lp, le_max_of_le_left hLr0, abs_outerCutoff_le_one C a, fun u u' => (hLr u u').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      fun u hu _ => hsub (subset_tsupport _ hu), fun _ => rfl,
      fun x u hu _ => hsub (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a (subset_tsupport _ hu)),
      fun x hx x' hx' y hy => ⟨(hLp x hx x' hx' y hy).1, fun q hq q' hq' => ?_⟩⟩
    exact ((hLp x hx x' hx' y hy).2 q hq q' hq').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  | some v =>
    obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_vertexPotential hH hx₀ v (isCompact_closedBall (0 : RealFourSpace) R) (convex_closedBall _ _)
    obtain ⟨Lp, hLp0, hLp⟩ := exists_norm_segmentParallelTransport_sub_le (convex_closedBall _ _) (isCompact_closedBall (0 : RealFourSpace) R) hL
      fun x hx => ((hH.tree_isAdmissible x hx.1).bubble_isInstanton v).contDiff_potential.continuous.continuousOn
    exact ⟨closedBall 0 R, fun _ => 1, Lp, hLp0, fun _ => by simp, fun u u' => by simp; positivity,
      fun u _ hu => mem_closedBall_zero_iff.2 hu, fun _ => rfl, fun _ u _ hu => mem_closedBall_zero_iff.2 hu, hLp⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exists_localModel_frame_bounds [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts)
    (o : Option (Fin F.numVertices)) : ∃ U ∈ 𝓝[F.domain] x₀, U ⊆ F.domain ∩ closedBall x₀ 1 ∧ ∃ L, 0 ≤ L ∧ ∀ x ∈ U, ∀ x' ∈ U, ∀ y,
      ((F.tree x).localModel 𝒟.metric C a o).innerCutoff y ≠ 0 → ((F.tree x').localModel 𝒟.metric C a o).innerCutoff y ≠ 0 →
      ‖((F.tree x).localModel 𝒟.metric C a o).frame y‖ ≤ L ∧
      ‖((F.tree x).localModel 𝒟.metric C a o).frame y - ((F.tree x').localModel 𝒟.metric C a o).frame y‖ ≤ L * dist x x' := by
  cases o with
  | none =>
    obtain ⟨L, hL, -⟩ := exists_isBoundedWithJointDistBound_frame_and_inverse hH hx₀ a (BubbleTreeContinuity.isCompact_tsupport_innerCutoff C a)
      ((BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a).trans (tsupport_outerCutoff_subset_chartTarget C a))
    exact ⟨_, inter_closedBall_mem_nhdsWithin, subset_rfl, L, hL.1, fun x hx x' hx' y h _ =>
      ⟨hL.2.1 x hx y (subset_tsupport _ h), hL.norm_sub_le_mul_dist_of_mem hx hx' (subset_tsupport _ h)⟩⟩
  | some v =>
    obtain ⟨U, hU, Lk, hLk⟩ := exists_mem_nhdsWithin_norm_liftedTransition_sub_le hH C hx₀ a v
    obtain ⟨La, hLa0, hLa⟩ := exists_norm_sub_le_mul_of_contDiffOn_of_isCompact isOpen_univ contDiff_leftRightMulCLM.contDiffOn
      (isCompact_closedBall (0 : ℍ × ℍ) 1) (subset_univ _)
    refine ⟨U ∩ (F.domain ∩ closedBall x₀ 1), inter_mem hU inter_closedBall_mem_nhdsWithin, inter_subset_right, max 1 (La * |Lk|),
      by positivity, fun x hx x' hx' y h h' => ⟨?_, ?_⟩⟩
    · refine le_max_of_le_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_)
      exact (BubbleTreeContinuity.norm_localModel_frame_apply_vertex C (hH.tree_isAdmissible x hx.2.1) (isVertexInCutoffSupport_of_innerCutoff_ne_zero h).1 y w).le.trans (one_mul _).ge
    · have mem : ∀ {x}, x ∈ F.domain → IsVertexInCutoffSupport F C x a v → ((F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v)).1,
          (F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v)).2.1) ∈ closedBall (0 : ℍ × ℍ) 1 := fun hx hn => by
        have hu := liftedTransition_vertexChartPoint_mem_unitary hH hx hn
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        exact max_le (BubbleTreeContinuity.norm_eq_one_of_star_mul_self_eq_one (congrArg Prod.fst hu.1)).le
          (BubbleTreeContinuity.norm_eq_one_of_star_mul_self_eq_one (congrArg (fun x => x.2.1) hu.1)).le
      have e := hLa _ (mem hx.2.1 (isVertexInCutoffSupport_of_innerCutoff_ne_zero h)) _ (mem hx'.2.1 (isVertexInCutoffSupport_of_innerCutoff_ne_zero h'))
      have k := (hLk x hx.1 x' hx'.1 (isVertexInCutoffSupport_of_innerCutoff_ne_zero h) (isVertexInCutoffSupport_of_innerCutoff_ne_zero h')).1
      have e0 : ∀ x, ((F.tree x).localModel 𝒟.metric C a (some v)).frame y = leftRightMulCLM (F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v)).1
          (F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v)).2.1 := fun x => by
        show leftRightMulCLM (1 * _) (1 * _) = _
        rw [one_mul, one_mul]; rfl
      refine (le_of_eq (congrArg₂ (fun a b => ‖a - b‖) (e0 x) (e0 x'))).trans (e.trans ?_)
      set κ := F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v)
      set κ' := F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x' v)
      have k2 : ‖(κ.1, κ.2.1) - (κ'.1, κ'.2.1)‖ ≤ ‖κ - κ'‖ := by
        rw [Prod.norm_def]
        exact max_le (norm_fst_le (κ - κ')) ((norm_fst_le (κ - κ').2).trans (norm_snd_le (κ - κ')))
      have hd := dist_nonneg (x := x) (y := x')
      calc _ ≤ La * (|Lk| * dist x x') := mul_le_mul_of_nonneg_left (k2.trans (k.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) hd))) hLa0
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd

end MonopoleEquations.GluingPairingDistControl
