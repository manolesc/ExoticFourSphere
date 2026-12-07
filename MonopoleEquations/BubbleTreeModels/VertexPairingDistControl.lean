import MonopoleEquations.BubbleTreeModels.ChartPairingDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.VertexPairingDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c p => by ext <;> simp }
def quaternionCoordCLM (m : Fin 4) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => quaternionCoords p m
    map_add' := fun p q => by fin_cases m <;> simp [quaternionCoords]
    map_smul' := fun c p => by fin_cases m <;> simp [quaternionCoords] }
theorem contDiff_leftRightMulCLM : ContDiff ℝ ∞ (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  refine (contDiff_piLp 2).2 fun m => ?_
  have e : (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2 v m) = fun pq => ∑ n, quaternionCoordCLM m (pq.1 * quaternionBasis n * star pq.2) * v n := by
    funext pq; simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoordCLM, piLpCLM]
  rw [e]
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ contDiff_const
  exact (quaternionCoordCLM m).contDiff.comp ((contDiff_fst.mul contDiff_const).mul (quaternionStarCLM.contDiff.comp contDiff_snd))

theorem exists_norm_leftRightMulCLM_le_and_norm_sub_le : ∃ La : ℝ, 0 ≤ La ∧ (∀ p q : ℍ, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖leftRightMulCLM p q‖ ≤ La) ∧
    ∀ p q p' q' : ℍ, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖p'‖ ≤ 1 → ‖q'‖ ≤ 1 →
      ‖leftRightMulCLM p q - leftRightMulCLM p' q'‖ ≤ La * ‖(p, q) - (p', q')‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_sub_le_mul_of_contDiffOn_of_isCompact isOpen_univ (contDiff_leftRightMulCLM.contDiffOn.of_le (by simp))
    (isCompact_closedBall (0 : ℍ × ℍ) 1) (subset_univ _)
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompact_of_continuousOn (isCompact_closedBall (0 : ℍ × ℍ) 1) contDiff_leftRightMulCLM.continuous.continuousOn
  have mem : ∀ p q : ℍ, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → (p, q) ∈ closedBall (0 : ℍ × ℍ) 1 := fun p q hp hq => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le hp hq
  exact ⟨max L M, by positivity, fun p q hp hq => (hM _ (mem p q hp hq)).trans (le_max_right _ _),
    fun p q p' q' hp hq hp' hq' => (hL _ (mem p q hp hq) _ (mem p' q' hp' hq')).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

theorem norm_smul_comp_apply_le {lam Λ a b R : ℝ} {E O : RealFourSpace →L[ℝ] RealFourSpace} {z : RealFourSpace} (hl : |lam| ≤ Λ) (hE : ‖E‖ ≤ a) (hO : ‖O‖ ≤ b)
    (hz : ‖z‖ ≤ R) : ‖(lam • (E ∘L O)) z‖ ≤ Λ * (a * (b * R)) := by
  rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.comp_apply]
  have h1 : ‖O z‖ ≤ b * R := (O.le_opNorm z).trans (mul_le_mul hO hz (norm_nonneg _) ((norm_nonneg _).trans hO))
  have h2 : ‖E (O z)‖ ≤ a * (b * R) :=
    (E.le_opNorm _).trans (mul_le_mul hE h1 (norm_nonneg _) ((norm_nonneg _).trans hE))
  exact mul_le_mul hl h2 (norm_nonneg _) ((abs_nonneg _).trans hl)

theorem norm_add_smul_comp_sub_le {lam Λ a b R : ℝ} {E E' O : RealFourSpace →L[ℝ] RealFourSpace} (y : RealFourSpace) {z : RealFourSpace} (hl : |lam| ≤ Λ) (hE : ‖E - E'‖ ≤ a)
    (hO : ‖O‖ ≤ b) (hz : ‖z‖ ≤ R) :
    ‖(y + (lam • (E ∘L O)) z) - (y + (lam • (E' ∘L O)) z)‖ ≤ Λ * (a * (b * R)) := by
  have e : (y + (lam • (E ∘L O)) z) - (y + (lam • (E' ∘L O)) z) = (lam • ((E - E') ∘L O)) z := by
    simp [smul_sub]
  rw [e]; exact norm_smul_comp_apply_le hl hE hO hz

variable {r s : ℕ}

theorem dist_parallelTransportIntegrand_le_of_no_cutoff [Fact SegmentParallelTransportProperties] {Q : Set RealFourSpace} (hQ : Convex ℝ Q) {A A' : GaugePotential r s} (hAc : ContinuousOn A Q)
    (hAc' : ContinuousOn A' Q) {δ LA M Dm : ℝ} (hLA : 0 ≤ LA)
    (hA : ∀ u ∈ Q, ∀ u' ∈ Q, ‖A u - A' u'‖ ≤ δ + LA * ‖u - u'‖) (hM : ∀ u ∈ Q, ‖A' u‖ ≤ M)
    (hD : ∀ u ∈ Q, ∀ u' ∈ Q, ‖u - u'‖ ≤ Dm) {y : RealFourSpace} (hy : y ∈ Q)
    (g : GaugeGroup r s) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (w w' : RealFourSpace × RealFourSpace) (m1 : w.1 ∈ Q) (m2 : w.2 ∈ Q) (m1' : w'.1 ∈ Q)
    (m2' : w'.2 ∈ Q) {ε : ℝ} (hε : ‖w.1 - w'.1‖ + ‖w.2 - w'.2‖ ≤ ε) :
    |parallelTransportIntegrand A (fun _ => 1) y g ℓ w - parallelTransportIntegrand A' (fun _ => 1) y g ℓ w'| ≤
      ‖ℓ‖ * (3 * (8 * (Dm * (δ + LA * ε) + ε * M))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hD0 : 0 ≤ Dm := (norm_nonneg _).trans (hD y hy y hy)
  set B := 8 * (Dm * (δ + LA * ε) + ε * M) with hB
  have mono : ∀ e, e ≤ ε → 8 * (Dm * (δ + LA * e) + e * M) ≤ B := fun e he => by
    have := mul_le_mul_of_nonneg_left he hLA
    have := mul_le_mul_of_nonneg_left this hD0
    have := mul_le_mul_of_nonneg_right he hM0
    simp only [hB]; nlinarith
  have d1 := norm_segmentParallelTransport_sub_le_of_convex hQ hAc hAc' hLA hA hM hD hy m2 hy m2'
  have d2 := norm_segmentParallelTransport_sub_le_of_convex hQ hAc hAc' hLA hA hM hD m1 m2 m1' m2'
  have d3 := norm_segmentParallelTransport_sub_le_of_convex hQ hAc hAc' hLA hA hM hD hy m1 hy m1'
  simp only [sub_self, norm_zero, zero_add] at d1 d3
  have b1 := d1.1.trans (mono _ (by linarith [norm_nonneg (w.1 - w'.1)]))
  have b2 := d2.1.trans (mono _ hε)
  have b3 := d3.1.trans (mono _ (by linarith [norm_nonneg (w.2 - w'.2)]))
  have h3 := norm_mul_mul_sub_mul_mul_le_of_mem_unitary (Unitary.star_mem (mul_mem d1.2.1 g.2)) d2.2.1 (mul_mem d3.2.1 g.2)
    (Unitary.star_mem (mul_mem d1.2.2 g.2)) d2.2.2 (mul_mem d3.2.2 g.2)
  have s1 := norm_star_mul_sub_star_mul_le (a := segmentParallelTransport A y w.2) (b := segmentParallelTransport A' y w'.2) (norm_gaugeGroup_coe_le_one g)
  have s3 := norm_sub_mul_right_le_of_norm_le_one (a := segmentParallelTransport A y w.1) (b := segmentParallelTransport A' y w'.1) (norm_gaugeGroup_coe_le_one g)
  simp only [parallelTransportIntegrand, one_mul]
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))

def samplePointPair (y : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (w : RealFourSpace × RealFourSpace) : RealFourSpace × RealFourSpace := (y + L w.1, y + L w.2)

theorem continuous_samplePointPair (y : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) : Continuous (samplePointPair y L) := by unfold samplePointPair; fun_prop

theorem exists_norm_le_of_mem_tsupport {φ : RealFourSpace × RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) : ∃ R, 0 ≤ R ∧ ∀ w ∈ tsupport φ, ‖w.1‖ ≤ R ∧ ‖w.2‖ ≤ R := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_isCompact_of_continuousOn (f := fun w : RealFourSpace × RealFourSpace => w) hφ.2.isCompact continuousOn_id
  exact ⟨R, hR0, fun w hw => ⟨(norm_fst_le w).trans (hR w hw), (norm_snd_le w).trans (hR w hw)⟩⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

omit [MeasurableSpace X] in
theorem exists_bound_basePoint_scale_of_isCompact (hK : IsCompact K) (i : Fin σ.numNodes) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ θ ∈ K, ‖(θ.2 i).1‖ ≤ Λ ∧ |(θ.2 i).2.1| ≤ Λ := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_isCompact_of_continuousOn (f := fun θ : σ.ParameterSpace r s => ((θ.2 i).1, (θ.2 i).2.1)) hK (by fun_prop)
  exact ⟨R, hR0, fun θ hθ => ⟨(norm_fst_le ((θ.2 i).1, (θ.2 i).2.1)).trans (hR θ hθ),
    (norm_snd_le ((θ.2 i).1, (θ.2 i).2.1)).trans (hR θ hθ)⟩⟩

theorem coordinateLocallyDistControlled_vertexPairing_root [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀)
    (hx₀ : x₀ ∈ F.domain) (hK : IsCompact K) (i : Fin σ.numNodes) (hi : as i = none) (φ : RealFourSpace × RealFourSpace → ℝ)
    (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (hφ : IsSmoothTestFunction φ) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.vertexPairing i φ ℓ) := by
  set a := σ.chartIndex i with ha
  obtain ⟨Kq, hKc, hKcv, hsub, hKU⟩ := exists_isCompact_convex_superset_subset (isOpen_chartTarget a) (hS.hasConvexCharts a) (C.hasCompactSupport_outerCutoff a).1.isCompact (tsupport_outerCutoff_subset_chartTarget C a)
  obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_coordinatePotential hH hx₀ a hKc hKcv hKU
  obtain ⟨Lf, hLf, -⟩ := exists_isBoundedWithJointDistBound_frame_and_inverse hH hx₀ a hKc hKU
  obtain ⟨Dm, hD⟩ := exists_norm_sub_le_of_isCompact hKc
  obtain ⟨Lr, hLr0, hLr⟩ := exists_abs_outerCutoff_sub_le C a
  obtain ⟨La, hLa0, hLa, -⟩ := exists_norm_leftRightMulCLM_le_and_norm_sub_le
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_mem_tsupport hφ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_bound_basePoint_scale_of_isCompact hK i
  set c := 2 * (Λ * (Lf * (La * R))) with hc
  refine ⟨F.domain ∩ closedBall x₀ 1, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos)),
    (∫ w, |φ w|) * (‖ℓ‖ * (Lr * c + 3 * (8 * (Dm * (L + L * c) + c * L)))), fun x hx x' hx' θ hθ hw _ => ?_⟩
  have hρ := ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1
  rw [hi] at hρ
  have hy : (θ.2 i).1 ∈ Kq := hsub (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a (subset_tsupport _ hρ))
  set A := fun x => coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a) with hAdef
  have hAs : ∀ x ∈ F.domain, ContDiffOn ℝ ∞ (A x) (𝒜.chartTarget a) := fun x hx =>
    BubbleTreeContinuity.contDiffOn_coordinatePotential ((𝒟.metric (F.time x)).frame_isSmoothOn a) ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isConnection.smooth a)
  set O := leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 with hO
  set lin := fun x => (θ.2 i).2.1 • ((𝒟.metric (F.time x)).frame a (θ.2 i).1 ∘L O) with hlin
  have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.vertexPairing i φ ℓ) =
      ∫ w, φ w * parallelTransportIntegrand (A x) (C.outerCutoff a) (θ.2 i).1 (θ.2 i).2.2.2 ℓ (samplePointPair (θ.2 i).1 (lin x) w) := fun x => by
    simp only [BubbleTree.evalCoordinate, hi]; rfl
  rw [e, e]
  have hcont : ∀ x ∈ F.domain, Continuous fun w =>
      parallelTransportIntegrand (A x) (C.outerCutoff a) (θ.2 i).1 (θ.2 i).2.2.2 ℓ (samplePointPair (θ.2 i).1 (lin x) w) := fun x hx =>
    (continuous_parallelTransportIntegrand (isOpen_chartTarget a) (hS.hasConvexCharts a) (hAs x hx) (C.contDiff_innerCutoff_outerCutoff a).2.continuous (tsupport_outerCutoff_subset_chartTarget C a) (hKU hy) _ ℓ).comp
      (continuous_samplePointPair _ _)
  refine (abs_integral_mul_sub_integral_mul_le hφ.1.continuous hφ.2 isOpen_univ (subset_univ _) (hcont x hx.1).continuousOn
    (hcont x' hx'.1).continuousOn
    (δ := ‖ℓ‖ * (Lr * c + 3 * (8 * (Dm * (L + L * c) + c * L))) * dist x x') fun w hws => ?_).trans
    (le_of_eq (by ring))
  have h := abs_parallelTransportIntegrand_sub_le hKcv ((hAs x hx.1).continuousOn.mono hKU) ((hAs x' hx'.1).continuousOn.mono hKU)
    (δ := L * dist x x') (LA := L) (M := L) hL.1
    (fun u hu u' hu' => (hL.2.2 x hx x' hx' u hu u' hu').trans (le_of_eq (by ring)))
    (fun u hu => hL.2.1 x' hx' u hu) hD (abs_outerCutoff_le_one C a) hLr0 hLr
    (fun u hu => hsub (subset_tsupport _ hu)) hy (θ.2 i).2.2.2 ℓ (samplePointPair (θ.2 i).1 (lin x) w)
    (samplePointPair (θ.2 i).1 (lin x') w)
  refine h.trans ?_
  have hOb : ‖O‖ ≤ La := hLa _ _ (BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one _).le (by simp)
  have k1 := norm_add_smul_comp_sub_le (θ.2 i).1 (hΛ θ hθ).2 (hLf.norm_sub_le_mul_dist_of_mem hx hx' hy) hOb (hR w hws).1
  have k2 := norm_add_smul_comp_sub_le (θ.2 i).1 (hΛ θ hθ).2 (hLf.norm_sub_le_mul_dist_of_mem hx hx' hy) hOb (hR w hws).2
  have k : ‖(samplePointPair (θ.2 i).1 (lin x) w).1 - (samplePointPair (θ.2 i).1 (lin x') w).1‖ +
      ‖(samplePointPair (θ.2 i).1 (lin x) w).2 - (samplePointPair (θ.2 i).1 (lin x') w).2‖ ≤ c * dist x x' :=
    (add_le_add k1 k2).trans (le_of_eq (by rw [hc]; ring))
  have hD0 : 0 ≤ Dm := (norm_nonneg _).trans (hD _ hy _ hy)
  have hL0 := hL.1
  calc _ ≤ ‖ℓ‖ * (Lr * (c * dist x x') + 3 * (8 * (Dm * (L * dist x x' + L * (c * dist x x')) +
        (c * dist x x') * L))) := by gcongr
    _ = _ := by ring

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem coordinateLocallyDistControlled_vertexPairing_vertex [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀)
    (hx₀ : x₀ ∈ F.domain) (hK : IsCompact K) (i : Fin σ.numNodes) {v : Fin F.numVertices} (hi : as i = some v) (φ : RealFourSpace × RealFourSpace → ℝ)
    (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (hφ : IsSmoothTestFunction φ) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.vertexPairing i φ ℓ) := by
  set a := σ.chartIndex i with ha
  obtain ⟨La, hLa0, hLa, hLa'⟩ := exists_norm_leftRightMulCLM_le_and_norm_sub_le
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_mem_tsupport hφ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_bound_basePoint_scale_of_isCompact hK i
  set Q := closedBall (0 : RealFourSpace) (Λ + Λ * (La * (La * R))) with hQ
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hQv : Convex ℝ Q := convex_closedBall _ _
  obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_vertexPotential hH hx₀ v hQc hQv
  obtain ⟨Dm, hD⟩ := exists_norm_sub_le_of_isCompact hQc
  obtain ⟨U, hU, Lk, hLk⟩ := exists_mem_nhdsWithin_norm_liftedTransition_sub_le hH C hx₀ a v
  set c := 2 * (Λ * (La * Lk * (La * R))) with hc
  refine ⟨U ∩ (F.domain ∩ closedBall x₀ 1), inter_mem hU (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))),
    (∫ w, |φ w|) * (‖ℓ‖ * (3 * (8 * (Dm * (L + L * c) + c * L)))), fun x hx x' hx' θ hθ hw hw' => ?_⟩
  have nok : ∀ x, (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → IsVertexInCutoffSupport F C x a v := fun x hw => by
    have hρ := ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1
    rw [hi] at hρ
    simp only [BubbleTree.localModel] at hρ
    split_ifs at hρ with h
    · exact ⟨h, hρ⟩
    · exact absurd rfl hρ
  set κ := fun x => F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v) with hκ
  have hu := SampleFunctionalBounds.norm_eq_one_of_mem_unitary_spinGaugeMonoid (liftedTransition_vertexChartPoint_mem_unitary hH hx.2.1 (nok x hw))
  have hu' := SampleFunctionalBounds.norm_eq_one_of_mem_unitary_spinGaugeMonoid (liftedTransition_vertexChartPoint_mem_unitary hH hx'.2.1 (nok x' hw'))
  have hAs : ∀ x ∈ F.domain, ContDiffOn ℝ ∞ (F.vertexData x v).potential univ := fun x hx => ((hH.tree_isAdmissible x hx).bubble_isInstanton v).contDiff_potential.contDiffOn
  set O := leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 with hO
  set lin := fun x => (θ.2 i).2.1 • (leftRightMulCLM (κ x).1 (κ x).2.1 ∘L O) with hlin
  have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.vertexPairing i φ ℓ) =
      ∫ w, φ w * parallelTransportIntegrand (F.vertexData x v).potential (fun _ => 1) (θ.2 i).1 (θ.2 i).2.2.2 ℓ (samplePointPair (θ.2 i).1 (lin x) w) :=
    fun x => by
      have e1 : lin x = (θ.2 i).2.1 • (leftRightMulCLM (1 * (κ x).1) (1 * (κ x).2.1) ∘L O) := by
        simp only [hlin, one_mul]
      rw [e1]
      simp only [BubbleTree.evalCoordinate, hi]; rfl
  rw [e, e]
  have hcont : ∀ x ∈ F.domain, Continuous fun w =>
      parallelTransportIntegrand (F.vertexData x v).potential (fun _ => 1) (θ.2 i).1 (θ.2 i).2.2.2 ℓ (samplePointPair (θ.2 i).1 (lin x) w) := fun x hx =>
    (continuous_parallelTransportIntegrand isOpen_univ convex_univ (hAs x hx) continuous_const (subset_univ _) (mem_univ _) _ ℓ).comp
      (continuous_samplePointPair _ _)
  refine (abs_integral_mul_sub_integral_mul_le hφ.1.continuous hφ.2 isOpen_univ (subset_univ _) (hcont x hx.2.1).continuousOn
    (hcont x' hx'.2.1).continuousOn
    (δ := ‖ℓ‖ * (3 * (8 * (Dm * (L + L * c) + c * L))) * dist x x') fun w hws => ?_).trans
    (le_of_eq (by ring))
  have hOb : ‖O‖ ≤ La := hLa _ _ (BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one _).le (by simp)
  have hy : (θ.2 i).1 ∈ Q := mem_closedBall_zero_iff.2 ((hΛ θ hθ).1.trans (le_add_of_nonneg_right (by positivity)))
  have mem : ∀ x, ‖(κ x).1‖ = 1 → ‖(κ x).2.1‖ = 1 → ∀ z : RealFourSpace, ‖z‖ ≤ R → (θ.2 i).1 + lin x z ∈ Q :=
    fun x h1 h2 z hz => mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (add_le_add (hΛ θ hθ).1
      (norm_smul_comp_apply_le (hΛ θ hθ).2 (hLa _ _ h1.le h2.le) hOb hz)))
  have hE : ‖leftRightMulCLM (κ x).1 (κ x).2.1 - leftRightMulCLM (κ x').1 (κ x').2.1‖ ≤ La * (Lk * dist x x') := by
    refine (hLa' _ _ _ _ hu.1.le hu.2.1.le hu'.1.le hu'.2.1.le).trans (mul_le_mul_of_nonneg_left ?_ hLa0)
    refine le_trans ?_ (hLk x hx.1 x' hx'.1 (nok x hw) (nok x' hw')).1
    rw [Prod.norm_def]
    exact max_le (norm_fst_le (κ x - κ x')) ((norm_fst_le (κ x - κ x').2).trans (norm_snd_le (κ x - κ x')))
  have k1 := norm_add_smul_comp_sub_le (θ.2 i).1 (hΛ θ hθ).2 hE hOb (hR w hws).1
  have k2 := norm_add_smul_comp_sub_le (θ.2 i).1 (hΛ θ hθ).2 hE hOb (hR w hws).2
  have k : ‖(samplePointPair (θ.2 i).1 (lin x) w).1 - (samplePointPair (θ.2 i).1 (lin x') w).1‖ +
      ‖(samplePointPair (θ.2 i).1 (lin x) w).2 - (samplePointPair (θ.2 i).1 (lin x') w).2‖ ≤ c * dist x x' :=
    (add_le_add k1 k2).trans (le_of_eq (by rw [hc]; ring))
  exact (dist_parallelTransportIntegrand_le_of_no_cutoff hQv ((hAs x hx.2.1).continuousOn.mono (subset_univ _))
    ((hAs x' hx'.2.1).continuousOn.mono (subset_univ _)) (δ := L * dist x x') (LA := L) (M := L) hL.1
    (fun u hu u' hu' => (hL.2.2 x hx.2 x' hx'.2 u hu u' hu').trans (le_of_eq (by ring)))
    (fun u hu => hL.2.1 x' hx'.2 u hu) hD hy (θ.2 i).2.2.2 ℓ (samplePointPair (θ.2 i).1 (lin x) w)
    (samplePointPair (θ.2 i).1 (lin x') w) (mem x hu.1 hu.2.1 _ (hR w hws).1) (mem x hu.1 hu.2.1 _ (hR w hws).2)
    (mem x' hu'.1 hu'.2.1 _ (hR w hws).1) (mem x' hu'.1 hu'.2.1 _ (hR w hws).2) k).trans (le_of_eq (by ring))

end MonopoleEquations.VertexPairingDistControl

namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.VertexPairingDistControl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}
  [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem coordinateLocallyDistControlled_vertexPairing [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀)
    (hx₀ : x₀ ∈ F.domain) (hK : IsCompact K) (i : Fin σ.numNodes) (φ : RealFourSpace × RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ)
    (hφ : IsSmoothTestFunction φ) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.vertexPairing i φ ℓ) := by
  cases hi : as i with
  | none => exact coordinateLocallyDistControlled_vertexPairing_root hS hH hx₀ hK i hi φ ℓ hφ
  | some v => exact coordinateLocallyDistControlled_vertexPairing_vertex hH hx₀ hK i hi φ ℓ hφ

end MonopoleEquations.CoordinateDistControl
