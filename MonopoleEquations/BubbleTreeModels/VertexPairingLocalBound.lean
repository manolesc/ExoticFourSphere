import MonopoleEquations.BubbleTreeModels.CutoffTransportInnerBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence
attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI Quaternion.continuous_imJ
  Quaternion.continuous_imK
theorem continuous_leftRightMulCLM_one {α : Type} [TopologicalSpace α] {f : α → ℍ} {g : α → RealFourSpace} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun q => leftRightMulCLM (f q) 1 (g q) := by
  have e : (fun q => leftRightMulCLM (f q) 1 (g q)) = fun q => WithLp.toLp 2 (fun m => ∑ n, leftRightMulMatrix (f q) 1 m n * g q n) := by
    ext q m; simp [leftRightMulCLM, piLpCLM_apply, piLpProj_apply]
  rw [e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => continuous_finset_sum _ fun n _ => ?_)
  refine Continuous.mul ?_ ((PiLp.continuous_apply 2 _ n).comp hg)
  unfold leftRightMulMatrix
  fin_cases m <;> simp [quaternionCoords] <;> fun_prop

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_nhds_abs_evalSampleFunctional_vertexPairing_sub_le (hS : StandingHypotheses 𝒟) (hPC : SegmentParallelTransportProperties) (hPA : SegmentTransportProperties) (hH : ExistsInvariantMeasuresAndCutoffs) (p : ThickeningChoice 𝒜 r s V)
    {ε₀ : ℝ} {k : ℕ} (C : ChartCutoffs 𝒜) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin n)) (j : Fin k) (i : Fin σ.numNodes) (hi : as i = none)
    {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) {K : Set (σ.ParameterSpace r s)} (hK : IsCompact K) :
    ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K,
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j (.vertexPairing i φ v) -
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').evalSampleFunctional 𝒟.metric C σ as θ j (.vertexPairing i φ v)| ≤ L * dist x x' := by
  haveI := (hH.1 r s).2.1
  haveI := (hH.1 1 0).2.1
  set a := σ.chartIndex i
  set K0 := tsupport (C.outerCutoff a)
  have ecol : ∀ x θ, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j (.vertexPairing i φ v) =
      ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2
        (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2)
        (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).localSections j) φ v := fun x θ => by
    simp only [BubbleTree.evalSampleFunctional, hi]; rfl
  by_cases hne : K0.Nonempty
  swap
  · refine ⟨D, self_mem_nhdsWithin, 0, fun x _ x' _ θ _ _ _ => ?_⟩
    have h0 : ∀ w, C.outerCutoff a w = 0 := fun w => outerCutoff_eq_zero_of_not_mem_tsupport C fun hw => hne ⟨w, hw⟩
    rw [ecol, ecol]
    simp [BubbleTree.localModel, ChartPotentialData.sectionPairing, h0]
  obtain ⟨w₀, hw₀⟩ := hne
  have hK0 : IsCompact K0 := (C.hasCompactSupport_outerCutoff a).1
  have hK0U : K0 ⊆ 𝒜.chartTarget a := (C.hasCompactSupport_outerCutoff a).2
  have hO : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hcv : Convex ℝ (𝒜.chartTarget a) := hS.hasConvexCharts a
  set H := segmentsBetween K0
  have hHc : IsCompact H := isCompact_segmentsBetween hK0
  have hHU : H ⊆ 𝒜.chartTarget a := segmentsBetween_subset hK0U hcv
  obtain ⟨ε, hε, MA, Mu, hA, hu⟩ := exists_isBoundedDistControlledOn_rootPotential_and_field hS p hF hadm hx₀ a j hHc hHU
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  have hτ := abs_fst_sub_le_of_dist_controlled_prod hCf
  obtain ⟨Me, hE⟩ := exists_isBoundedDistControlledOn_comp_time hO (F := fun q => (𝒟.metric q.1).frame a q.2) ((𝒟.isSmoothFamily_metric a).of_le (by simp)) hK0 hK0U
    (U := D ∩ ball x₀ (min 1 (1 / (Cf + 1)))) (τ := fun x => (z x).time) (t₀ := (z x₀).time)
    (fun x hx x' hx' => hτ x hx.1 x' hx'.1) (abs_sub_le_one_of_mem_inter_ball hτ hx₀)
  obtain ⟨Ru, hRu0, hRu⟩ := exists_norm_le_of_mem_unitary (r := r) (s := s)
  obtain ⟨Ca, hCa0, hCab, hCal⟩ := exists_groupAction_norm_le_and_sub_le_on_closedBall P hS.isAdmissible Ru
  obtain ⟨RK, hRK⟩ := hK0.isBounded.exists_norm_le
  obtain ⟨Λm, hΛm0, hΛm⟩ := exists_nonneg_norm_le_of_isCompact hK (f := fun θ : σ.ParameterSpace r s => (θ.2 i).2.1)
    (continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd)))
  have cT : Continuous fun q : GaugeGroup 1 0 × RealFourSpace => leftRightMulCLM ((q.1 : GaugeAmbientAlgebra 1 0).1 0) 1 q.2 :=
    continuous_leftRightMulCLM_one ((continuous_apply 0).comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_fst))) continuous_snd
  obtain ⟨Th, hTh0, hTh⟩ := exists_nonneg_norm_le_of_isCompact (isCompact_univ.prod hφ.2.isCompact) cT
  obtain ⟨Lrt, hLrt⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (C.hasCompactSupport_outerCutoff a).1 (C.contDiff_innerCutoff_outerCutoff a).2 (by simp)
  set U := D ∩ ball x₀ (min ε (min 1 (1 / (Cf + 1))))
  have hUA : U ⊆ D ∩ ball x₀ ε := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have hUE : U ⊆ D ∩ ball x₀ (min 1 (1 / (Cf + 1))) :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  have hε' : 0 < min ε (min 1 (1 / (Cf + 1))) := lt_min hε (lt_min one_pos (by positivity))
  have hUm : U ∈ 𝓝[D] x₀ := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε'))
  have hx₀U : x₀ ∈ U := ⟨hx₀, mem_ball_self hε'⟩
  have hMA : 0 ≤ MA := hA.nonneg (hUA hx₀U) (mem_segmentsBetween_self hw₀)
  have hMu : 0 ≤ Mu := hu.nonneg (hUA hx₀U) (mem_segmentsBetween_self hw₀)
  have hMe : 0 ≤ Me := hE.nonneg (hUE hx₀U) hw₀
  have hRK0 : 0 ≤ RK := (norm_nonneg _).trans (hRK w₀ hw₀)
  set Lk := Λm * Me * Th
  set Lpt := 2 * max 1 (‖v‖ * (Ca * Mu)) * ((Lrt : ℝ) * Lk + ‖v‖ * (Ca * (2 * (4 * (MA * Lk + 2 * RK *
    (MA * (1 + Lk))))) * Ru * Mu + Ca * (Mu * (1 + Lk))))
  have hLpt : 0 ≤ Lpt := by positivity
  have sm : ∀ x ∈ U, ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) (𝒜.chartTarget a) := fun x hx =>
    contDiffOn_coordinatePotential ((𝒟.metric (z x).time).frame_isSmoothOn a) ((hadm x hx.1).isSolution.isSmoothConfiguration.isConnection.smooth a)
  have smu : ∀ x ∈ U, ContinuousOn ((χ0 x j).1 a) (𝒜.chartTarget a) := fun x hx =>
    (((hadm x hx.1).component_mem j).1.1.1.1 a).continuousOn
  refine ⟨U, hUm, (∫ z, |φ z|) * Λm ^ 2 * Lpt, fun x hx x' hx' θ hθ hw hw' => ?_⟩
  have hy : (θ.2 i).1 ∈ K0 := by
    have h1 := vertexCutoff_ne_zero_of_weightDensity_ne_zero hw i
    rw [hi] at h1
    exact tsupport_innerCutoff_subset_tsupport_outerCutoff C a (subset_tsupport _ h1)
  rw [ecol, ecol]
  set y := (θ.2 i).1
  set gg := (θ.2 i).2.2.2
  have kc : ∀ x, Continuous (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).affineChart (θ.2 i)) :=
    fun x => continuous_const.add (ContinuousLinearMap.continuous _)
  have hc : ∀ x ∈ U, Continuous fun w => C.outerCutoff a w • ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z x).time).frame a)
      ((z x).configuration.potential a)) y w * gg.1)) ((χ0 x j).1 a w)⟫ := fun x hx =>
    continuous_smul_of_tsupport_subset hO (C.contDiff_innerCutoff_outerCutoff a).2.continuous hK0U
      (continuousOn_inner_groupAction_star_mul P hS.isAdmissible (continuousOn_segmentParallelTransport hPA hO hcv (sm x hx) (hK0U hy)) gg (smu x hx) v)
  have key := sectionPairing_sub_le P ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none)
    ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a none) y gg _ _ ((θ.2 i).2.1 ^ 2)
    (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).localSections j)
    (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a none).localSections j) hφ v (B := Lpt * dist x x')
    ((hc x hx).comp (kc x)) ((hc x' hx').comp (kc x')) ?_
  · refine key.trans ?_
    have h1 : |(θ.2 i).2.1 ^ 2| ≤ Λm ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hΛm θ hθ) 2
    have h2 : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
    have h3 : 0 ≤ Lpt * dist x x' := mul_nonneg hLpt dist_nonneg
    calc (∫ z, |φ z|) * |(θ.2 i).2.1 ^ 2| * (Lpt * dist x x') ≤ (∫ z, |φ z|) * Λm ^ 2 * (Lpt * dist x x') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
      _ = _ := by ring
  intro w hw
  have hww : ‖((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).affineChart (θ.2 i) w -
      ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a none).affineChart (θ.2 i) w‖ ≤ Lk * dist x x' := by
    have e : ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).affineChart (θ.2 i) w -
        ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a none).affineChart (θ.2 i) w =
        (θ.2 i).2.1 • (((𝒟.metric (z x).time).frame a y - (𝒟.metric (z x').time).frame a y) (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 w)) := by
      simp only [ChartPotentialData.affineChart, ChartPotentialData.linearPart, BubbleTree.localModel, treeAt, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sub_apply, smul_sub]
      abel
    rw [e, norm_smul]
    have a1 : ‖(θ.2 i).2.1‖ ≤ Λm := hΛm θ hθ
    have a2 : ‖(𝒟.metric (z x).time).frame a y - (𝒟.metric (z x').time).frame a y‖ ≤ Me * dist x x' := by
      simpa using ((hE x (hUE hx) x' (hUE hx') y hy y hy).2)
    have a3 : ‖leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 w‖ ≤ Th := hTh ((θ.2 i).2.2.1, w) ⟨mem_univ _, hw⟩
    calc ‖(θ.2 i).2.1‖ * ‖((𝒟.metric (z x).time).frame a y - (𝒟.metric (z x').time).frame a y) (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 w)‖
        ≤ Λm * (Me * dist x x' * Th) :=
          mul_le_mul a1 ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul a2 a3 (norm_nonneg _)
            (by positivity))) (norm_nonneg _) hΛm0
      _ = Lk * dist x x' := by ring
  exact abs_cutoff_mul_inner_transport_sub_le P hPC (K0 := K0) (H := H) subset_rfl
    (fun w => abs_le.2 ⟨by linarith [(C.cutoffs_nonneg_le_one a w).2.2.1], (C.cutoffs_nonneg_le_one a w).2.2.2⟩) Lrt.2
    (fun w w' => by simpa [Real.dist_eq, dist_eq_norm] using hLrt.dist_le_mul w w')
    dist_nonneg (by positivity)
    (fun q hq q' hq' => hA x (hUA hx) x' (hUA hx') q hq q' hq') ((sm x hx).continuousOn.mono hHU)
    ((sm x' hx').continuousOn.mono hHU)
    (fun q hq q' hq' => hu x (hUA hx) x' (hUA hx') q hq q' hq')
    (fun q hq => (hu x' (hUA hx') x' (hUA hx') q hq q hq).1) hRK hRu hCa0 hCab hCal hy
    (fun h => by by_contra h'; exact h (outerCutoff_eq_zero_of_not_mem_tsupport C h')) (fun h => by by_contra h'; exact h (outerCutoff_eq_zero_of_not_mem_tsupport C h'))
    hww gg v

end MonopoleEquations.MomentDistControlledDependence
