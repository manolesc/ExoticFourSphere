import MonopoleEquations.BubbleTreeModels.ParallelTransportIntegrand
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

theorem exists_abs_outerCutoff_sub_le (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : ∃ Lr, 0 ≤ Lr ∧ ∀ u u', |C.outerCutoff a u - C.outerCutoff a u'| ≤ Lr * ‖u - u'‖ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (C.hasCompactSupport_outerCutoff a).1 (C.contDiff_innerCutoff_outerCutoff a).2 (by simp)
  exact ⟨L, L.2, fun u u' => by simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul u u'⟩

theorem abs_outerCutoff_le_one (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) (u : RealFourSpace) : |C.outerCutoff a u| ≤ 1 := by
  rw [abs_of_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1]; exact (C.cutoffs_nonneg_le_one a u).2.2.2

theorem exists_norm_sub_le_of_isCompact {Q : Set RealFourSpace} (hQ : IsCompact Q) : ∃ Dm, ∀ u ∈ Q, ∀ u' ∈ Q, ‖u - u'‖ ≤ Dm := by
  obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall 0
  refine ⟨2 * R, fun u hu u' hu' => ?_⟩
  have h1 := mem_closedBall_zero_iff.1 (hR hu)
  have h2 := mem_closedBall_zero_iff.1 (hR hu')
  exact (norm_sub_le _ _).trans (by linarith)

theorem outerCutoff_eq_zero_of_not_nonempty (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} (hU : ¬ (𝒜.chartTarget a).Nonempty) (u : RealFourSpace) : C.outerCutoff a u = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hU ⟨u, (C.hasCompactSupport_outerCutoff a).2 h⟩

theorem tsupport_outerCutoff_subset_chartTarget (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : tsupport (C.outerCutoff a) ⊆ 𝒜.chartTarget a := (C.hasCompactSupport_outerCutoff a).2

theorem coordinateLocallyDistControlled_chartPairing [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀)
    (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts) (φ : RealFourSpace × RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (hφ : IsSmoothTestFunction φ) :
    CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.chartPairing a φ ℓ) := by
  by_cases hU : (𝒜.chartTarget a).Nonempty
  swap
  · refine ⟨univ, univ_mem, 0, fun x _ x' _ θ _ _ _ => ?_⟩
    simp only [BubbleTree.evalCoordinate, ChartPotentialData.holonomyPairing, BubbleTree.localModel, outerCutoff_eq_zero_of_not_nonempty C hU, zero_mul, mul_zero, integral_zero, sub_self,
      abs_zero, le_refl]
  obtain ⟨Kq, hKc, hKcv, hsub, hKU⟩ := exists_isCompact_convex_superset_subset (isOpen_chartTarget a) (hS.hasConvexCharts a) (C.hasCompactSupport_outerCutoff a).1.isCompact (tsupport_outerCutoff_subset_chartTarget C a)
  obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_coordinatePotential hH hx₀ a hKc hKcv hKU
  obtain ⟨Dm, hD⟩ := exists_norm_sub_le_of_isCompact hKc
  obtain ⟨Lr, hLr0, hLr⟩ := exists_abs_outerCutoff_sub_le C a
  refine ⟨F.domain ∩ closedBall x₀ 1, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos)),
    (∫ w, |φ w|) * (‖ℓ‖ * (24 * (Dm * L))), fun x hx x' hx' θ _ hw _ => ?_⟩
  have hy : (θ.1 a).1 ∈ Kq := hsub (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a (subset_tsupport _
    ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.1 a |>.1 hU)))
  set A := fun x => coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a) with hAdef
  have hAs : ∀ x ∈ F.domain, ContDiffOn ℝ ∞ (A x) (𝒜.chartTarget a) := fun x hx =>
    BubbleTreeContinuity.contDiffOn_coordinatePotential ((𝒟.metric (F.time x)).frame_isSmoothOn a) ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isConnection.smooth a)
  have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.chartPairing a φ ℓ) =
      ∫ w, φ w * parallelTransportIntegrand (A x) (C.outerCutoff a) (θ.1 a).1 (θ.1 a).2 ℓ w := fun x => rfl
  rw [e, e]
  have hcont : ∀ x ∈ F.domain, Continuous (parallelTransportIntegrand (A x) (C.outerCutoff a) (θ.1 a).1 (θ.1 a).2 ℓ) := fun x hx =>
    continuous_parallelTransportIntegrand (isOpen_chartTarget a) (hS.hasConvexCharts a) (hAs x hx) (C.contDiff_innerCutoff_outerCutoff a).2.continuous (tsupport_outerCutoff_subset_chartTarget C a) (hKU hy) _ ℓ
  refine (abs_integral_mul_sub_integral_mul_le hφ.1.continuous hφ.2 isOpen_univ (subset_univ _) (hcont x hx.1).continuousOn
    (hcont x' hx'.1).continuousOn (δ := ‖ℓ‖ * (24 * (Dm * L)) * dist x x') fun w _ => ?_).trans
    (le_of_eq (by ring))
  have := abs_parallelTransportIntegrand_sub_le hKcv ((hAs x hx.1).continuousOn.mono hKU) ((hAs x' hx'.1).continuousOn.mono hKU)
    (δ := L * dist x x') (LA := L) (M := L) hL.1
    (fun u hu u' hu' => (hL.2.2 x hx x' hx' u hu u' hu').trans (le_of_eq (by ring)))
    (fun u hu => hL.2.1 x' hx' u hu) hD (abs_outerCutoff_le_one C a) hLr0 hLr
    (fun u hu => hsub (subset_tsupport _ hu)) hy (θ.1 a).2 ℓ w w
  simp only [sub_self, norm_zero, add_zero, mul_zero, zero_mul] at this
  exact this.trans (le_of_eq (by ring))

end MonopoleEquations.CoordinateDistControl
