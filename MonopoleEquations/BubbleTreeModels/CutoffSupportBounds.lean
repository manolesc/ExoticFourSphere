import MonopoleEquations.BubbleTreeModels.SegmentsBetween
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem tsupport_innerCutoff_subset_chartTarget (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : tsupport (C.innerCutoff a) ⊆ 𝒜.chartTarget a := by
  intro y hy
  have h1 : C.outerCutoff a y = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet y hy
  exact (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ (by simp [h1]))

theorem outerCutoff_eq_zero_of_not_mem_tsupport (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {z : RealFourSpace} (hz : z ∉ tsupport (C.outerCutoff a)) : C.outerCutoff a z = 0 :=
  image_eq_zero_of_notMem_tsupport hz

theorem abs_fst_sub_le_of_dist_controlled_prod {d : ℕ} {D : Set (StandardInnerSpace d)} {Z : Type} [PseudoMetricSpace Z] {f : StandardInnerSpace d → ℝ} {f' : StandardInnerSpace d → Z}
    {L : ℝ≥0} (h : LipschitzOnWith L (fun x => (f x, f' x)) D) :
    ∀ x ∈ D, ∀ x' ∈ D, |f x - f x'| ≤ L * dist x x' := fun x hx x' hx' => by
  have e := h.dist_le_mul x hx x' hx'
  rw [Prod.dist_eq] at e
  rw [← Real.dist_eq]
  exact (le_max_left _ _).trans e

theorem abs_sub_le_one_of_mem_inter_ball {d : ℕ} {D : Set (StandardInnerSpace d)} {f : StandardInnerSpace d → ℝ} {L : ℝ≥0} (h : ∀ x ∈ D, ∀ x' ∈ D, |f x - f x'| ≤ L * dist x x')
    {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D) : ∀ x ∈ D ∩ ball x₀ (min 1 (1 / (L + 1))), |f x - f x₀| ≤ 1 := by
  intro x hx
  have h1 := h x hx.1 x₀ hx₀
  have h2 : dist x x₀ < 1 / (L + 1) := lt_of_lt_of_le hx.2 (min_le_right _ _)
  have h3 : (L : ℝ) * dist x x₀ ≤ L * (1 / (L + 1)) := mul_le_mul_of_nonneg_left h2.le L.2
  have h4 : (L : ℝ) * (1 / (L + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  linarith

end MonopoleEquations.MomentDistControlledDependence
