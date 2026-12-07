import MonopoleEquations.BubbleTreeModels.GroupActionDistBounds
import MonopoleEquations.BubbleTreeModels.LocalDistControlConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem rootCutoff_ne_zero_of_weightDensity_ne_zero {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} {T : BubbleTree B N k} {M : ℝ → CompatibleMetric B} {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
    {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ} (h : T.weightDensity M C σ as θ ε₀ ≠ 0) (a : Fin 𝒜.numCharts)
    (hU : ∃ x, x ∈ 𝒜.chartTarget a) : C.innerCutoff a (θ.1 a).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  · have h1 := left_ne_zero_of_mul h
    have := Finset.prod_ne_zero_iff.1 h1 a (Finset.mem_univ a)
    simpa [hU] using this
  · exact absurd rfl h

theorem vertexCutoff_ne_zero_of_weightDensity_ne_zero {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} {T : BubbleTree B N k} {M : ℝ → CompatibleMetric B} {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
    {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ} (h : T.weightDensity M C σ as θ ε₀ ≠ 0) (i : Fin σ.numNodes) :
    (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  · have h1 := right_ne_zero_of_mul h
    have h3 := Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul h3))))
  · exact absurd rfl h

def segmentsBetween (K : Set RealFourSpace) : Set RealFourSpace := (fun q : ℝ × RealFourSpace × RealFourSpace => q.2.1 + q.1 • (q.2.2 - q.2.1)) '' (Icc 0 1 ×ˢ K ×ˢ K)

theorem isCompact_segmentsBetween {K : Set RealFourSpace} (hK : IsCompact K) : IsCompact (segmentsBetween K) :=
  (isCompact_Icc.prod (hK.prod hK)).image (by fun_prop)

theorem segmentsBetween_subset {K O : Set RealFourSpace} (hKO : K ⊆ O) (hO : Convex ℝ O) : segmentsBetween K ⊆ O := by
  rintro _ ⟨⟨σ, y, w⟩, ⟨⟨h0, h1⟩, hy, hw⟩, rfl⟩
  have := hO.add_smul_sub_mem (hKO hy) (hKO hw) ⟨h0, h1⟩
  simpa using this

theorem add_smul_sub_mem_segmentsBetween {K : Set RealFourSpace} {y w : RealFourSpace} (hy : y ∈ K) (hw : w ∈ K) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    y + σ • (w - y) ∈ segmentsBetween K := ⟨(σ, y, w), ⟨hσ, hy, hw⟩, rfl⟩

theorem mem_segmentsBetween_self {K : Set RealFourSpace} {y : RealFourSpace} (hy : y ∈ K) : y ∈ segmentsBetween K := by
  simpa using add_smul_sub_mem_segmentsBetween hy hy (σ := 0) ⟨le_rfl, zero_le_one⟩

theorem segment_subset_segmentsBetween {K : Set RealFourSpace} {y w : RealFourSpace} (hy : y ∈ K) (hw : w ∈ K) : segment ℝ y w ⊆ segmentsBetween K := by
  rw [segment_eq_image']
  rintro _ ⟨σ, hσ, rfl⟩
  exact add_smul_sub_mem_segmentsBetween hy hw hσ

theorem contDiffOn_frame_inverse {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun q : ℝ × RealFourSpace => ((M q.1).frame a q.2).inverse) (univ ×ˢ 𝒜.chartTarget a) := fun q hq => by
  obtain ⟨e, he⟩ := ((M q.1).frame_isSmoothOn a).isInvertible q.2 hq.2
  have h1 := contDiffAt_map_inverse (n := ∞) e
  rw [he] at h1
  exact h1.comp_contDiffWithinAt q (hM a q hq)

theorem contDiffOn_coordinatePotential {e : Frame} {O : Set RealFourSpace} (he : e.IsSmoothOn O) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A O) :
    ContDiffOn ℝ ∞ (coordinatePotential e A) O := by
  have h1 : ContDiffOn ℝ ∞ (fun w => (e w).inverse) O := fun w hw => by
    obtain ⟨f, hf⟩ := he.isInvertible w hw
    have h1 := contDiffAt_map_inverse (n := ∞) f
    rw [hf] at h1
    exact h1.comp_contDiffWithinAt w (he.contDiffOn w hw)
  exact ((cotangentTensorMapCLM (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn h1).clm_apply hA

end MonopoleEquations.MomentDistControlledDependence
