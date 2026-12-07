import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace AtlasRefinement

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 𝒜' : FiniteAtlas X}
  {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}

theorem isOpen_chartTarget (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem isOpen_overlap (𝒜 : FiniteAtlas X) (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem chartTarget_subset_of_refines (hR : 𝒜'.Refines 𝒜 τ) (j : Fin 𝒜'.numCharts) : 𝒜'.chartTarget j ⊆ 𝒜.chartTarget (τ j) := by
  intro x hx
  have h1 : (𝒜'.chart j).symm x ∈ (𝒜'.chart j).source := (𝒜'.chart j).map_target hx
  have h2 : 𝒜'.chart j ((𝒜'.chart j).symm x) = x := (𝒜'.chart j).right_inv hx
  have key : x = 𝒜.chart (τ j) ((𝒜'.chart j).symm x) := by rw [← (hR j).2.1]; exact h2.symm
  rw [FiniteAtlas.chartTarget, key]; exact (𝒜.chart (τ j)).map_source ((hR j).1 h1)

theorem chart_symm_eq_of_refines (hR : 𝒜'.Refines 𝒜 τ) (j : Fin 𝒜'.numCharts) (x : RealFourSpace) :
    (𝒜'.chart j).symm x = (𝒜.chart (τ j)).symm x := congrFun (hR j).2.2 x

theorem transition_eq_of_refines (hR : 𝒜'.Refines 𝒜 τ) (j l : Fin 𝒜'.numCharts) : 𝒜'.transition j l = 𝒜.transition (τ j) (τ l) := by
  unfold FiniteAtlas.transition; rw [(hR j).2.2, (hR l).2.1]

theorem overlap_subset_of_refines (hR : 𝒜'.Refines 𝒜 τ) (j l : Fin 𝒜'.numCharts) : 𝒜'.overlap j l ⊆ 𝒜.overlap (τ j) (τ l) := by
  rintro x ⟨hx, hx'⟩
  refine ⟨chartTarget_subset_of_refines hR j hx, ?_⟩
  show (𝒜.chart (τ j)).symm x ∈ (𝒜.chart (τ l)).source
  rw [← chart_symm_eq_of_refines hR j x]; exact (hR l).1 hx'

theorem transition_mem_chartTarget (j l : Fin 𝒜'.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜'.overlap j l) : 𝒜'.transition j l x ∈ 𝒜'.chartTarget l :=
  (𝒜'.chart l).map_source hx.2

end

theorem isTransition_restrict {r s : ℕ} {e e' : Frame} {U U' U₁ U₁' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} (h : IsTransition e U e' U' ψ k) (h1 : IsOpen U₁) (hs : U₁ ⊆ U) (h1' : IsOpen U₁')
    (hs' : U₁' ⊆ U') (hm : Set.MapsTo ψ U₁ U₁') : IsTransition e U₁ e' U₁' ψ k :=
  ⟨⟨h.isLocalIsometry.source_smoothOn.mono h1 hs, h.isLocalIsometry.target_smoothOn.mono h1' hs', h.isLocalIsometry.contDiffOn.mono hs, hm,
    fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hs hx), fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hs hx)⟩,
    h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 𝒜' : FiniteAtlas X}
  {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V}

def restrictToRefinement (hR : 𝒜'.Refines 𝒜 τ) {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P 𝒜'}
    (hk : ∀ j l, B'.liftedTransition j l = B.liftedTransition (τ j) (τ l)) (M : CompatibleMetric B) : CompatibleMetric B' where
  frame j := M.frame (τ j)
  frame_isSmoothOn j := (M.frame_isSmoothOn (τ j)).mono (isOpen_chartTarget 𝒜' j) (chartTarget_subset_of_refines hR j)
  isTransition j l := by
    rw [hk, transition_eq_of_refines hR]
    exact isTransition_restrict (M.isTransition (τ j) (τ l)) (isOpen_overlap 𝒜' j l) (overlap_subset_of_refines hR j l) (isOpen_chartTarget 𝒜' l)
      (chartTarget_subset_of_refines hR l) (by rw [← transition_eq_of_refines hR]; exact fun x hx => transition_mem_chartTarget j l hx)

@[simp] theorem restrictToRefinement_frame (hR : 𝒜'.Refines 𝒜 τ) {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P 𝒜'}
    (hk : ∀ j l, B'.liftedTransition j l = B.liftedTransition (τ j) (τ l)) (M : CompatibleMetric B) (j : Fin 𝒜'.numCharts) :
    (restrictToRefinement hR hk M).frame j = M.frame (τ j) := rfl

end

end AtlasRefinement
end MonopoleEquations
