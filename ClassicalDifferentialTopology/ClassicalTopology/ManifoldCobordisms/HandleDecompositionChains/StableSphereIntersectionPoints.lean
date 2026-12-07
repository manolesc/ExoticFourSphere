import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BoundaryCoefficientIntersectionNumber
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularFiltrationInduction
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CollarDeformationRetraction
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.EmbeddedCompactDomain
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.SublevelRelativeHomology

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology
open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology NondegenerateHeightFunction.DescendingDiscData

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}

namespace IndexWindowData

variable {l : ℕ} (D : IndexWindowData T ξ (l + 1))

omit D in
lemma infinite_univ_sphere : (Set.univ : Set (Sphere l)).Infinite := by
  obtain ⟨x₀⟩ : Nonempty (Sphere l) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine isPreconnected_univ_sphere.infinite_of_nontrivial ⟨x₀, mem_univ _, -x₀, mem_univ _, fun h => ?_⟩
  have h1 : (x₀ : EuclideanSpace ℝ (Fin (l + 1 + 1))) = -(x₀ : EuclideanSpace ℝ (Fin (l + 1 + 1))) := congrArg Subtype.val h
  have h2 : (x₀ : EuclideanSpace ℝ (Fin (l + 1 + 1))) = 0 := by
    have : (2 : ℝ) • (x₀ : EuclideanSpace ℝ (Fin (l + 1 + 1))) = 0 := by
      rw [two_smul]; nth_rw 2 [h1]; exact add_neg_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have := x₀.2
  rw [mem_sphere_zero_iff_norm, h2, norm_zero] at this
  exact zero_ne_one this

theorem exists_forall_mem_stableSphereIntersection_ne_neg : ∃ x₀ : Sphere l, ∀ p q, ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀ := by
  have hfin : (⋃ p : T.CriticalPointOfIndex (l + 1), ⋃ q : T.CriticalPointOfIndex (l + 1 + 1), (fun x : Sphere l => -x) '' D.stableSphereIntersection p q).Finite :=
    Set.finite_iUnion fun p => Set.finite_iUnion fun q => (D.stableSphereIntersection_finite p q).image _
  obtain ⟨x₀, -, hx₀⟩ := Set.Infinite.exists_notMem_finite (infinite_univ_sphere (l := l)) hfin
  refine ⟨x₀, fun p q x hx h => hx₀ ?_⟩
  exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, x, hx, by simp only [h, neg_neg]⟩⟩

lemma columnUnit_mul_self (q : T.CriticalPointOfIndex (l + 1 + 1)) (x₀ : Sphere l) : D.stableSphereSign q x₀ * D.stableSphereSign q x₀ = 1 := by
  unfold stableSphereSign
  have h1 := Int.isUnit_mul_self (isUnit_generatorSign (Classical.choice (nonempty_chartBall (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) (_root_.mem_chart_source _ x₀))))
  have h2 := basisSign_mul_self (chartFrameBasis x₀ (_root_.mem_chart_source _ x₀)) ((D.stableSphereOrientation q).toFun x₀)
  unfold chartFrameSign
  linear_combination (basisSign (chartFrameBasis x₀ (_root_.mem_chart_source _ x₀)) ((D.stableSphereOrientation q).toFun x₀) *
    basisSign (chartFrameBasis x₀ (_root_.mem_chart_source _ x₀)) ((D.stableSphereOrientation q).toFun x₀)) * h1 + h2

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
