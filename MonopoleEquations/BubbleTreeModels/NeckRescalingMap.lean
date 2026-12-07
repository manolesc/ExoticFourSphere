import MonopoleEquations.BubbleTreeModels.NeckTransitionLimitWithoutParentVertex
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem rescalingMap_eq (e : Frame) (w : RealFourSpace) (μ : ℝ) (pq : ℍ × ℍ) :
    rescalingMap e w μ pq = fun u => w + (μ • (e w ∘L leftRightMulCLM (star pq.1) (star pq.2))) u := by
  funext u; simp [rescalingMap]

theorem rescalingMap_mem_segment (e : Frame) (w : RealFourSpace) (μ : ℝ) (pq : ℍ × ℍ) {X X' y : RealFourSpace} (hy : y ∈ segment ℝ X X') :
    rescalingMap e w μ pq y ∈ segment ℝ (rescalingMap e w μ pq X) (rescalingMap e w μ pq X') := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [rescalingMap_eq]
  simp only [map_add, map_smul, smul_add]
  generalize (μ • (e w ∘L leftRightMulCLM (star pq.1) (star pq.2))) = L
  have h1 : a • w + b • w = w := by rw [← add_smul, hab, one_smul]
  calc _ = (a • w + b • w) + (a • L X + b • L X') := by abel
    _ = _ := by rw [h1]

theorem segmentParallelTransport_rescalingMap_eq [Fact SegmentParallelTransportProperties] (e : Frame) (A : GaugePotential r s) (w : RealFourSpace) (μ : ℝ) {pq : ℍ × ℍ} (h1 : ‖pq.1‖ = 1)
    (h2 : ‖pq.2‖ = 1) (hw : (e w).IsInvertible) {X X' : RealFourSpace}
    (hs : ∀ x ∈ segment ℝ (rescalingMap e w μ pq X) (rescalingMap e w μ pq X'), (e x).IsInvertible) :
    segmentParallelTransport (coordinatePotential e A) (rescalingMap e w μ pq X) (rescalingMap e w μ pq X') =
      segmentParallelTransport (coordinatePotential (rescaledFrame e w μ pq) (rescaledPotential e A w μ pq)) X X' := by
  have P := (Fact.out : SegmentParallelTransportProperties) r s
  rw [segmentParallelTransport_congr (A' := pullbackPotential (coordinatePotential e A) (rescalingMap e w μ pq)
    (fun _ => μ • (e w ∘L leftRightMulCLM (star pq.1) (star pq.2)))) fun y hy =>
      P.2.2.1 e A w μ pq y h1 h2 hw (hs _ (rescalingMap_mem_segment e w μ pq hy))]
  rw [rescalingMap_eq, P.2.1]

theorem norm_eq_one_of_star_mul_self {q : ℍ} (h : star q * q = 1) : ‖q‖ = 1 := by
  have h2 := CStarRing.norm_star_mul_self (x := q)
  rw [h, norm_one] at h2
  nlinarith [norm_nonneg q]

theorem norm_components_eq_one_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 := by
  have h := hk.1
  exact ⟨norm_eq_one_of_star_mul_self (congrArg Prod.fst h), norm_eq_one_of_star_mul_self (congrArg (fun x => x.2.1) h)⟩

theorem norm_leftRightMulCLM_apply [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) : ‖leftRightMulCLM p q v‖ = ‖v‖ :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p q hp hq).1 v

theorem leftRightMulCLM_star_apply_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) :
    leftRightMulCLM (star p) (star q) (leftRightMulCLM p q v) = v := by
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) (leftRightMulCLM_comp_star_eq_id hp hq).2
  simpa using this

theorem norm_star_eq_one {p : ℍ} (hp : ‖p‖ = 1) : ‖star p‖ = 1 := by rw [norm_star, hp]

end NeckTransitionConvergence
end MonopoleEquations
