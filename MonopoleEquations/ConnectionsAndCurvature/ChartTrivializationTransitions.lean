import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace ChartTransitionTrivialization
open QuaternionStarNorm

variable {r s : ℕ}

theorem star_mul_self_fst_snd_eq_one_of_mem_unitary {u : SpinGaugeMonoid r s} (hu : u ∈ unitary (SpinGaugeMonoid r s)) :
    star u.1 * u.1 = 1 ∧ u.1 * star u.1 = 1 ∧ star u.2.1 * u.2.1 = 1 ∧ u.2.1 * star u.2.1 = 1 := by
  rw [Unitary.mem_iff] at hu
  obtain ⟨h1, h2⟩ := hu
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.fst h2
  have b1 := congrArg (fun z : SpinGaugeMonoid r s => z.2.1) h1
  have b2 := congrArg (fun z : SpinGaugeMonoid r s => z.2.1) h2
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star, Prod.fst_one,
    Prod.snd_one] at a1 a2 b1 b2
  exact ⟨a1, a2, b1, b2⟩

theorem norm_fst_snd_eq_one_of_mem_unitary {u : SpinGaugeMonoid r s} (hu : u ∈ unitary (SpinGaugeMonoid r s)) : ‖u.1‖ = 1 ∧ ‖u.2.1‖ = 1 :=
  ⟨(quaternion_star_mul_self_eq_one_iff_norm _).1 (star_mul_self_fst_snd_eq_one_of_mem_unitary hu).1, (quaternion_star_mul_self_eq_one_iff_norm _).1 (star_mul_self_fst_snd_eq_one_of_mem_unitary hu).2.2.1⟩

theorem mk_star_star_one_mem_unitary {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ((star p, star q, 1) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star, Prod.fst_one,
      Prod.snd_one, star_star, star_one, mul_one]
  · exact (quaternion_mul_star_self_eq_one_iff_norm p).2 hp
  · exact (quaternion_mul_star_self_eq_one_iff_norm q).2 hq
  · exact (quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  · exact (quaternion_star_mul_self_eq_one_iff_norm q).2 hq

theorem quaternionCoords_eq_inner (x : ℍ) (m : Fin 4) : quaternionCoords x m = ⟪quaternionBasis m, x⟫ := by
  rw [quaternion_inner_eq_coords]; fin_cases m <;> simp [quaternionCoords, quaternionBasis, quaternionMk]

def starCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by ext <;> simp }

theorem contDiff_leftRightMulCLM : ContDiff ℝ ∞ (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_piLp]
  intro m
  have e : (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2 v m) =
      fun pq => ∑ n, ⟪quaternionBasis m, pq.1 * quaternionBasis n * star pq.2⟫ * v n := by
    funext pq
    simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords_eq_inner]
  rw [e]
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ contDiff_const
  refine (innerSL ℝ (quaternionBasis m)).contDiff.comp ?_
  exact (contDiff_fst.mul contDiff_const).mul (starCLM.contDiff.comp contDiff_snd)

theorem det_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det := by
  show LinearMap.det ((f : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (g : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  exact LinearMap.det_comp _ _

theorem eq_of_comp_eq_comp_of_isInvertible {e f g : RealFourSpace →L[ℝ] RealFourSpace} (he : e.IsInvertible) (h : e ∘L f = e ∘L g) : f = g := by
  obtain ⟨E, rfl⟩ := he
  have := congrArg (fun t => (E.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L t) h
  simpa [← ContinuousLinearMap.comp_assoc] using this

theorem leftRightMulCLM_star_mul_and_mul_star_eq_one [Fact LeftRightMulIsDoubleCover] {u : SpinGaugeMonoid r s} (hu : u ∈ unitary (SpinGaugeMonoid r s)) :
    leftRightMulCLM (star u.1) (star u.2.1) * leftRightMulCLM u.1 u.2.1 = 1 ∧
      leftRightMulCLM u.1 u.2.1 * leftRightMulCLM (star u.1) (star u.2.1) = 1 := by
  obtain ⟨hm, h1, -, -⟩ := (Fact.out : LeftRightMulIsDoubleCover)
  obtain ⟨a1, a2, b1, b2⟩ := star_mul_self_fst_snd_eq_one_of_mem_unitary hu
  exact ⟨by rw [← hm, a1, b1, h1], by rw [← hm, a2, b2, h1]⟩

theorem contDiffOn_star_comp {f : RealFourSpace → ℍ} {S : Set RealFourSpace} (h : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun y => star (f y)) S := starCLM.contDiff.comp_contDiffOn h

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 𝒜' : FiniteAtlas X)

theorem isOpen_mapOverlap (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) : IsOpen (𝒜.mapOverlap 𝒜' id Set.univ a b) := by
  have : 𝒜.mapOverlap 𝒜' id Set.univ a b = (𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' (𝒜'.chart b).source := by
    simp [FiniteAtlas.mapOverlap]
  rw [this]; exact (𝒜.chart a).isOpen_inter_preimage_symm (𝒜'.chart b).open_source

theorem isOpen_overlap (a a' : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a a') :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart a').open_source

theorem mapInCoords_mem_mapOverlap_and_left_inv {a : Fin 𝒜.numCharts} {b : Fin 𝒜'.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.mapOverlap 𝒜' id Set.univ a b) :
    𝒜.mapInCoords 𝒜' id a b x ∈ 𝒜'.mapOverlap 𝒜 id Set.univ b a ∧
      𝒜'.mapInCoords 𝒜 id b a (𝒜.mapInCoords 𝒜' id a b x) = x := by
  obtain ⟨hx1, -, hx2⟩ := hx
  simp only [Set.mem_preimage, id] at hx2
  have e1 : (𝒜'.chart b).symm (𝒜'.chart b ((𝒜.chart a).symm x)) = (𝒜.chart a).symm x := (𝒜'.chart b).left_inv hx2
  refine ⟨⟨(𝒜'.chart b).map_source hx2, trivial, ?_⟩, ?_⟩
  · simp only [FiniteAtlas.mapInCoords, Function.comp, id, Set.mem_preimage]
    rw [e1]; exact (𝒜.chart a).map_target hx1
  · simp only [FiniteAtlas.mapInCoords, Function.comp, id]
    rw [e1]; exact (𝒜.chart a).right_inv hx1

theorem transition_mem_mapOverlap_and_mapInCoords_comp {a a' : Fin 𝒜.numCharts} {b : Fin 𝒜'.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a a' ∩ 𝒜.mapOverlap 𝒜' id Set.univ a b) :
    𝒜.transition a a' x ∈ 𝒜.mapOverlap 𝒜' id Set.univ a' b ∧
      𝒜.mapInCoords 𝒜' id a' b (𝒜.transition a a' x) = 𝒜.mapInCoords 𝒜' id a b x := by
  obtain ⟨⟨-, h1⟩, h2, -, h3⟩ := hx
  simp only [Set.mem_preimage, id] at h1 h3
  have e1 : (𝒜.chart a').symm (𝒜.chart a' ((𝒜.chart a).symm x)) = (𝒜.chart a).symm x := (𝒜.chart a').left_inv h1
  refine ⟨⟨(𝒜.chart a').map_source h1, trivial, ?_⟩, ?_⟩
  · simp only [FiniteAtlas.transition, Function.comp, id, Set.mem_preimage]
    rw [e1]; exact h3
  · simp only [FiniteAtlas.mapInCoords, FiniteAtlas.transition, Function.comp, id]
    rw [e1]

theorem mapInCoords_eventuallyEq_comp_transition {a a' : Fin 𝒜.numCharts} (b : Fin 𝒜'.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a a') :
    𝒜.mapInCoords 𝒜' id a b =ᶠ[𝓝 x] 𝒜.mapInCoords 𝒜' id a' b ∘ 𝒜.transition a a' := by
  filter_upwards [(isOpen_overlap 𝒜 a a').mem_nhds hx] with x' hx'
  obtain ⟨-, h1⟩ := hx'
  simp only [Set.mem_preimage] at h1
  simp only [FiniteAtlas.mapInCoords, FiniteAtlas.transition, Function.comp, id]
  rw [(𝒜.chart a').left_inv h1]

theorem mapInCoords_mem_overlap_and_transition_comp {a a' : Fin 𝒜.numCharts} {b : Fin 𝒜'.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒜'.mapOverlap 𝒜 id Set.univ b a ∩ 𝒜'.mapOverlap 𝒜 id Set.univ b a') :
    𝒜'.mapInCoords 𝒜 id b a y ∈ 𝒜.overlap a a' ∧ 𝒜.transition a a' (𝒜'.mapInCoords 𝒜 id b a y) = 𝒜'.mapInCoords 𝒜 id b a' y := by
  obtain ⟨⟨-, -, h1⟩, -, -, h2⟩ := hy
  simp only [Set.mem_preimage, id] at h1 h2
  have e1 : (𝒜.chart a).symm (𝒜.chart a ((𝒜'.chart b).symm y)) = (𝒜'.chart b).symm y := (𝒜.chart a).left_inv h1
  refine ⟨⟨(𝒜.chart a).map_source h1, ?_⟩, ?_⟩
  · simp only [FiniteAtlas.mapInCoords, Function.comp, id, Set.mem_preimage]; rw [e1]; exact h2
  · simp only [FiniteAtlas.mapInCoords, FiniteAtlas.transition, Function.comp, id]; rw [e1]

theorem exists_mem_mapOverlap_of_mem_chartTarget (b : Fin 𝒜'.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜'.chartTarget b) : ∃ a, y ∈ 𝒜'.mapOverlap 𝒜 id Set.univ b a := by
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source ((𝒜'.chart b).symm y)
  exact ⟨a, hy, trivial, ha⟩

end

end ChartTransitionTrivialization
end MonopoleEquations
