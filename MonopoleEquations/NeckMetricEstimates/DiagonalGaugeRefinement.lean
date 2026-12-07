import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasSmoothGluing
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.ConnectionsAndCurvature.SmoothSectionCalculus
import MonopoleEquations.ConnectionsAndCurvature.SmallOverlapRefinement
import MonopoleEquations.ConnectionsAndCurvature.FineAtlasRefinement
import MonopoleEquations.ConnectionsAndCurvature.LinearODEWellPosedness
import MonopoleEquations.ConnectionsAndCurvature.UnitaryCocycleCoboundary
import MonopoleEquations.ConnectionsAndCurvature.SpinLiftExistence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace SpinCocycleLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hVU, fun x hx => h.isInvertible x (hVU hx)⟩

theorem isLocalIsometry_mono {e e' : Frame} {U U' V V' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O O' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h : e.IsLocalIsometry U e' U' ψ O) (hV : IsOpen V) (hVU : V ⊆ U) (he' : e'.IsSmoothOn V')
    (hm : MapsTo ψ V V') (hO : ∀ x ∈ V, O' x = O x) : e.IsLocalIsometry V e' V' ψ O' := by
  refine ⟨isSmoothOn_mono h.source_smoothOn hV hVU, he', h.contDiffOn.mono hVU, hm, fun x hx v => ?_, fun x hx => ?_⟩
  · rw [hO x hx]; exact h.norm_frameChange_apply x (hVU hx) v
  · rw [hO x hx]; exact h.fderiv_comp_frame_eq x (hVU hx)

theorem star_mul_self_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  have h1 : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  refine ⟨h1, ?_⟩
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem diagonalGaugeElement_mul (p q p' q' : ℍ) : diagonalGaugeElement p q * diagonalGaugeElement p' q' = diagonalGaugeElement (p * p') (q * q') := by
  simp only [diagonalGaugeElement, Prod.mk_mul_mk, mul_one]
  congr 3
  funext i; fin_cases i <;> rfl

theorem diagonalGaugeElement_one : diagonalGaugeElement 1 1 = 1 := by
  simp only [diagonalGaugeElement]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i; fin_cases i <;> rfl

theorem diagonalGaugeElement_mem_unitary {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : diagonalGaugeElement p q ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨h1, h2⟩ := star_mul_self_eq_one_of_norm_eq_one hp
  obtain ⟨h3, h4⟩ := star_mul_self_eq_one_of_norm_eq_one hq
  rw [Unitary.mem_iff]
  constructor
  · simp only [diagonalGaugeElement, Prod.star_def, Prod.mk_mul_mk, star_one, mul_one, h1, h3]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext i; fin_cases i <;> simp [h1]
  · simp only [diagonalGaugeElement, Prod.star_def, Prod.mk_mul_mk, star_one, mul_one, h2, h4]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext i; fin_cases i <;> simp [h2]

theorem contDiff_diagonalGaugeElement : ContDiff ℝ ∞ (fun z : ℍ × ℍ => diagonalGaugeElement z.1 z.2) := by
  have h2 : ContDiff ℝ ∞ (fun z : ℍ × ℍ => (![z.1, z.1] : Fin 2 → ℍ)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> exact contDiff_fst
  exact contDiff_fst.prodMk (contDiff_snd.prodMk (h2.prodMk contDiff_const))

theorem contDiffOn_star {f : RealFourSpace → ℍ} {S : Set RealFourSpace} (h : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun y => star (f y)) S :=
  let L : ℍ →ₗ[ℝ] ℍ := { toFun := star, map_add' := star_add, map_smul' := fun c x => Quaternion.star_smul c x }
  (LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn h

theorem frameChange_diagonalGaugeElement_star (p q : RealFourSpace → ℍ) (y : RealFourSpace) :
    SpinGaugeMonoid.frameChange (fun y => diagonalGaugeElement (star (p y)) (star (q y))) y = leftRightMulCLM (p y) (q y) := by
  simp [SpinGaugeMonoid.frameChange, diagonalGaugeElement]

section
variable {𝒜 𝒜' : FiniteAtlas X} {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}

theorem refines_chartTarget_subset (hR : 𝒜'.Refines 𝒜 τ) (j) : 𝒜'.chartTarget j ⊆ 𝒜.chartTarget (τ j) := by
  intro y hy
  have h1 := (𝒜'.chart j).map_target hy
  have h2 := (𝒜'.chart j).right_inv hy
  have h3 : (𝒜'.chart j) ((𝒜'.chart j).symm y) = 𝒜.chart (τ j) ((𝒜'.chart j).symm y) := by rw [(hR j).2.1]
  rw [← h2, h3]
  exact (𝒜.chart (τ j)).map_source ((hR j).1 h1)

theorem refines_chart_symm_apply (hR : 𝒜'.Refines 𝒜 τ) (j) (y : RealFourSpace) : (𝒜'.chart j).symm y = (𝒜.chart (τ j)).symm y := by
  rw [(hR j).2.2]

theorem refines_overlap_subset (hR : 𝒜'.Refines 𝒜 τ) (j l) : 𝒜'.overlap j l ⊆ 𝒜.overlap (τ j) (τ l) := by
  intro y ⟨h1, h2⟩
  refine ⟨refines_chartTarget_subset hR j h1, ?_⟩
  show (𝒜.chart (τ j)).symm y ∈ (𝒜.chart (τ l)).source
  rw [← refines_chart_symm_apply hR]
  exact (hR l).1 h2

theorem refines_transition_eq (hR : 𝒜'.Refines 𝒜 τ) (j l) : 𝒜'.transition j l = 𝒜.transition (τ j) (τ l) := by
  funext y
  simp only [FiniteAtlas.transition, Function.comp_apply]
  rw [refines_chart_symm_apply hR, (hR l).2.1]

theorem refines_chart_source_subset (hR : 𝒜'.Refines 𝒜 τ) (j) : (𝒜'.chart j).source ⊆ (𝒜.chart (τ j)).source := (hR j).1

end
end SpinCocycleLift
end MonopoleEquations
