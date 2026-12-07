import MonopoleEquations.NeckMetricEstimates.SpinLiftedTransition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace SpinCocycleLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

section
variable {𝒜 : FiniteAtlas X} {N : Fin 4 → Set (RealFourSpace →L[ℝ] RealFourSpace)} {p q : Fin 4 → (RealFourSpace →L[ℝ] RealFourSpace) → ℍ}
  {Oo : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {𝒜' : FiniteAtlas X} {σ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}
  {idx : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → Fin 4} {Ω : Set X}

variable (p Oo σ idx) in
def cocycleSignQuaternion (j l m : Fin 𝒜'.numCharts) (y : RealFourSpace) : ℍ :=
  star (p (idx j l) (Oo (σ j) (σ l) y)) * star (p (idx l m) (Oo (σ l) (σ m) (𝒜'.transition j l y))) *
    p (idx j m) (Oo (σ j) (σ m) y)

theorem liftedTransition_mul_eq_sign_mul (h : SpinLiftHypotheses N p q Oo σ idx Ω) {j l m : Fin 𝒜'.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒜'.overlap j l ∩ 𝒜'.overlap j m) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      liftedTransition p q Oo σ idx j l y * liftedTransition p q Oo σ idx l m (𝒜'.transition j l y) =
        diagonalGaugeElement (ε : ℍ) (ε : ℍ) * liftedTransition p q Oo σ idx j m y ∧ (cocycleSignQuaternion p Oo σ idx j l m y).re = ε := by
  have hy' : 𝒜'.transition j l y ∈ 𝒜'.overlap l m := h.isAdmissible.transition_mem_overlap_of_mem_inter j l m y hy
  obtain ⟨a1, b1, c1⟩ := norm_lift_eq_one_and_leftRightMulCLM_eq h hy.1
  obtain ⟨a2, b2, c2⟩ := norm_lift_eq_one_and_leftRightMulCLM_eq h hy'
  obtain ⟨a3, b3, c3⟩ := norm_lift_eq_one_and_leftRightMulCLM_eq h hy.2
  have hc : leftRightMulCLM (p (idx l m) (Oo (σ l) (σ m) (𝒜'.transition j l y))) (q (idx l m) (Oo (σ l) (σ m) (𝒜'.transition j l y))) *
      leftRightMulCLM (p (idx j l) (Oo (σ j) (σ l) y)) (q (idx j l) (Oo (σ j) (σ l) y)) =
      leftRightMulCLM (p (idx j m) (Oo (σ j) (σ m) y)) (q (idx j m) (Oo (σ j) (σ m) y)) := by
    rw [c1, c2, c3, refines_transition_eq h.refines]
    exact h.transition_cocycle _ _ _ y ⟨refines_overlap_subset h.refines j l hy.1, refines_overlap_subset h.refines j m hy.2⟩
  obtain ⟨ε, hε, e1, e2⟩ := exists_sign_star_mul_star_of_leftRightMulCLM_mul h.leftRightMulIsDoubleCover a1 b1 a2 b2 a3 b3 hc
  refine ⟨ε, hε, ?_, ?_⟩
  · simp only [liftedTransition]
    rw [diagonalGaugeElement_mul, diagonalGaugeElement_mul, e1, e2]
  · simp only [cocycleSignQuaternion]
    rw [e1, mul_assoc, (star_mul_self_eq_one_of_norm_eq_one a3).1, mul_one]
    simp

theorem continuousOn_cocycleSignQuaternion (h : SpinLiftHypotheses N p q Oo σ idx Ω) (j l m : Fin 𝒜'.numCharts) :
    ContinuousOn (cocycleSignQuaternion p Oo σ idx j l m) (𝒜'.overlap j l ∩ 𝒜'.overlap j m) := by
  have h1 := (contDiffOn_quaternionLifts h j l).1.continuousOn.mono (Set.inter_subset_left (t := 𝒜'.overlap j m))
  have h2 := (contDiffOn_quaternionLifts h l m).1.continuousOn.comp
    ((h.isAdmissible.contDiffOn_transition j l).continuousOn.mono (Set.inter_subset_left (t := 𝒜'.overlap j m)))
    (fun y hy => h.isAdmissible.transition_mem_overlap_of_mem_inter j l m y hy)
  have h3 := (contDiffOn_quaternionLifts h j m).1.continuousOn.mono (Set.inter_subset_right (s := 𝒜'.overlap j l))
  exact (h1.star.mul h2.star).mul h3

theorem liftedTransition_cocycle_eventually (h : SpinLiftHypotheses N p q Oo σ idx Ω) (j l m : Fin 𝒜'.numCharts) :
    ∀ x ∈ 𝒜'.overlap j l ∩ 𝒜'.overlap j m, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ y in 𝓝 x, liftedTransition p q Oo σ idx j l y * liftedTransition p q Oo σ idx l m (𝒜'.transition j l y) =
        diagonalGaugeElement (ε : ℍ) (ε : ℍ) * liftedTransition p q Oo σ idx j m y := by
  intro x hx
  have hS : 𝒜'.overlap j l ∩ 𝒜'.overlap j m ∈ 𝓝 x :=
    ((h.isAdmissible.isOpen_overlap j l).inter (h.isAdmissible.isOpen_overlap j m)).mem_nhds hx
  have hc : ContinuousAt (fun y => (cocycleSignQuaternion p Oo σ idx j l m y).re) x :=
    Quaternion.continuous_re.continuousAt.comp ((continuousOn_cocycleSignQuaternion h j l m).continuousAt hS)
  obtain ⟨εx, hεx, -, hrx⟩ := liftedTransition_mul_eq_sign_mul h hx
  have hI := hc.eventually_mem (Ioo_mem_nhds (a := (cocycleSignQuaternion p Oo σ idx j l m x).re - 1)
    (b := (cocycleSignQuaternion p Oo σ idx j l m x).re + 1) (by linarith) (by linarith))
  refine ⟨εx, hεx, ?_⟩
  filter_upwards [hS, hI] with y hy hyI
  obtain ⟨εy, hεy, hk, hry⟩ := liftedTransition_mul_eq_sign_mul h hy
  have : εy = εx := by
    simp only [Set.mem_Ioo] at hyI
    rw [hry, hrx] at hyI
    rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;> first | rfl | norm_num at hyI
  rw [← this]; exact hk

end
end SpinCocycleLift
end MonopoleEquations
