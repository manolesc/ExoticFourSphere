import MonopoleEquations.NeckMetricEstimates.SpinLiftingRefinement
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace SpinCocycleLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

section
variable {𝒜 : FiniteAtlas X} (N : Fin 4 → Set (RealFourSpace →L[ℝ] RealFourSpace)) (p q : Fin 4 → (RealFourSpace →L[ℝ] RealFourSpace) → ℍ)
  (Oo : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) {𝒜' : FiniteAtlas X} (σ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts)
  (idx : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → Fin 4)

def liftedTransition (j l : Fin 𝒜'.numCharts) (y : RealFourSpace) : SpinGaugeMonoid 2 2 :=
  diagonalGaugeElement (star (p (idx j l) (Oo (σ j) (σ l) y))) (star (q (idx j l) (Oo (σ j) (σ l) y)))

structure SpinLiftHypotheses (Ω : Set X) : Prop where
  refines : 𝒜'.Refines 𝒜 σ
  transition_mem_liftDomain : ∀ j l, ∀ y ∈ 𝒜'.overlap j l, Oo (σ j) (σ l) y ∈ N (idx j l)
  isOpen_liftDomain : ∀ i, IsOpen (N i)
  contDiffOn_leftLift : ∀ i, ContDiffOn ℝ ∞ (p i) (N i)
  contDiffOn_rightLift : ∀ i, ContDiffOn ℝ ∞ (q i) (N i)
  norm_eq_one_and_leftRightMul_eq : ∀ i, ∀ O ∈ N i, (∀ v, ‖O v‖ = ‖v‖) → 0 < O.det →
    ‖p i O‖ = 1 ∧ ‖q i O‖ = 1 ∧ leftRightMulCLM (p i O) (q i O) = O
  contDiffOn_transition : ∀ a b, ContDiffOn ℝ ∞ (Oo a b) (𝒜.overlap a b)
  transition_isOrientedOrthogonal : ∀ a b, ∀ x ∈ 𝒜.overlap a b, IsOrientedOrthogonalNormalizingIf (Oo a b x) ((𝒜.chart a).symm x ∈ Ω)
  transition_cocycle : ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c, Oo b c (𝒜.transition a b x) * Oo a b x = Oo a c x
  isAdmissible : 𝒜'.IsAdmissible
  leftRightMulIsDoubleCover : LeftRightMulIsDoubleCover

variable {N p q Oo σ idx} {Ω : Set X}

theorem norm_lift_eq_one_and_leftRightMulCLM_eq (h : SpinLiftHypotheses N p q Oo σ idx Ω) {j l : Fin 𝒜'.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜'.overlap j l) :
    ‖p (idx j l) (Oo (σ j) (σ l) y)‖ = 1 ∧ ‖q (idx j l) (Oo (σ j) (σ l) y)‖ = 1 ∧
      leftRightMulCLM (p (idx j l) (Oo (σ j) (σ l) y)) (q (idx j l) (Oo (σ j) (σ l) y)) = Oo (σ j) (σ l) y := by
  have hl := h.transition_isOrientedOrthogonal _ _ y (refines_overlap_subset h.refines j l hy)
  exact h.norm_eq_one_and_leftRightMul_eq _ _ (h.transition_mem_liftDomain j l y hy) hl.1 hl.2.1

theorem contDiffOn_quaternionLifts (h : SpinLiftHypotheses N p q Oo σ idx Ω) (j l : Fin 𝒜'.numCharts) :
    ContDiffOn ℝ ∞ (fun y => p (idx j l) (Oo (σ j) (σ l) y)) (𝒜'.overlap j l) ∧
      ContDiffOn ℝ ∞ (fun y => q (idx j l) (Oo (σ j) (σ l) y)) (𝒜'.overlap j l) := by
  have hO := (h.contDiffOn_transition (σ j) (σ l)).mono (refines_overlap_subset h.refines j l)
  exact ⟨(h.contDiffOn_leftLift _).comp hO (fun y hy => h.transition_mem_liftDomain j l y hy), (h.contDiffOn_rightLift _).comp hO (fun y hy => h.transition_mem_liftDomain j l y hy)⟩

theorem contDiffOn_liftedTransition (h : SpinLiftHypotheses N p q Oo σ idx Ω) (j l : Fin 𝒜'.numCharts) :
    ContDiffOn ℝ ∞ (liftedTransition p q Oo σ idx j l) (𝒜'.overlap j l) := by
  obtain ⟨h1, h2⟩ := contDiffOn_quaternionLifts h j l
  exact contDiff_diagonalGaugeElement.comp_contDiffOn ((contDiffOn_star h1).prodMk (contDiffOn_star h2))

theorem liftedTransition_mem_unitary (h : SpinLiftHypotheses N p q Oo σ idx Ω) (j l : Fin 𝒜'.numCharts) :
    ∀ y ∈ 𝒜'.overlap j l, liftedTransition p q Oo σ idx j l y ∈ unitary (SpinGaugeMonoid 2 2) := by
  intro y hy
  obtain ⟨h1, h2, _⟩ := norm_lift_eq_one_and_leftRightMulCLM_eq h hy
  exact diagonalGaugeElement_mem_unitary (by rw [norm_star, h1]) (by rw [norm_star, h2])

theorem frameChange_liftedTransition (h : SpinLiftHypotheses N p q Oo σ idx Ω) (j l : Fin 𝒜'.numCharts) :
    ∀ y ∈ 𝒜'.overlap j l, SpinGaugeMonoid.frameChange (liftedTransition p q Oo σ idx j l) y = Oo (σ j) (σ l) y := by
  intro y hy
  exact (frameChange_diagonalGaugeElement_star (fun y => p (idx j l) (Oo (σ j) (σ l) y))
    (fun y => q (idx j l) (Oo (σ j) (σ l) y)) y).trans (norm_lift_eq_one_and_leftRightMulCLM_eq h hy).2.2

theorem star_eq_sign_mul_star_of_mul_star_eq {A C ε : ℍ} (hC : ‖C‖ = 1) (h : A * star C = ε) (hε : ε = 1 ∨ ε = -1) :
    star A = ε * star C := by
  have hA : A = ε * C := by rw [← h, mul_assoc, (star_mul_self_eq_one_of_norm_eq_one hC).1, mul_one]
  rcases hε with rfl | rfl <;> simp [hA]

theorem exists_sign_star_mul_star_of_leftRightMulCLM_mul (hAct : LeftRightMulIsDoubleCover) {P1 Q1 P₂ Q2 P3 Q3 : ℍ} (h1 : ‖P1‖ = 1) (h1' : ‖Q1‖ = 1)
    (h2 : ‖P₂‖ = 1) (h2' : ‖Q2‖ = 1) (h3 : ‖P3‖ = 1) (h3' : ‖Q3‖ = 1)
    (h : leftRightMulCLM P₂ Q2 * leftRightMulCLM P1 Q1 = leftRightMulCLM P3 Q3) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      star P1 * star P₂ = (ε : ℍ) * star P3 ∧ star Q1 * star Q2 = (ε : ℍ) * star Q3 := by
  have m := hAct.1
  have e1 : leftRightMulCLM (P₂ * P1 * star P3) (Q2 * Q1 * star Q3) = 1 := by
    rw [m, m, h, ← m, (star_mul_self_eq_one_of_norm_eq_one h3).2, (star_mul_self_eq_one_of_norm_eq_one h3').2, hAct.2.1]
  have n1 : ‖P₂ * P1 * star P3‖ = 1 := by simp [norm_mul, norm_star, h1, h2, h3]
  have n2 : ‖Q2 * Q1 * star Q3‖ = 1 := by simp [norm_mul, norm_star, h1', h2', h3']
  rcases ((hAct.2.2.1 _ _ n1 n2).2.2 e1) with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [← star_mul, star_eq_sign_mul_star_of_mul_star_eq h3 hp (Or.inl rfl)]; simp
    · rw [← star_mul, star_eq_sign_mul_star_of_mul_star_eq h3' hq (Or.inl rfl)]; simp
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [← star_mul, star_eq_sign_mul_star_of_mul_star_eq h3 hp (Or.inr rfl)]; simp
    · rw [← star_mul, star_eq_sign_mul_star_of_mul_star_eq h3' hq (Or.inr rfl)]; simp

end
end SpinCocycleLift
end MonopoleEquations
