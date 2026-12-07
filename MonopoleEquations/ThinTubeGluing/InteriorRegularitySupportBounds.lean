import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.InteriorEllipticEstimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InteriorRegularityInduction

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem jetNormSq_clm_apply_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {L : RealFourSpace → B →L[ℝ] A}
    {u : RealFourSpace → B} (hL : ContDiffOn ℝ ∞ L U) (hu : ContDiffOn ℝ ∞ u U) (k : ℕ) :
    jetNormSq k (fun y => L y (u y)) x ≤ ((k + 1) * ((2 : ℝ) ^ k) ^ 2) * (jetNormSq k L x * jetNormSq k u x) := by
  have hJ : 0 ≤ jetNormSq k L x * jetNormSq k u x :=
    mul_nonneg (JetNormCalculus.jetNormSq_nonneg k L x) (JetNormCalculus.jetNormSq_nonneg k u x)
  refine JetNormCalculus.jetNormSq_le_of_norm_iteratedFDeriv_le hJ fun j hj => ?_
  refine (JetNormCalculus.norm_iteratedFDeriv_clm_apply_le hU hx hL hu j).trans ?_
  have h1 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i L x‖ * ‖iteratedFDeriv ℝ (j - i) u x‖ ≤
      √(jetNormSq k L x * jetNormSq k u x) := by
    intro i hi
    rw [Real.sqrt_mul (JetNormCalculus.jetNormSq_nonneg k L x)]
    exact mul_le_mul (JetNormCalculus.norm_iteratedFDeriv_le_sqrt_jetNormSq (hi.trans hj) L x)
      (JetNormCalculus.norm_iteratedFDeriv_le_sqrt_jetNormSq ((Nat.sub_le j i).trans hj) u x) (norm_nonneg _)
      (Real.sqrt_nonneg _)
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i L x‖ *
        ‖iteratedFDeriv ℝ (j - i) u x‖
      = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i L x‖ * ‖iteratedFDeriv ℝ (j - i) u x‖) := by
        simp only [mul_assoc]
    _ ≤ 2 ^ j * √(jetNormSq k L x * jetNormSq k u x) :=
        JetNormCalculus.sum_choose_mul_le_two_pow_mul (t := fun i => ‖iteratedFDeriv ℝ i L x‖ *
          ‖iteratedFDeriv ℝ (j - i) u x‖) h1
    _ ≤ 2 ^ k * √(jetNormSq k L x * jetNormSq k u x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (Real.sqrt_nonneg _)

theorem exists_jetNormSq_clm_apply_le_mul {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {L : RealFourSpace → B →L[ℝ] A} (hL : ContDiffOn ℝ ∞ L U) (k : ℕ) : ∃ M, 0 ≤ M ∧
    ∀ u : RealFourSpace → B, ContDiffOn ℝ ∞ u U → ∀ x ∈ K, jetNormSq k (fun y => L y (u y)) x ≤ M * jetNormSq k u x := by
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn ((JetNormCalculus.continuousOn_jetNormSq hU hL k).mono hKU)
  refine ⟨((k + 1) * ((2 : ℝ) ^ k) ^ 2) * max C 0, mul_nonneg (by positivity) (le_max_right _ _), fun u hu x hx => ?_⟩
  refine (jetNormSq_clm_apply_le hU (hKU hx) hL hu k).trans ?_
  have hc : jetNormSq k L x ≤ max C 0 := by
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have key := mul_le_mul_of_nonneg_right hc (JetNormCalculus.jetNormSq_nonneg k u x)
  have hCk : (0 : ℝ) ≤ (k + 1) * ((2 : ℝ) ^ k) ^ 2 := by positivity
  calc _ ≤ ((k + 1) * ((2 : ℝ) ^ k) ^ 2) * (max C 0 * jetNormSq k u x) := mul_le_mul_of_nonneg_left key hCk
    _ = _ := by ring

theorem integralJetNormSq_le_of_eq_zero_off {K1 K' U : Set RealFourSpace} (hK1 : IsCompact K1) (hK' : IsCompact K') (h1' : K1 ⊆ K')
    (hU : IsOpen U) (hK1U : K1 ⊆ U) {k m : ℕ} {φ : RealFourSpace → A} {ψ : RealFourSpace → B} {C : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hle : ∀ x ∈ K1, jetNormSq k φ x ≤ C * jetNormSq m ψ x)
    (h0 : ∀ x ∈ K', x ∉ K1 → jetNormSq k φ x = 0) : integralJetNormSq K' k φ ≤ C * integralJetNormSq K1 m ψ := by
  unfold integralJetNormSq
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK'.isClosed.measurableSet h1'
    (fun x hx => h0 x hx.1 hx.2), ← integral_const_mul]
  exact FirstOrderOperatorEstimate.setIntegral_mono_of_nonneg hK1 (fun x _ => JetNormCalculus.jetNormSq_nonneg k φ x)
    ((FirstOrderOperatorEstimate.integrableOn_jetNormSq_of_contDiffOn hK1 hU hK1U hψ m).const_mul C) hle

theorem jetNormSq_eq_zero_of_not_mem {K1 : Set RealFourSpace} (hK1 : IsClosed K1) {φ : RealFourSpace → A} (h : ∀ y ∉ K1, φ y = 0) (k : ℕ) :
    ∀ x ∉ K1, jetNormSq k φ x = 0 := by
  intro x hx
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : A) := by
    filter_upwards [hK1.isOpen_compl.mem_nhds hx] with y hy
    exact h y hy
  rw [FirstOrderOperatorEstimate.jetNormSq_congr_of_eventuallyEq hev]
  unfold jetNormSq
  simp

theorem fderiv_eq_zero_of_not_mem {K1 : Set RealFourSpace} (hK1 : IsClosed K1) {φ : RealFourSpace → A} (h : ∀ y ∉ K1, φ y = 0) :
    ∀ y ∉ K1, fderiv ℝ φ y = 0 := by
  intro y hy
  have hev : φ =ᶠ[𝓝 y] fun _ => (0 : A) := by
    filter_upwards [hK1.isOpen_compl.mem_nhds hy] with z hz
    exact h z hz
  rw [hev.fderiv_eq]
  simp

end InteriorRegularityInduction
end MonopoleEquations
