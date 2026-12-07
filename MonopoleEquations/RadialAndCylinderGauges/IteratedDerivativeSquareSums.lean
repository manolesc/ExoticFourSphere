import MonopoleEquations.RadialAndCylinderGauges.IteratedDerivativeTupleSums
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

theorem one_le_top_withTop : (1 : WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_one]; exact WithTop.coe_le_coe.2 le_top

theorem top_ne_zero_withTop : (∞ : WithTop ℕ∞) ≠ 0 := by
  rw [← WithTop.coe_zero]; exact fun h => ENat.top_ne_zero (WithTop.coe_injective h)

theorem mul_le_mul_sq_add_inv_mul_sq (l : ℝ) (hl : 0 < l) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ l * a ^ 2 + l⁻¹ * b ^ 2 := by
  have h : l * a ^ 2 + l⁻¹ * b ^ 2 - a * b = ((l * a - b) ^ 2 + l * a * b) / l := by
    field_simp; ring
  have : 0 ≤ ((l * a - b) ^ 2 + l * a * b) / l := by positivity
  linarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integral_norm_sq_partialDeriv_le (hD : DbarIntegralIdentities) (w : ℂ → E) (hw : ContDiff ℝ ∞ w) (hws : HasCompactSupport w) (b : Bool)
    (l : ℝ) (hl : 0 < l) :
    ∫ z, ‖partialDeriv b w z‖ ^ 2 ≤ l * (∫ z, ‖w z‖ ^ 2) + l⁻¹ * ∫ z, ‖partialDeriv b (partialDeriv b w) z‖ ^ 2 := by
  have hw1 := contDiff_partialDeriv b hw
  have hw2 := contDiff_partialDeriv b hw1
  have hs1 := hasCompactSupport_partialDeriv b hws
  have hs2 := hasCompactSupport_partialDeriv b hs1
  set X : ℂ → ℝ := fun z => ⟪w z, partialDeriv b w z⟫
  have hX : ContDiff ℝ ∞ X := hw.inner ℝ hw1
  have hXs : HasCompactSupport X := by
    refine hws.mono fun z hz => ?_
    intro h0; apply hz; simp [X, h0]
  set v : ℂ := if b then Complex.I else 1
  have hder : ∀ z, fderiv ℝ X z v = ‖partialDeriv b w z‖ ^ 2 + ⟪w z, partialDeriv b (partialDeriv b w) z⟫ := by
    intro z
    rw [fderiv_inner_apply ℝ (hw.differentiable top_ne_zero_withTop z) (hw1.differentiable top_ne_zero_withTop z)]
    rw [add_comm]
    congr 1
    exact real_inner_self_eq_norm_sq _
  have hI : ∫ z, fderiv ℝ X z v = 0 := by
    have h0 : ∀ z, MonopoleEquations.PlanarFieldEquations.derivAlongReal (0 : ℂ → ℝ) z = 0 ∧ MonopoleEquations.PlanarFieldEquations.derivAlongImag (0 : ℂ → ℝ) z = 0 := fun z => by
      simp [MonopoleEquations.PlanarFieldEquations.derivAlongReal, MonopoleEquations.PlanarFieldEquations.derivAlongImag]
    cases b
    · have := hD.1 X 0 (hX.of_le one_le_top_withTop) contDiff_const hXs HasCompactSupport.zero
      simp only [h0, add_zero] at this
      exact this
    · have := hD.1 0 X contDiff_const (hX.of_le one_le_top_withTop) HasCompactSupport.zero hXs
      simp only [h0, zero_add] at this
      exact this
  simp only [hder] at hI
  have i1 : Integrable (fun z => ‖partialDeriv b w z‖ ^ 2) := integrable_norm_sq_of_hasCompactSupport hw1.continuous hs1
  have i0 : Integrable (fun z => ‖w z‖ ^ 2) := integrable_norm_sq_of_hasCompactSupport hw.continuous hws
  have i2 : Integrable (fun z => ‖partialDeriv b (partialDeriv b w) z‖ ^ 2) := integrable_norm_sq_of_hasCompactSupport hw2.continuous hs2
  have i3 : Integrable (fun z => ⟪w z, partialDeriv b (partialDeriv b w) z⟫) :=
    (hw.continuous.inner hw2.continuous).integrable_of_hasCompactSupport
      (hws.mono fun z hz h0 => hz (by simp [h0]))
  rw [integral_add i1 i3] at hI
  have e : ∫ z, ‖partialDeriv b w z‖ ^ 2 = ∫ z, -⟪w z, partialDeriv b (partialDeriv b w) z⟫ := by
    rw [integral_neg]; linarith
  rw [e, ← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) (i2.const_mul _)]
  refine integral_mono i3.neg ((i0.const_mul _).add (i2.const_mul _)) fun z => ?_
  have h1 := neg_le_abs (⟪w z, partialDeriv b (partialDeriv b w) z⟫)
  have h2 := abs_real_inner_le_norm (w z) (partialDeriv b (partialDeriv b w) z)
  have h3 := mul_le_mul_sq_add_inv_mul_sq l hl _ _ (norm_nonneg (w z)) (norm_nonneg (partialDeriv b (partialDeriv b w) z))
  linarith

def sqNormIteratedDerivSum (g : ℂ → E) (n : ℕ) : ℝ := sumBoolTuples n (fun τ => ∫ z, ‖iteratedPartialDeriv τ g z‖ ^ 2)

theorem sqNormIteratedDerivSum_succ_le (hD : DbarIntegralIdentities) (g : ℂ → E) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (k : ℕ)
    (l : ℝ) (hl : 0 < l) : sqNormIteratedDerivSum g (k + 1) ≤ 2 * l * sqNormIteratedDerivSum g k + l⁻¹ * sqNormIteratedDerivSum g (k + 2) := by
  set F : List Bool → ℝ := fun σ => ∫ z, ‖iteratedPartialDeriv σ g z‖ ^ 2
  have hF0 : ∀ σ, 0 ≤ F σ := fun σ => integral_nonneg fun _ => sq_nonneg _
  have e1 : sqNormIteratedDerivSum g (k + 1) = sumBoolTuples k (fun τ => (∫ z, ‖partialDeriv false (iteratedPartialDeriv τ g) z‖ ^ 2) +
      ∫ z, ‖partialDeriv true (iteratedPartialDeriv τ g) z‖ ^ 2) := by
    simp only [sqNormIteratedDerivSum, sumBoolTuples_succ, iteratedPartialDeriv_append]
  have e2 : sqNormIteratedDerivSum g (k + 2) = sumBoolTuples k (fun τ => (F (τ ++ [false] ++ [false]) + F (τ ++ [false] ++ [true])) +
      (F (τ ++ [true] ++ [false]) + F (τ ++ [true] ++ [true]))) := by
    simp only [sqNormIteratedDerivSum, sumBoolTuples_succ]; rfl
  have e3 : ∀ τ b, F (τ ++ [b] ++ [b]) = ∫ z, ‖partialDeriv b (partialDeriv b (iteratedPartialDeriv τ g)) z‖ ^ 2 := fun τ b => by
    simp only [F, iteratedPartialDeriv_append]
  rw [e1, e2]
  calc sumBoolTuples k (fun τ => (∫ z, ‖partialDeriv false (iteratedPartialDeriv τ g) z‖ ^ 2) + ∫ z, ‖partialDeriv true (iteratedPartialDeriv τ g) z‖ ^ 2)
      ≤ sumBoolTuples k (fun τ => (l * F τ + l⁻¹ * F (τ ++ [false] ++ [false])) +
          (l * F τ + l⁻¹ * F (τ ++ [true] ++ [true]))) := by
        refine sumBoolTuples_mono k _ _ fun τ _ => add_le_add ?_ ?_
        · rw [e3]; exact integral_norm_sq_partialDeriv_le hD _ (contDiff_iteratedPartialDeriv τ hg) (hasCompactSupport_iteratedPartialDeriv τ hgs) false l hl
        · rw [e3]; exact integral_norm_sq_partialDeriv_le hD _ (contDiff_iteratedPartialDeriv τ hg) (hasCompactSupport_iteratedPartialDeriv τ hgs) true l hl
    _ = 2 * l * sumBoolTuples k F + l⁻¹ * sumBoolTuples k (fun τ => F (τ ++ [false] ++ [false]) + F (τ ++ [true] ++ [true])) := by
        rw [← sumBoolTuples_const_mul, ← sumBoolTuples_const_mul, ← sumBoolTuples_add]
        congr 1; funext τ; ring
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sumBoolTuples_mono k _ _ fun τ _ => ?_)
          (inv_nonneg.2 hl.le))
        have := hF0 (τ ++ [false] ++ [true]); have := hF0 (τ ++ [true] ++ [false])
        linarith

end

end MonopoleEquations.PlanarIteratedPartialDerivSum
