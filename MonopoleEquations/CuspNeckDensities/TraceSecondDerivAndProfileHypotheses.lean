import MonopoleEquations.NeckMetricEstimates.SincLogProfile
import MonopoleEquations.CollarDepthCharts.BubbleGluingConstructions
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses

def traceSecondDeriv (u : ℂ → ℝ) (z : ℂ) : ℝ := iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I]

def gradNormSq (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2

structure TraceSecondDerivRules : Prop where
  traceSecondDeriv_congr_of_eventuallyEq : ∀ {u v : ℂ → ℝ} {z}, u =ᶠ[𝓝 z] v → traceSecondDeriv u z = traceSecondDeriv v z ∧ gradNormSq u z = gradNormSq v z
  traceSecondDeriv_const : ∀ (c : ℝ) z, traceSecondDeriv (fun _ => c) z = 0
  traceSecondDeriv_add_sub : ∀ {u v : ℂ → ℝ} {z}, IsSmoothNear u z → IsSmoothNear v z → traceSecondDeriv (fun y => u y + v y) z = traceSecondDeriv u z + traceSecondDeriv v z ∧
    traceSecondDeriv (fun y => u y - v y) z = traceSecondDeriv u z - traceSecondDeriv v z
  traceSecondDeriv_const_mul : ∀ {u : ℂ → ℝ} {z} (c : ℝ), IsSmoothNear u z → traceSecondDeriv (fun y => c * u y) z = c * traceSecondDeriv u z
  traceSecondDeriv_sum : ∀ {ι : Type} (s : Finset ι) {u : ι → ℂ → ℝ} {z}, (∀ i ∈ s, IsSmoothNear (u i) z) →
    traceSecondDeriv (fun y => ∑ i ∈ s, u i y) z = ∑ i ∈ s, traceSecondDeriv (u i) z
  traceSecondDeriv_mul : ∀ {u v : ℂ → ℝ} {z}, IsSmoothNear u z → IsSmoothNear v z → traceSecondDeriv (fun y => u y * v y) z =
    u z * traceSecondDeriv v z + v z * traceSecondDeriv u z + 2 * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I)
  traceSecondDeriv_comp : ∀ {u : ℂ → ℝ} {F : ℝ → ℝ} {z}, IsSmoothNear u z → IsSmoothNear F (u z) →
    traceSecondDeriv (fun y => F (u y)) z = deriv F (u z) * traceSecondDeriv u z + deriv (deriv F) (u z) * gradNormSq u z ∧
    gradNormSq (fun y => F (u y)) z = deriv F (u z) ^ 2 * gradNormSq u z
  traceSecondDeriv_comp_analyticAt : ∀ {u : ℂ → ℝ} {h : ℂ → ℂ} {z}, AnalyticAt ℂ h z → IsSmoothNear u (h z) →
    traceSecondDeriv (fun y => u (h y)) z = ‖deriv h z‖ ^ 2 * traceSecondDeriv u (h z) ∧
    gradNormSq (fun y => u (h y)) z = ‖deriv h z‖ ^ 2 * gradNormSq u (h z)
  traceSecondDeriv_comp_conj : ∀ (u : ℂ → ℝ) z, traceSecondDeriv (fun y => u (conj y)) z = traceSecondDeriv u (conj z) ∧
    gradNormSq (fun y => u (conj y)) z = gradNormSq u (conj z)
  traceSecondDeriv_log_norm : ∀ {h : ℂ → ℂ} {z}, AnalyticAt ℂ h z → h z ≠ 0 → IsSmoothNear (fun y => Real.log ‖h y‖) z ∧
    traceSecondDeriv (fun y => Real.log ‖h y‖) z = 0 ∧ gradNormSq (fun y => Real.log ‖h y‖) z = ‖deriv h z / h z‖ ^ 2
  traceSecondDeriv_re : ∀ z, traceSecondDeriv (fun y => y.re) z = 0 ∧ gradNormSq (fun y => y.re) z = 1
  abs_traceSecondDeriv_le : ∀ (u : ℂ → ℝ) z, |traceSecondDeriv u z| ≤ 2 * ‖iteratedFDeriv ℝ 2 u z‖ ∧ 0 ≤ gradNormSq u z ∧
    gradNormSq u z ≤ 2 * ‖fderiv ℝ u z‖ ^ 2
  isSmoothNear_traceSecondDeriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E × ℂ → ℝ} {p : E × ℂ}, IsSmoothNear u p →
    IsSmoothNear (fun q : E × ℂ => traceSecondDeriv (fun y => u (q.1, y)) q.2) p

structure IsSmoothPositivePart (ρ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  eq_zero_of_le_neg_one : ∀ s, s ≤ -1 → ρ s = 0
  eq_self_of_one_le : ∀ s, 1 ≤ s → ρ s = s
  deriv_nonneg_and_le_one : ∀ s, 0 ≤ deriv ρ s ∧ deriv ρ s ≤ 1
  deriv_deriv_nonneg : ∀ s, 0 ≤ deriv (deriv ρ) s

def regularizedMax (ρ : ℝ → ℝ) (x y : ℝ) : ℝ := x + ρ (y - x)

def RegularizedMaxSecondDerivSumGeMin : Prop := (∃ ρ, IsSmoothPositivePart ρ) ∧ ∀ ρ, IsSmoothPositivePart ρ → ∀ {u v : ℂ → ℝ} {z}, IsSmoothNear u z → IsSmoothNear v z →
  IsSmoothNear (fun y => regularizedMax ρ (u y) (v y)) z ∧
    min (traceSecondDeriv u z) (traceSecondDeriv v z) ≤ traceSecondDeriv (fun y => regularizedMax ρ (u y) (v y)) z

structure IsSmoothConvexRamp (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  eq_zero_of_nonpos : ∀ t, t ≤ 0 → ψ t = 0
  deriv_nonneg_and_le_one : ∀ t, 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1
  deriv_deriv_nonneg_and_pos_of_pos : ∀ t, 0 ≤ deriv (deriv ψ) t ∧ (0 < t → 0 < deriv (deriv ψ) t)
  nonneg_and_le_self : ∀ t, 0 ≤ t → 0 ≤ ψ t ∧ ψ t ≤ t

def ExistsSmoothConvexRamp : Prop := ∃ ψ, IsSmoothConvexRamp ψ

def logPoleBump (ψ : ℝ → ℝ) (R : ℝ) (z : ℂ) : ℝ := ψ (Real.log R - Real.log ‖z‖)

def latticePoint (e₁ e₂ : ℂ) (m : ℤ × ℤ) : ℂ := m.1 * e₁ + m.2 * e₂

def latticeBumpSum (ψ : ℝ → ℝ) (R : ℝ) (e₁ e₂ p z : ℂ) : ℝ :=
  ∑ᶠ m : ℤ × ℤ, (logPoleBump ψ R (z - p - latticePoint e₁ e₂ m) + logPoleBump ψ R (z + p - latticePoint e₁ e₂ m))

def latticeBumpSumDomain : Set (ℂ × ℂ × ℂ × ℂ) := {q | (q.2.1 * conj q.1).im ≠ 0 ∧
  ∀ m, q.2.2.2 - q.2.2.1 ≠ latticePoint q.1 q.2.1 m ∧ q.2.2.2 + q.2.2.1 ≠ latticePoint q.1 q.2.1 m}

def LatticeBumpSumProperties : Prop := ∀ ψ R, IsSmoothConvexRamp ψ → 0 < R → IsOpen latticeBumpSumDomain ∧
  ContDiffOn ℝ ∞ (fun q : ℂ × ℂ × ℂ × ℂ => latticeBumpSum ψ R q.1 q.2.1 q.2.2.1 q.2.2.2) latticeBumpSumDomain ∧
  (∀ z, z ≠ 0 → IsSmoothNear (logPoleBump ψ R) z ∧ 0 ≤ traceSecondDeriv (logPoleBump ψ R) z ∧ (‖z‖ < R → 0 < traceSecondDeriv (logPoleBump ψ R) z) ∧
    (R ≤ ‖z‖ → logPoleBump ψ R z = 0)) ∧
  ∀ e₁ e₂ p, (e₂ * conj e₁).im ≠ 0 →
    (∀ z m, latticeBumpSum ψ R e₁ e₂ p (z + latticePoint e₁ e₂ m) = latticeBumpSum ψ R e₁ e₂ p z) ∧
    (∀ z, latticeBumpSum ψ R e₁ e₂ p (-z) = latticeBumpSum ψ R e₁ e₂ p z) ∧
    (∀ z, latticeBumpSum ψ R (conj e₁) (conj e₂) (conj p) (conj z) = latticeBumpSum ψ R e₁ e₂ p z) ∧
    (∀ e₁' e₂', range (latticePoint e₁' e₂') = range (latticePoint e₁ e₂) → (e₂' * conj e₁').im ≠ 0 →
      latticeBumpSum ψ R e₁' e₂' p = latticeBumpSum ψ R e₁ e₂ p) ∧
    (∀ z, (e₁, e₂, p, z) ∈ latticeBumpSumDomain → 0 ≤ latticeBumpSum ψ R e₁ e₂ p z ∧ 0 ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z ∧
      (∀ m, traceSecondDeriv (logPoleBump ψ R) (z - p - latticePoint e₁ e₂ m) ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z ∧
        traceSecondDeriv (logPoleBump ψ R) (z + p - latticePoint e₁ e₂ m) ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z) ∧
      ((∀ m, R ≤ ‖z - p - latticePoint e₁ e₂ m‖ ∧ R ≤ ‖z + p - latticePoint e₁ e₂ m‖) → latticeBumpSum ψ R e₁ e₂ p z = 0)) ∧
    ∀ (W : Set ℂ) (s t : Finset (ℤ × ℤ)), (∀ z ∈ W, (e₁, e₂, p, z) ∈ latticeBumpSumDomain ∧ ∀ m,
      (m ∉ s → R ≤ ‖z - p - latticePoint e₁ e₂ m‖) ∧ (m ∉ t → R ≤ ‖z + p - latticePoint e₁ e₂ m‖)) → ∀ z ∈ W,
      latticeBumpSum ψ R e₁ e₂ p z = ∑ m ∈ s, logPoleBump ψ R (z - p - latticePoint e₁ e₂ m) +
        ∑ m ∈ t, logPoleBump ψ R (z + p - latticePoint e₁ e₂ m)

def LatticeBumpSumLogGrowthBound : Prop := ∀ ψ R, IsSmoothConvexRamp ψ → 0 < R → ∀ K : Set (ℂ × ℂ × ℂ), IsCompact K →
  (∀ q ∈ K, (q.2.1 * conj q.1).im ≠ 0 ∧ ∀ m, 2 * q.2.2 ≠ latticePoint q.1 q.2.1 m) →
  ∃ C δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ K, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ δ →
    (q.1, q.2.1, q.2.2, q.2.2 + ζ) ∈ latticeBumpSumDomain ∧ latticeBumpSum ψ R q.1 q.2.1 q.2.2 (q.2.2 + ζ) ≤ C - Real.log ‖ζ‖

def twoLogCosecantProfile (τ a : ℝ) : ℝ := -2 * Real.log a - 2 * Real.log (Real.sinc (π * τ * a))

structure TwoLogCosecantProfileProperties : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => twoLogCosecantProfile q.1 q.2) {q | 0 < q.2 ∧ |q.1 * q.2| < 1}
  eq_two_mul_log : ∀ A a, 0 < a → a < A → twoLogCosecantProfile A⁻¹ a = 2 * Real.log (π / A / Real.sin (π * a / A))
  apply_sub_eq : ∀ A a, 0 < a → a < A → twoLogCosecantProfile A⁻¹ (A - a) = twoLogCosecantProfile A⁻¹ a
  deriv_nonpos_and_ge_neg_two_div : ∀ τ a, 0 ≤ τ → 0 < a → τ * a ≤ 1 / 2 → -2 / a ≤ deriv (twoLogCosecantProfile τ) a ∧ deriv (twoLogCosecantProfile τ) a ≤ 0
  deriv_deriv_eq_two_mul_exp : ∀ τ a, 0 ≤ τ → 0 < a → τ * a < 1 → deriv (deriv (twoLogCosecantProfile τ)) a = 2 * Real.exp (twoLogCosecantProfile τ a) ∧
    2 / a ^ 2 ≤ deriv (deriv (twoLogCosecantProfile τ)) a
  exp_le_nine_div_sq : ∀ τ a, 0 ≤ τ → 0 < a → τ * a ≤ 2 / 3 → Real.exp (twoLogCosecantProfile τ a) ≤ 9 / a ^ 2
  hasUniformDerivBounds : ∀ k : ℕ, HasUniformDerivBounds k (fun _ : {q : ℝ × ℝ // 0 ≤ q.1 ∧ 0 < q.2 ∧ q.1 * q.2 ≤ 1 / 2} =>
      closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1
    fun q t => twoLogCosecantProfile (q.1.1 * t.1) (q.1.2 * t.2) + 2 * Real.log q.1.2

structure IsSmoothAbs (sm : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ sm
  apply_neg : ∀ x, sm (-x) = sm x
  eq_abs_of_one_le_abs : ∀ x, 1 ≤ |x| → sm x = |x|
  abs_bounds_and_deriv_bounds : ∀ x, |x| ≤ sm x ∧ sm x ≤ |x| + 1 ∧ |deriv sm x| ≤ 1 ∧ 0 ≤ deriv (deriv sm) x
  deriv_deriv_bddAbove : ∃ C, ∀ x, deriv (deriv sm) x ≤ C

def ExistsSmoothAbs : Prop := ∃ sm, IsSmoothAbs sm

def periodicCosecantProfile (sm : ℝ → ℝ) (s P x : ℝ) : ℝ := twoLogCosecantProfile (P + 2 * s)⁻¹ (sm (x - P * round (x / P)) + s)

def PeriodicCosecantProfileProperties : Prop := ∀ sm, IsSmoothAbs sm → ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s →
  ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => periodicCosecantProfile sm s q.1 q.2) {q | 4 < q.1} ∧ ∀ P, 4 < P →
    (∀ x, periodicCosecantProfile sm s P (-x) = periodicCosecantProfile sm s P x) ∧ (∀ x (j : ℤ), periodicCosecantProfile sm s P (x + j * P) = periodicCosecantProfile sm s P x) ∧
    (∀ x, |x| < P - 1 → x ≥ 1 - P → periodicCosecantProfile sm s P x = if |x| ≤ P / 2 then twoLogCosecantProfile (P + 2 * s)⁻¹ (sm x + s)
      else twoLogCosecantProfile (P + 2 * s)⁻¹ (|x| + s)) ∧
    (∀ x, 1 ≤ x → x ≤ P - 1 → periodicCosecantProfile sm s P x = twoLogCosecantProfile (P + 2 * s)⁻¹ (x + s)) ∧
    (∀ x, -(C / s) ≤ deriv (deriv (periodicCosecantProfile sm s P)) x) ∧
    ∀ x, 1 < x → x < P - 1 → 0 < deriv (deriv (periodicCosecantProfile sm s P)) x

end MonopoleEquations.SurfaceDegenerationHypotheses
