import MonopoleEquations.NeckSplicingLimits.InvertibleDerivativeNormBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionShellBounds
variable {r s : ℕ}

theorem mem_annulus {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < ‖x - p‖ ∧ ‖x - p‖ < b := by
  simp only [annulus, mem_diff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
  exact and_comm

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) := isOpen_ball.sdiff isClosed_closedBall

theorem isCompact_setOf_norm_sub_mem_Icc (p : RealFourSpace) (a b : ℝ) : IsCompact {y : RealFourSpace | a ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ b} := by
  refine (isCompact_closedBall p b).of_isClosed_subset ?_ fun y hy => ?_
  · exact (isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right p))).inter
      (isClosed_le (continuous_norm.comp (continuous_sub_right p)) continuous_const)
  · rw [mem_closedBall, dist_eq_norm]; exact hy.2

theorem neckWeight_le_neckWeight {θ a b t a' b' t' : ℝ} (hθ : 0 ≤ θ) (h1 : 0 ≤ a / t) (h2 : a / t ≤ a' / t')
    (h3 : 0 ≤ t / b) (h4 : t / b ≤ t' / b') : neckWeight θ a b t ≤ neckWeight θ a' b' t' := by
  unfold neckWeight
  exact add_le_add (Real.rpow_le_rpow h1 h2 hθ) (Real.rpow_le_rpow h3 h4 hθ)

theorem neckWeight_nonneg {θ a b t : ℝ} (h1 : 0 ≤ a / t) (h3 : 0 ≤ t / b) : 0 ≤ neckWeight θ a b t := by
  unfold neckWeight; exact add_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h3 _)

theorem le_neckWeight_div_of_rescale {θ η η' c C R δ lam ρ N D Bv dv out : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hcC : c ≤ C)
    (hR : 0 < R) (hδ : 0 < δ) (hlam : 0 < lam) (hρ : 0 < ρ) (hD : 0 < D) (hN1 : c * D ≤ N)
    (hN2 : N ≤ C * D) (hη'0 : 0 ≤ η') (hη' : 2 * C * η' ≤ η * c) (hdv0 : 0 ≤ dv) (hdv : dv ≤ C)
    (hBv0 : 0 ≤ Bv) (hB : Bv ≤ η' * neckWeight θ (R * lam) (δ * ρ) N / N) (hout : out ≤ 2 * (dv * Bv)) :
    out ≤ η * neckWeight θ (R / c * lam) (δ / C * ρ) D / D := by
  have hC : 0 < C := hc.trans_le hcC
  have hN : 0 < N := by nlinarith
  set P := neckWeight θ (R / c * lam) (δ / C * ρ) D
  have hP0 : 0 ≤ P := neckWeight_nonneg (by positivity) (by positivity)
  have hom : neckWeight θ (R * lam) (δ * ρ) N ≤ P := by
    refine neckWeight_le_neckWeight hθ.le (by positivity) ?_ (by positivity) ?_
    · calc R * lam / N ≤ R * lam / (c * D) := div_le_div_of_nonneg_left (by positivity) (by positivity) hN1
        _ = R / c * lam / D := by field_simp
    · calc N / (δ * ρ) ≤ C * D / (δ * ρ) := by gcongr
        _ = D / (δ / C * ρ) := by field_simp
  have hB' : Bv ≤ η' * P / (c * D) := by
    refine hB.trans ?_
    calc η' * neckWeight θ (R * lam) (δ * ρ) N / N ≤ η' * P / N := by gcongr
      _ ≤ η' * P / (c * D) := div_le_div_of_nonneg_left (by positivity) (by positivity) hN1
  calc out ≤ 2 * (dv * Bv) := hout
    _ ≤ 2 * (C * (η' * P / (c * D))) := by gcongr
    _ = (2 * C * η') * P / (c * D) := by ring
    _ ≤ (η * c) * P / (c * D) := by gcongr
    _ = η * P / D := by field_simp

theorem mul_star_mul_star_cancel_of_mem_unitary {a u σ' : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) :
    (a * star u) * star (σ' * star u) = a * star σ' := by
  rw [star_mul, star_star, ← mul_assoc, mul_assoc a, (Unitary.mem_iff.1 hu).1, mul_one]

theorem mul_star_mul_star_eq_of_mem_unitary {σ' u g' g₂ : GaugeAmbientAlgebra r s} (hg : g' ∈ unitary (GaugeAmbientAlgebra r s)) :
    σ' * star u * star g₂ = (σ' * star g') * (g' * star u * star g₂) := by
  simp only [mul_assoc]
  rw [← mul_assoc (star g') g', (Unitary.mem_iff.1 hg).1, one_mul]

theorem norm_mul_sub_star_le_of_mem_unitary {a b i t₀ : GaugeAmbientAlgebra r s} (hb : b ∈ unitary (GaugeAmbientAlgebra r s)) (hi : i ∈ unitary (GaugeAmbientAlgebra r s)) :
    ‖a * b - star (star t₀ * i)‖ ≤ ‖a - star i‖ + ‖b - t₀‖ := by
  have e : a * b - star (star t₀ * i) = (a - star i) * b + star i * (b - t₀) := by
    rw [star_mul, star_star]; simp only [mul_sub, sub_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  have h1 : ‖(a - star i) * b‖ = ‖a - star i‖ := CStarRing.norm_mul_coe_unitary _ ⟨b, hb⟩
  have h2 : ‖star i * (b - t₀)‖ = ‖b - t₀‖ :=
    CStarRing.norm_coe_unitary_mul ⟨star i, Unitary.star_mem hi⟩ _
  rw [h1, h2]

theorem lt_of_mul_lt_mul_comm {lam R₂ u : ℝ} (hlam : 0 < lam) (h : R₂ * lam < lam * u) : R₂ < u := by nlinarith

theorem lt_mul_of_mul_lt_mul_mul {lam R₂ Λ u : ℝ} (hlam : 0 < lam) (h : lam * u < Λ * R₂ * lam) : u < Λ * R₂ := by
  nlinarith

theorem innerShell_bounds_of_comparable {R₂ Λ a₁ b₁ u v : ℝ} (hR₂ : 0 < R₂) (ha₁ : 0 < a₁) (hb₁ : 1 ≤ b₁)
    (hl1 : a₁ * v ≤ u) (hl2 : u ≤ b₁ * v) (h1 : R₂ < u) (h2 : u < Λ * R₂) (hv : 0 ≤ v) :
    R₂ / (2 * b₁) ≤ v ∧ v ≤ 2 * Λ * R₂ / a₁ := by
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ ha₁]; nlinarith

theorem lt_of_div_lt_of_le_one {lam ρ K : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h : lam / ρ < K) :
    lam < K := by
  have e : lam / ρ * ρ = lam := div_mul_cancel₀ _ hρ.ne'
  have hp := div_pos hlam hρ
  nlinarith

theorem innerShell_bounds_of_near {R₂ Λ a₁ b₁ v v' d : ℝ} (hR₂ : 0 < R₂) (ha₁ : 0 < a₁) (ha₁1 : a₁ ≤ 1)
    (hb₁ : 1 ≤ b₁) (hΛ : 1 ≤ Λ) (hv : R₂ / (2 * b₁) ≤ v ∧ v ≤ 2 * Λ * R₂ / a₁)
    (hd : d ≤ R₂ / (4 * b₁)) (n1 : v' - v ≤ d) (n2 : v - v' ≤ d) :
    (R₂ / (4 * b₁) ≤ v' ∧ v' ≤ 4 * Λ * R₂ / a₁) ∧ (R₂ / (4 * b₁) ≤ v ∧ v ≤ 4 * Λ * R₂ / a₁) := by
  have k1 : R₂ / (4 * b₁) = R₂ / (2 * b₁) / 2 := by field_simp; ring
  have k2 : R₂ / (4 * b₁) ≤ 2 * Λ * R₂ / a₁ := by
    calc R₂ / (4 * b₁) ≤ R₂ := div_le_self hR₂.le (by linarith)
      _ ≤ 2 * Λ * R₂ := by nlinarith
      _ ≤ 2 * Λ * R₂ / a₁ := le_div_self (by positivity) ha₁ ha₁1
  have k3 : 4 * Λ * R₂ / a₁ = 2 * (2 * Λ * R₂ / a₁) := by ring
  have k4 : 0 ≤ R₂ / (2 * b₁) := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hv.1, hv.2]

theorem outerShell_bounds {δ₂ Λ a₂ b₂ u w k : ℝ} (hδ₂ : 0 < δ₂) (ha₂ : 0 < a₂) (ha₂1 : a₂ ≤ 1) (hb₂ : 1 ≤ b₂)
    (hΛ : 1 ≤ Λ) (L : ℝ) (hl1 : a₂ * u ≤ L) (hl2 : L ≤ b₂ * u) (h1 : δ₂ / Λ < L) (h2 : L < δ₂)
    (hk : k = δ₂ / (2 * Λ * b₂)) (hw1 : u - k < w) (hw2 : w ≤ u + k) :
    δ₂ / (2 * Λ * b₂) ≤ w ∧ w ≤ 2 * δ₂ / a₂ := by
  have hb₂0 : 0 < b₂ := by linarith
  have e : δ₂ / Λ = b₂ * (2 * k) := by rw [hk]; field_simp
  have hu1 : 2 * k < u := by
    rw [e] at h1
    by_contra hc; push_neg at hc; nlinarith
  have hu2 : u < δ₂ / a₂ := by rw [lt_div_iff₀ ha₂]; linarith
  have hk2 : k ≤ δ₂ / a₂ := by
    rw [hk]
    calc δ₂ / (2 * Λ * b₂) ≤ δ₂ := div_le_self hδ₂.le (by nlinarith)
      _ ≤ δ₂ / a₂ := le_div_self hδ₂.le ha₂ ha₂1
  have k3 : 2 * δ₂ / a₂ = δ₂ / a₂ + δ₂ / a₂ := by ring
  rw [← hk]
  constructor <;> linarith

end NeckTransitionShellBounds
end MonopoleEquations
