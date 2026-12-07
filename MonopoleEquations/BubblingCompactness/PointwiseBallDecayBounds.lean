import MonopoleEquations.BubblingCompactness.AnnulusPowerWeightIntegrals
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem norm_sub_sub_le_and_le_add (x y z : RealFourSpace) : ‖x - z‖ - ‖y - x‖ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ‖x - z‖ + ‖y - x‖ := by
  constructor
  · have : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev x y] at this; linarith
  · calc ‖y - z‖ = ‖(x - z) + (y - x)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _

theorem le_div_norm_pow_four_of_ball_bound {j0 : RealFourSpace → ℝ} {z : RealFourSpace} {a b a' b' CR κ ε b₀ : ℝ} (hCR : 0 ≤ CR) (hε : 0 ≤ ε)
    (ha' : 0 < a') (h1 : a ≤ a' / 16) (h3 : 16 * b' ≤ b) (hb₀ : 2 * b' ≤ b₀) (hb₀1 : b₀ ≤ 1)
    (hpt : ∀ y ρ, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ annulus z a b → j0 y ≤ CR * (κ ^ 6 * ρ ^ 6 + ε) / ρ ^ 4) :
    ∀ y, a' / 8 ≤ ‖y - z‖ → ‖y - z‖ ≤ 8 * b' →
      j0 y ≤ 256 * CR * (κ ^ 6 * b₀ + ε) / ‖y - z‖ ^ 4 := by
  intro y hy1 hy2
  set ρ := ‖y - z‖ / 4 with hρdef
  have hr : 0 < ‖y - z‖ := by linarith
  have hρ : 0 < ρ := by positivity
  have hρb : ρ ≤ b₀ := by linarith
  have hρ1 : ρ ≤ 1 := hρb.trans hb₀1
  have hball : ball y ρ ⊆ annulus z a b := ball_subset_annulus (by linarith) (by linarith)
  have h := hpt y ρ hρ hρ1 hball
  have h6 : ρ ^ 6 ≤ b₀ := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans hρb
  have hnum : CR * (κ ^ 6 * ρ ^ 6 + ε) ≤ CR * (κ ^ 6 * b₀ + ε) := by
    have : κ ^ 6 * ρ ^ 6 ≤ κ ^ 6 * b₀ := mul_le_mul_of_nonneg_left h6 (by positivity)
    nlinarith
  calc j0 y ≤ CR * (κ ^ 6 * ρ ^ 6 + ε) / ρ ^ 4 := h
    _ ≤ CR * (κ ^ 6 * b₀ + ε) / ρ ^ 4 := by gcongr
    _ = 256 * CR * (κ ^ 6 * b₀ + ε) / ‖y - z‖ ^ 4 := by
      rw [hρdef]; field_simp; ring

theorem le_div_norm_pow_six_of_ball_estimate {j0 j1 : RealFourSpace → ℝ} {z : RealFourSpace} {a' b' M κ CH : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hCH : 0 ≤ CH)
    (ha' : 0 < a') (hb' : 4 * b' ≤ 1)
    (hj0 : ∀ y, a' / 8 ≤ ‖y - z‖ → ‖y - z‖ ≤ 8 * b' → j0 y ≤ M / ‖y - z‖ ^ 4)
    (hH : ∀ x ρ t, 0 < ρ → ρ ≤ 1 → (∀ y ∈ ball x ρ, a' / 8 ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ 8 * b') →
      κ ≤ t → (∀ y ∈ ball x ρ, j0 y ≤ t ^ 4) → j1 x ≤ CH * t ^ 4 * (t + 1 / ρ) ^ 2) :
    ∀ x, a' / 4 ≤ ‖x - z‖ → ‖x - z‖ ≤ 4 * b' →
      j1 x ≤ CH * (κ + 2 * M + 1) ^ 4 * (κ + 2 * M + 1 + 8) ^ 2 / ‖x - z‖ ^ 6 := by
  intro x hx1 hx2
  set R := ‖x - z‖ with hR
  have hr : 0 < R := by linarith
  have hr1 : R ≤ 1 := by linarith
  set T := κ + 2 * M + 1 with hT
  have hT1 : 1 ≤ T := by linarith
  have hMT : 2 * M ≤ T ^ 4 := by
    have : T ≤ T ^ 4 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    linarith
  have hin : ∀ y ∈ ball x (R / 8), 7 * R / 8 ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ 9 * R / 8 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have := norm_sub_sub_le_and_le_add x y z
    constructor <;> linarith [this.1, this.2]
  have hreg : ∀ y ∈ ball x (R / 8), a' / 8 ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ 8 * b' := by
    intro y hy; have := hin y hy; constructor <;> linarith [this.1, this.2]
  have htκ : κ ≤ T / R := by
    rw [le_div_iff₀ hr]; nlinarith
  have hj0' : ∀ y ∈ ball x (R / 8), j0 y ≤ (T / R) ^ 4 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hreg y hy
    have hy7 := (hin y hy).1
    have hpos : 0 < ‖y - z‖ := by linarith
    calc j0 y ≤ M / ‖y - z‖ ^ 4 := hj0 y h1 h2
      _ ≤ M / (7 * R / 8) ^ 4 := by gcongr
      _ ≤ 2 * M / R ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : R ^ 4 ≤ 2 * (7 * R / 8) ^ 4 := by nlinarith [pow_pos hr 4]
        nlinarith [mul_le_mul_of_nonneg_left this hM]
      _ ≤ T ^ 4 / R ^ 4 := by gcongr
      _ = (T / R) ^ 4 := by rw [div_pow]
  have h := hH x (R / 8) (T / R) (by positivity) (by linarith) hreg htκ hj0'
  calc j1 x ≤ CH * (T / R) ^ 4 * (T / R + 1 / (R / 8)) ^ 2 := h
    _ = CH * T ^ 4 * (T + 8) ^ 2 / R ^ 6 := by
      field_simp

end AnnulusIntegralEstimates
end MonopoleEquations
