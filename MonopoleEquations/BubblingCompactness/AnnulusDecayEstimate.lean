import MonopoleEquations.BubblingCompactness.ShiftedPowerBarrier
import MonopoleEquations.BubblingCompactness.AnnulusDecayBarrierComparison
import MonopoleEquations.BubblingCompactness.AnnulusDecayExponentIdentities
open scoped ContDiff RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations

open AnnulusDecayBarrier in
theorem annulusDecayEstimate [Fact AnnulusBarrierBound] [Fact AnticommutingSymbolRefinedBound] [Fact CovariantDerivCommutatorIdentities] [Fact FrameSumSecondDerivRules] :
    AnnulusDecayEstimate := by
  intro K
  obtain ⟨εA, b₀, CA, hεA, hb₀, hCA, hAB⟩ :=
    (Fact.out : AnnulusBarrierBound) K (1 / 5) (by norm_num) (by norm_num)
  have hcc : CovariantDerivCommutatorIdentities := Fact.out
  have hlb : FrameSumSecondDerivRules := Fact.out
  have hkr : AnticommutingSymbolRefinedBound := Fact.out
  have hN0 : 0 ≤ 300 / εA := by positivity
  have hN1 : (1 : ℝ) ≤ 300 / εA + 1 := by linarith
  refine ⟨min 1 (εA / 333), b₀, (3 * CA) ^ (5 / 4 : ℝ) * (300 / εA + 1),
    lt_min one_pos (by positivity), hb₀, by positivity, ?_⟩
  intro W W' _ _ _ _ γ e Γ χ z a b B δ m₁ m₂ hγ ha hab hb hB hδ hδ1 he hfr hΓ hχ hH hm₁ hm₂ y hy
  have hmem : ∀ {x : RealFourSpace} {c d : ℝ}, x ∈ annulus z c d ↔ c < ‖x - z‖ ∧ ‖x - z‖ < d := by
    intro x c d
    simp only [annulus, mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
    exact and_comm
  set U := annulus z (a / 2) (2 * b) with hU
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hUs : U ⊆ ball z (2 * b) := sdiff_subset
  have heU : e.IsSmoothOn U := ⟨hUo, he.contDiffOn.mono hUs, fun x hx => he.isInvertible x (hUs hx)⟩
  have hsub : annulus z a b ⊆ U := fun x hx => by
    rw [hU, hmem]; rw [hmem] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hyr := hmem.1 hy
  have hr : 0 < ‖y - z‖ := by linarith [hyr.1]
  have hsph : ∀ c : ℝ, 0 < c → ‖(z + c • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) - z‖ = c := by
    intro c hc
    simp [norm_smul, abs_of_pos hc]
  have hm₁0 : 0 ≤ m₁ := by
    have h := (norm_nonneg _).trans (hm₁ _ (hsph a ha))
    by_contra hc
    have : m₁ / a ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.1 hc) (by positivity)
    linarith
  have hm₂0 : 0 ≤ m₂ := by
    have h := (norm_nonneg _).trans (hm₂ _ (hsph b (ha.trans hab)))
    by_contra hc
    have : m₂ / b ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.1 hc) (by nlinarith)
    linarith
  have hσ : ∀ σ > 0, (‖χ y‖ ^ 2) ^ (2 / 5 : ℝ) ≤
      (fun σ : ℝ => CA * ((σ + (m₁ / a ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (a / ‖y - z‖) ^ (2 - 1 / 5 : ℝ) +
        (σ + (m₂ / b ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (b / ‖y - z‖) ^ (1 / 5 : ℝ) +
        ((300 / εA + 1) ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * ‖y - z‖ ^ ((2 * δ - 4) * (2 / 5)))) σ := by
    intro σ hσ
    obtain ⟨hu, hlap⟩ := frameSumSecondDeriv_shiftedPow_normSq hcc hlb hkr γ hγ e Γ χ U heU hΓ hχ σ (2 / 5) hσ
    have hb' := hAB e (fun x => shiftedPow σ (2 / 5) (‖χ x‖ ^ 2)) z a b
      (((300 / εA + 1) ^ 2 * B ^ 2) ^ (2 / 5 : ℝ)) ((2 * δ - 4) * (2 / 5))
      ((σ + (m₁ / a ^ 2) ^ 2) ^ (2 / 5 : ℝ)) ((σ + (m₂ / b ^ 2) ^ 2) ^ (2 / 5 : ℝ))
      ha hab hb (by positivity) (by positivity) (by positivity) (by linarith) (by linarith)
      he hfr hu ?_ ?_ ?_ y hy
    · have h1 : (‖χ y‖ ^ 2) ^ (2 / 5 : ℝ) ≤ (σ + ‖χ y‖ ^ 2) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      exact h1.trans hb'
    · intro x hx hbar
      have hxr := hmem.1 hx
      have hrx : 0 < ‖x - z‖ := by linarith [hxr.1]
      obtain ⟨hd, hl⟩ := hH x hx
      obtain ⟨hL, hG⟩ := hlap x (hsub hx)
      exact neg_mul_div_sq_le_of_barrier εA σ ‖χ x‖ (iteratedCovariantDerivNormSq e Γ 1 χ x) (frameGradientSq e (fun y => ‖χ y‖ ^ 2) x)
        (frameSumSecondDeriv e (fun y => shiftedPow σ (2 / 5) (‖χ y‖ ^ 2)) x) ⟪χ x, sumCovariantDerivSq e Γ χ x⟫ ‖sumCovariantDerivSq e Γ χ x‖
        ‖covariantFirstOrderOperator e Γ γ χ x‖ ‖x - z‖ B δ hεA hσ (norm_nonneg _) (by unfold iteratedCovariantDerivNormSq; positivity) hrx hB
        hL hG (norm_nonneg _) (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) hd hl hbar
    · intro x hx
      exact Real.rpow_le_rpow (by positivity)
        (by linarith [pow_le_pow_left₀ (norm_nonneg (χ x)) (hm₁ x hx) 2]) (by norm_num)
    · intro x hx
      exact Real.rpow_le_rpow (by positivity)
        (by linarith [pow_le_pow_left₀ (norm_nonneg (χ x)) (hm₂ x hx) 2]) (by norm_num)
  have hc : ∀ c : ℝ, Continuous fun σ : ℝ => (σ + c) ^ (2 / 5 : ℝ) := fun c =>
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_add_const c)
  have hlim : (‖χ y‖ ^ 2) ^ (2 / 5 : ℝ) ≤ (fun σ : ℝ => CA * ((σ + (m₁ / a ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (a / ‖y - z‖) ^ (2 - 1 / 5 : ℝ) +
        (σ + (m₂ / b ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (b / ‖y - z‖) ^ (1 / 5 : ℝ) +
        ((300 / εA + 1) ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * ‖y - z‖ ^ ((2 * δ - 4) * (2 / 5)))) 0 :=
    le_apply_zero_of_forall_pos _ (fun σ : ℝ => CA * ((σ + (m₁ / a ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (a / ‖y - z‖) ^ (2 - 1 / 5 : ℝ) +
        (σ + (m₂ / b ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (b / ‖y - z‖) ^ (1 / 5 : ℝ) +
        ((300 / εA + 1) ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * ‖y - z‖ ^ ((2 * δ - 4) * (2 / 5))))
    (continuous_const.mul ((((hc _).mul continuous_const).add ((hc _).mul continuous_const)).add
      continuous_const)) hσ
  simp only [zero_add] at hlim
  exact le_div_sq_of_rpow_le_sum ‖χ y‖ CA (300 / εA + 1) m₁ m₂ a b ‖y - z‖ B δ (norm_nonneg _) hCA hN1 hm₁0 hm₂0 ha
    (ha.trans hab) hr hB hlim

instance instFactAnnulusDecayEstimate
    [Fact AnnulusBarrierBound] [Fact AnticommutingSymbolRefinedBound] [Fact CovariantDerivCommutatorIdentities] [Fact FrameSumSecondDerivRules] : Fact AnnulusDecayEstimate :=
  ⟨annulusDecayEstimate⟩

end MonopoleEquations
