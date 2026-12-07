import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeApply
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace LFourCovariantDerivBound
section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_cotangentTensor_apply_le (w : CotangentTensor W) (i : Fin 4) : ‖w i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i

theorem sum_fin_four_le_four_mul {f : Fin 4 → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : ∑ i, f i ≤ 4 * c := by
  rw [Fin.sum_univ_four]; linarith [h 0, h 1, h 2, h 3]

theorem norm_sum_smul_le_four_mul (d : CotangentTensor ℝ) (w : CotangentTensor W) : ‖∑ i, d i • w i‖ ≤ 4 * (‖d‖ * ‖w‖) :=
  (norm_sum_le _ _).trans (sum_fin_four_le_four_mul fun i => by
    rw [norm_smul]; exact mul_le_mul (norm_cotangentTensor_apply_le d i) (norm_cotangentTensor_apply_le w i) (norm_nonneg _) (norm_nonneg _))

theorem neg_inner_sum_smul_add_le {u L : W} {d : CotangentTensor ℝ} {w : CotangentTensor W} {K h : ℝ} (hu : ‖u‖ ≤ K) (hh : 0 ≤ h)
    (hd : ‖d‖ ≤ 2 * ‖w‖ * h) : -⟪u, ∑ i, d i • w i + ‖w‖ ^ 2 • L⟫ ≤
      1 / 2 * ‖w‖ ^ 4 + (64 * K ^ 2 * h ^ 2 + K ^ 2 * ‖L‖ ^ 2) := by
  have h1 : ‖∑ i, d i • w i + ‖w‖ ^ 2 • L‖ ≤ ‖w‖ ^ 2 * (8 * h + ‖L‖) := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sum_smul_le_four_mul d w
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg w)]
  have h2 := (neg_le_abs _).trans (abs_real_inner_le_norm u (∑ i, d i • w i + ‖w‖ ^ 2 • L))
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  have h3 := mul_le_mul hu h1 (norm_nonneg _) hK
  nlinarith [sq_nonneg (‖w‖ ^ 2 - K * (8 * h + ‖L‖)), sq_nonneg (K * (8 * h - ‖L‖))]

theorem norm_toLp_apply_sq_le_sixteen_mul {R : Fin 4 → Fin 4 → W →L[ℝ] W} {ρ K : ℝ} (hR : ∀ i j, ‖R i j‖ ≤ ρ) {u : W}
    (hu : ‖u‖ ≤ K) :
    ‖(WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => R i j u : CotangentTensor (CotangentTensor W))‖ ^ 2 ≤
      16 * K ^ 2 * ρ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_fin_four_le_four_mul (c := 4 * (ρ * K) ^ 2) fun i => ?_).trans (le_of_eq (by ring))
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_fin_four_le_four_mul fun j => ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((R i j).le_opNorm u).trans
    (mul_le_mul (hR i j) hu (norm_nonneg _) ((norm_nonneg _).trans (hR i j)))

theorem neg_inner_sub_sub_le_of_eq_add_sum {R : Fin 4 → Fin 4 → W →L[ℝ] W} {c : Fin 4 → Fin 4 → ℝ} {ρ : ℝ}
    (hR : ∀ i j, ‖R i j‖ ≤ ρ ∧ |c i j| ≤ ρ) {w l g D : CotangentTensor W}
    (h : ∀ k, l k = g k + ∑ m, c k m • w m + ∑ i, R i k (w i) + D k) :
    -(⟪l, w⟫ - ⟪g, w⟫ - ⟪D, w⟫) ≤ 32 * ρ * ‖w‖ ^ 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hR 0 0).1
  rw [← inner_sub_left, ← inner_sub_left, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine (sum_fin_four_le_four_mul (c := 8 * ρ * ‖w‖ ^ 2) fun k => ?_).trans (le_of_eq (by ring))
  refine ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans ?_
  have e : (l - g - D) k = ∑ m, c k m • w m + ∑ i, R i k (w i) := by
    simp only [PiLp.sub_apply, h k]; abel
  have h1 : ‖∑ m, c k m • w m‖ ≤ 4 * (ρ * ‖w‖) := (norm_sum_le _ _).trans (sum_fin_four_le_four_mul fun m => by
    rw [norm_smul]; exact mul_le_mul (hR k m).2 (norm_cotangentTensor_apply_le w m) (norm_nonneg _) hρ)
  have h2 : ‖∑ i, R i k (w i)‖ ≤ 4 * (ρ * ‖w‖) := (norm_sum_le _ _).trans (sum_fin_four_le_four_mul fun m =>
    ((R m k).le_opNorm _).trans (mul_le_mul (hR m k).1 (norm_cotangentTensor_apply_le w m) (norm_nonneg _) hρ))
  have h3 : ‖(l - g - D) k‖ ≤ 8 * (ρ * ‖w‖) := by
    rw [e]; linarith [norm_add_le (∑ m, c k m • w m) (∑ i, R i k (w i))]
  refine (mul_le_mul h3 (norm_cotangentTensor_apply_le w k) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem thirtyTwo_mul_le_inv_mul_sq_add {N : ℝ} (hN : 0 < N) (ρ t : ℝ) : 32 * ρ * t ≤ N⁻¹ * t ^ 2 + 256 * N * ρ ^ 2 := by
  have : N⁻¹ * t ^ 2 + 256 * N * ρ ^ 2 - 32 * ρ * t = N⁻¹ * (t - 16 * N * ρ) ^ 2 := by
    field_simp; ring
  have h2 : 0 ≤ N⁻¹ * (t - 16 * N * ρ) ^ 2 := by positivity
  linarith

theorem inner_le_quarter_norm_sq_add_norm_sq (h R : W) : ⟪h, R⟫ ≤ 1 / 4 * ‖h‖ ^ 2 + ‖R‖ ^ 2 := by
  nlinarith [real_inner_le_norm h R, sq_nonneg (‖h‖ - 2 * ‖R‖)]

theorem le_of_le_mul_add_of_le_inv_mul_add {K N X Y c : ℝ} (hN : N = 512 * (K ^ 2 + 1)) (hX : 0 ≤ X)
    (h1 : Y ≤ 128 * K ^ 2 * X + 2 * K ^ 3) (h2 : 3 / 4 * X ≤ N⁻¹ * Y + c) :
    Y ≤ N * c / 2 + 3 * K ^ 3 := by
  have hp : 0 < N := by rw [hN]; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  rw [mul_add, ← mul_assoc N N⁻¹, mul_inv_cancel₀ hp.ne', one_mul] at h3
  have h4 : 128 * K ^ 2 * X ≤ N / 4 * X := mul_le_mul_of_nonneg_right (by rw [hN]; linarith) hX
  linarith
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {f g : 𝒜.LocalFamily ℝ}
theorem isContinuous_add (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
theorem isContinuous_sub (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x - g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).sub (hg.2 a)⟩
theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous fun _ _ => c := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩
theorem isContinuous_const_mul (c : ℝ) (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩
theorem isContinuous_pow (n : ℕ) (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => f a x ^ n :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => (hf.2 a).pow n⟩
end
end LFourCovariantDerivBound
end MonopoleEquations
