import MonopoleEquations.WeightedAnalysis.PuncturedPlaneWeights
open scoped Topology ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
namespace PuncturedPlaneJetWeights

theorem isWeight_inv_doubledLengthScale_rpow [Fact WeightClassProperties] [Fact WeightProperties] (a : ℝ) : IsWeight (fun x => (doubledLengthScale x ^ a)⁻¹) :=
  (Fact.out : WeightClassProperties).2.2.2.1 _ ((Fact.out : WeightClassProperties).2.2.1 doubledLengthScale a (Fact.out : WeightProperties).1)

theorem isWeight_sqrt_coshWeight [Fact WeightClassProperties] [Fact WeightProperties] : IsWeight (fun x => √(coshWeight x)) := by
  have := (Fact.out : WeightClassProperties).2.2.1 coshWeight (1 / 2) (Fact.out : WeightProperties).2.1
  convert this using 1; funext x; exact Real.sqrt_eq_rpow _

theorem isWeight_inv_sqrt_coshWeight [Fact WeightClassProperties] [Fact WeightProperties] : IsWeight (fun x => (√(coshWeight x))⁻¹) :=
  (Fact.out : WeightClassProperties).2.2.2.1 _ isWeight_sqrt_coshWeight

theorem doubledLengthScale_pos [Fact WeightProperties] (z : ℂ) : 0 < doubledLengthScale z := ((Fact.out : WeightProperties).2.2.2.2.2.1 z).2.2.2.1

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq; positivity

theorem sq_lengthScale_pow_mul_le_scaledJetNormSq (f : ℂ → A) (z : ℂ) {j k : ℕ} (hj : j ≤ k) :
    (lengthScale z ^ j * iteratedFDerivNorm j f z) ^ 2 ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq
  exact Finset.single_le_sum (f := fun j => (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))

theorem scaledJetNormSq_le_sum_sq_iteratedFDerivNorm [Fact ScaleFunctionsProperties] (k : ℕ) (f : ℂ → A) (z : ℂ) :
    scaledJetNormSq k f z ≤ ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j f z ^ 2 := by
  unfold scaledJetNormSq; refine Finset.sum_le_sum fun j _ => ?_
  have h0 := (lengthScale_pos z).le
  have hp : lengthScale z ^ j ≤ 1 := pow_le_one₀ h0 (lengthScale_le_one z)
  have hp0 : 0 ≤ lengthScale z ^ j := pow_nonneg h0 j
  have hn := norm_nonneg (iteratedFDeriv ℝ j f z)
  have : lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ ‖iteratedFDeriv ℝ j f z‖ :=
    mul_le_of_le_one_left hn hp
  exact pow_le_pow_left₀ (mul_nonneg hp0 hn) this 2
end

theorem exists_scaledJetNormSq_rpow_weight_bounds_near_origin [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact WeightProperties] (W : Type) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (k : ℕ) (a : ℝ) :
    ∃ C, ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement, ‖z‖ ≤ 1 →
    (∀ j ≤ k, (‖z‖ ^ j * iteratedFDerivNorm j f z) ^ 2 ≤ C * (‖z‖ ^ a) ^ 2 * scaledJetNormSq k (fun x => (doubledLengthScale x ^ a)⁻¹ • f x) z) ∧
    ∀ B : ℕ → ℝ, (∀ j ≤ k, ScaledDerivBoundNearOrigin a j (B j) f) →
      scaledJetNormSq k (fun x => (doubledLengthScale x ^ a)⁻¹ • f x) z ≤ C * ∑ j ∈ Finset.range (k + 1), B j ^ 2 := by
  obtain ⟨C1, hC1⟩ := ((Fact.out : ScaledJetCalculus) W W W k).2.2.2.2.2.2 _ (isWeight_inv_doubledLengthScale_rpow a)
  set M := max C1 0 with hMdef
  set K : ℝ := (4 : ℝ) ^ |a| with hKdef
  have hM : 0 ≤ M := le_max_right _ _
  have hK : 0 ≤ K := by positivity
  refine ⟨M * K ^ 2 * 4 ^ k, fun f hf z hz hz1 => ?_⟩
  obtain ⟨h1, h2⟩ := hC1 f hf z hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨hl1, hl2⟩ := doubledLengthScale_bounds_of_norm_le_one z hz hz1
  have hlpos := doubledLengthScale_pos z
  set L := doubledLengthScale z ^ a with hLdef
  set Z := ‖z‖ ^ a with hZdef
  have hL : 0 < L := Real.rpow_pos_of_pos hlpos a
  have hZ : 0 < Z := Real.rpow_pos_of_pos hzpos a
  have hLZ : L ≤ K * Z := rpow_le_four_pow_abs_mul_rpow (doubledLengthScale z) ‖z‖ a hlpos hzpos hl2 (by linarith)
  have hZL : Z ≤ K * L := rpow_le_four_pow_abs_mul_rpow ‖z‖ (doubledLengthScale z) a hzpos hlpos (by linarith) hl2
  set jg := scaledJetNormSq k (fun x => (doubledLengthScale x ^ a)⁻¹ • f x) z
  set jf := scaledJetNormSq k f z
  have hjg : 0 ≤ jg := scaledJetNormSq_nonneg _ _ _
  have hjf : 0 ≤ jf := scaledJetNormSq_nonneg _ _ _
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  constructor
  · intro j hj
    have e1 : (‖z‖ ^ j * iteratedFDerivNorm j f z) ^ 2 ≤ (lengthScale z ^ j * iteratedFDerivNorm j f z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_lengthScale_of_norm_le_one z hz hz1) j) (norm_nonneg _)) 2
    have e2 := sq_lengthScale_pow_mul_le_scaledJetNormSq f z hj
    have e3 : jf ≤ L ^ 2 * (M * jg) := by
      have e : jf = L ^ 2 * ((L⁻¹) ^ 2 * jf) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hjg))
        (sq_nonneg _)
    have e4 : L ^ 2 ≤ K ^ 2 * Z ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hL.le hLZ 2
    have e5 : L ^ 2 * (M * jg) ≤ K ^ 2 * Z ^ 2 * (M * jg) :=
      mul_le_mul_of_nonneg_right e4 (mul_nonneg hM hjg)
    have e6 : K ^ 2 * Z ^ 2 * (M * jg) ≤ M * K ^ 2 * 4 ^ k * Z ^ 2 * jg := by
      have : 0 ≤ M * K ^ 2 * Z ^ 2 * jg := by positivity
      nlinarith
    linarith
  · intro B hB
    have hsum : jf ≤ 4 ^ k * Z ^ 2 * ∑ j ∈ Finset.range (k + 1), B j ^ 2 := by
      unfold jf scaledJetNormSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hT := hB j hjk z hz hz1
      have hD := norm_nonneg (iteratedFDeriv ℝ j f z)
      have hT' : ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ B j * Z := hT
      have hell : lengthScale z ^ j ≤ 2 ^ j * ‖z‖ ^ j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (lengthScale_pos z).le (lengthScale_le_two_mul_norm_of_mem_puncturedPlane z hz) j
      have a1 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ 2 ^ j * (B j * Z) := by
        calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ 2 ^ j * ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ :=
              mul_le_mul_of_nonneg_right hell hD
          _ = 2 ^ j * (‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖) := by ring
          _ ≤ 2 ^ j * (B j * Z) := mul_le_mul_of_nonneg_left hT' (by positivity)
      have a0 : 0 ≤ lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ :=
        mul_nonneg (pow_nonneg (lengthScale_pos z).le j) hD
      have a2 : (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ (2 ^ j * (B j * Z)) ^ 2 :=
        pow_le_pow_left₀ a0 a1 2
      have a3 : ((2 : ℝ) ^ j) ^ 2 ≤ 4 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact pow_le_pow_right₀ (by norm_num) hjk
      calc (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ (2 ^ j * (B j * Z)) ^ 2 := a2
        _ = ((2 : ℝ) ^ j) ^ 2 * (Z ^ 2 * B j ^ 2) := by ring
        _ ≤ 4 ^ k * (Z ^ 2 * B j ^ 2) := mul_le_mul_of_nonneg_right a3 (by positivity)
        _ = 4 ^ k * Z ^ 2 * B j ^ 2 := by ring
    have hS : 0 ≤ ∑ j ∈ Finset.range (k + 1), B j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr : (L⁻¹) ^ 2 * Z ^ 2 ≤ K ^ 2 := by
      rw [← mul_pow]
      have : L⁻¹ * Z ≤ K := by rw [inv_mul_le_iff₀ hL]; linarith
      exact pow_le_pow_left₀ (by positivity) this 2
    have b1 : jg ≤ M * (L⁻¹) ^ 2 * jf :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hjf)
    have b2 : M * (L⁻¹) ^ 2 * jf ≤
        M * (L⁻¹) ^ 2 * (4 ^ k * Z ^ 2 * ∑ j ∈ Finset.range (k + 1), B j ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have b3 : M * (L⁻¹) ^ 2 * (4 ^ k * Z ^ 2 * ∑ j ∈ Finset.range (k + 1), B j ^ 2) =
        M * 4 ^ k * (∑ j ∈ Finset.range (k + 1), B j ^ 2) * ((L⁻¹) ^ 2 * Z ^ 2) := by ring
    have b4 : M * 4 ^ k * (∑ j ∈ Finset.range (k + 1), B j ^ 2) * ((L⁻¹) ^ 2 * Z ^ 2) ≤
        M * 4 ^ k * (∑ j ∈ Finset.range (k + 1), B j ^ 2) * K ^ 2 :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    have b5 : M * 4 ^ k * (∑ j ∈ Finset.range (k + 1), B j ^ 2) * K ^ 2 =
        M * K ^ 2 * 4 ^ k * ∑ j ∈ Finset.range (k + 1), B j ^ 2 := by ring
    linarith

end PuncturedPlaneJetWeights
end MonopoleEquations
