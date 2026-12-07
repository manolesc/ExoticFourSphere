import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.PlaneCutoffDerivBounds
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology
noncomputable section
namespace MonopoleEquations
namespace ScaledJetNormBounds
open WeightedPuncturedPlane

theorem scaledJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : ℂ → A) (z : ℂ) :
    0 ≤ scaledJetNormSq k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pow_mul_sq_div_sq_le_of_comparable {ℓ e D x : ℝ} (hℓ : 0 < ℓ) (he : 0 < e) (hD : 1 ≤ D) (h1 : ℓ ≤ D * e)
    (h2 : e ≤ D * ℓ) {i N : ℕ} (hi : i + 1 ≤ N) :
    (ℓ ^ i * x) ^ 2 / ℓ ^ 2 ≤ D ^ (2 * N) * ((e ^ i * x) ^ 2 / e ^ 2) := by
  have a1 : ℓ ^ i ≤ D ^ i * e ^ i := by rw [← mul_pow]; exact pow_le_pow_left₀ hℓ.le h1 i
  have a1' := pow_le_pow_left₀ (by positivity) a1 2
  have a2 : (ℓ ^ i * x) ^ 2 ≤ (D ^ i) ^ 2 * (e ^ i * x) ^ 2 := by
    calc (ℓ ^ i * x) ^ 2 = (ℓ ^ i) ^ 2 * x ^ 2 := mul_pow _ _ _
      _ ≤ (D ^ i * e ^ i) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right a1' (sq_nonneg x)
      _ = _ := by ring
  have a3 : 1 / ℓ ^ 2 ≤ D ^ 2 / e ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ he.le h2 2
    rw [mul_pow] at this
    linarith
  have a4 : D ^ (2 * i + 2) ≤ D ^ (2 * N) := pow_le_pow_right₀ hD (by omega)
  calc (ℓ ^ i * x) ^ 2 / ℓ ^ 2 = (ℓ ^ i * x) ^ 2 * (1 / ℓ ^ 2) := by ring
    _ ≤ ((D ^ i) ^ 2 * (e ^ i * x) ^ 2) * (D ^ 2 / e ^ 2) :=
        mul_le_mul a2 a3 (by positivity) (by positivity)
    _ = D ^ (2 * i + 2) * ((e ^ i * x) ^ 2 / e ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a4 (by positivity)

theorem rpow_le_pow_abs_mul_rpow_of_comparable {a b D : ℝ} (q : ℝ) (ha : 0 < a) (hb : 0 < b) (hD : 1 ≤ D) (hab : a ≤ D * b)
    (hba : b ≤ D * a) : a ^ q ≤ D ^ |q| * b ^ q := by
  have hD0 : 0 < D := by linarith
  rcases le_or_gt 0 q with hq | hq
  · calc a ^ q ≤ (D * b) ^ q := Real.rpow_le_rpow ha.le hab hq
      _ = D ^ q * b ^ q := Real.mul_rpow hD0.le hb.le
      _ = D ^ |q| * b ^ q := by rw [abs_of_nonneg hq]
  · have h1 : b / D ≤ a := by rw [div_le_iff₀ hD0]; linarith
    calc a ^ q ≤ (b / D) ^ q := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hq.le
      _ = D ^ |q| * b ^ q := by
          rw [Real.div_rpow hb.le hD0.le, abs_of_neg hq, Real.rpow_neg hD0.le]
          field_simp

variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]

theorem scaledJetNormSq_le_integral_ball (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k f z ≤ C * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2 := by
  have hW := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨Cg, hCg⟩ := hW.2.2.2.2.1
  set D := max Cg 1 with hDdef
  have hD : 1 ≤ D := le_max_right _ _
  choose Cf hCf0 hCf using fun j => PlaneCutoffDerivBounds.exists_sq_scaled_norm_iteratedFDeriv_le_integral_ball (W := W) j
  refine ⟨(∑ j ∈ Finset.range (k + 1), Cf j) * D ^ (2 * (k + 5)),
    mul_nonneg (Finset.sum_nonneg fun j _ => hCf0 j) (by positivity), fun f hf z hz => ?_⟩
  have hℓ : 0 < lengthScale z := (hW.2.2.1 z).1
  have hnear : ∀ w, ‖w - z‖ ≤ lengthScale z / 4 → w ∈ originComplement ∧ lengthScale w ≤ D * lengthScale z ∧ lengthScale z ≤ D * lengthScale w :=
    fun w hw => by
      obtain ⟨h1, h2, h3, -, -⟩ := hCg z hz w hw
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ.le),
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW.2.2.1 w).1.le)⟩
  have hball : ball z (lengthScale z / 4) ⊆ originComplement := fun w hw =>
    (hnear w (by rw [mem_ball, dist_eq_norm] at hw; exact hw.le)).1
  have hcb : closedBall z (lengthScale z / 8) ⊆ originComplement := fun w hw =>
    (hnear w (by rw [mem_closedBall, dist_eq_norm] at hw; linarith)).1
  have hJc : ContinuousOn (fun w => scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) originComplement :=
    (((Fact.out : ScaledJetCalculus) W W W (k + 4)).1 f hf).1.div (hW.2.2.2.2.2.1.contDiffOn.continuousOn.pow 2)
      (fun w _ => by have := (hW.2.2.1 w).1; positivity)
  have hJi : IntegrableOn (fun w => scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) (ball z (lengthScale z / 8)) :=
    ((hJc.mono hcb).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hterm : ∀ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤
      Cf j * (D ^ (2 * (k + 5)) * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (hCf j z (lengthScale z) hℓ f (hf.mono hball)).trans (mul_le_mul_of_nonneg_left ?_ (hCf0 j))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => by positivity) (hJi.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw => ?_)
    have hw' : ‖w - z‖ ≤ lengthScale z / 4 := by rw [mem_ball, dist_eq_norm] at hw; linarith
    obtain ⟨-, h1, h2⟩ := hnear w hw'
    have he : 0 < lengthScale w := (hW.2.2.1 w).1
    simp only [scaledJetNormSq]
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    calc ∑ i ∈ Finset.range (j + 3), (lengthScale z ^ i * ‖iteratedFDeriv ℝ i f w‖) ^ 2 / lengthScale z ^ 2
        ≤ ∑ i ∈ Finset.range (k + 4 + 1), (lengthScale z ^ i * ‖iteratedFDeriv ℝ i f w‖) ^ 2 / lengthScale z ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            (fun _ _ _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
          pow_mul_sq_div_sq_le_of_comparable hℓ he hD h2 h1 (by have := Finset.mem_range.1 hi; omega)
  calc scaledJetNormSq k f z = ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 := rfl
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          Cf j * (D ^ (2 * (k + 5)) * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem slowWeight_pow_mul_scaledJetNormSq_le_weightedNormSq (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (k : ℕ) (p : ℝ) : ∃ C, ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → Integrable (weightedNormIntegrand p (k + 4) f) →
      ∀ z ∈ originComplement, slowWeight z ^ (2 * p) * scaledJetNormSq k f z ≤ C * weightedNormSq p (k + 4) f := by
  have hW := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨Cg, hCg⟩ := hW.2.2.2.2.1
  set D := max Cg 1 with hDdef
  have hD : 1 ≤ D := le_max_right _ _
  obtain ⟨Ca, hCa0, hCa⟩ := scaledJetNormSq_le_integral_ball W k
  set E := D ^ |2 * p| with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by linarith) _
  refine ⟨Ca * E, fun f hf hint z hz => ?_⟩
  have hrho : ∀ w, 0 < slowWeight w := fun w => lt_of_lt_of_le one_pos (hW.2.2.1 w).2.2.1
  have hwd0 : ∀ w, 0 ≤ weightedNormIntegrand p (k + 4) f w := fun w => by
    unfold weightedNormIntegrand
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hrho w).le _) (scaledJetNormSq_nonneg _ _ _)) (sq_nonneg _)
  have hA := hCa f hf z hz
  have hJ : slowWeight z ^ (2 * p) * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2 ≤
      E * ∫ w in ball z (lengthScale z / 8), weightedNormIntegrand p (k + 4) f w := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun w =>
      mul_nonneg (Real.rpow_nonneg (hrho z).le _) (div_nonneg (scaledJetNormSq_nonneg _ _ _) (sq_nonneg _)))
      (hint.integrableOn.const_mul E) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw => ?_)
    have hw' : ‖w - z‖ ≤ lengthScale z / 4 := by
      rw [mem_ball, dist_eq_norm] at hw; linarith [(hW.2.2.1 z).1]
    obtain ⟨-, -, -, h4, h5⟩ := hCg z hz w hw'
    have hr := rpow_le_pow_abs_mul_rpow_of_comparable (2 * p) (hrho z) (hrho w) hD
      (h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hrho w).le))
      (h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hrho z).le))
    unfold weightedNormIntegrand
    calc slowWeight z ^ (2 * p) * (scaledJetNormSq (k + 4) f w / lengthScale w ^ 2)
        ≤ (E * slowWeight w ^ (2 * p)) * (scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) :=
          mul_le_mul_of_nonneg_right hr (div_nonneg (scaledJetNormSq_nonneg _ _ _) (sq_nonneg _))
      _ = E * (slowWeight w ^ (2 * p) * scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) := by ring
  have hS : ∫ w in ball z (lengthScale z / 8), weightedNormIntegrand p (k + 4) f w ≤ weightedNormSq p (k + 4) f :=
    setIntegral_le_integral hint (Eventually.of_forall hwd0)
  have hr0 : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (hrho z).le _
  calc slowWeight z ^ (2 * p) * scaledJetNormSq k f z
      ≤ slowWeight z ^ (2 * p) * (Ca * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) :=
        mul_le_mul_of_nonneg_left hA hr0
    _ = Ca * (slowWeight z ^ (2 * p) * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) := by ring
    _ ≤ Ca * (E * weightedNormSq p (k + 4) f) :=
        mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hS hE0)) hCa0
    _ = Ca * E * weightedNormSq p (k + 4) f := by ring

end ScaledJetNormBounds
open ScaledJetNormBounds

theorem scaledJetPointwiseBound_of_scaledJetCalculus [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : ScaledJetPointwiseBound := by
  intro W _ _ _ k
  obtain ⟨C, -, hC⟩ := scaledJetNormSq_le_integral_ball W k
  exact ⟨⟨C, hC⟩, fun p => slowWeight_pow_mul_scaledJetNormSq_le_weightedNormSq W k p⟩

instance instFactScaledJetPointwiseBound [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : Fact ScaledJetPointwiseBound := ⟨scaledJetPointwiseBound_of_scaledJetCalculus⟩

end MonopoleEquations
