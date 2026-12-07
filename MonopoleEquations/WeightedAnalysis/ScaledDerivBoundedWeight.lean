import MonopoleEquations.WeightedAnalysis.AngularTransport
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fact ScaledDerivBoundedCalculus]
theorem isScaledDerivBounded_const (c : A) : IsScaledDerivBounded 0 (fun _ : ℂ => c) := ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).1 c
theorem isScaledDerivBounded_congr {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : Set.EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.1 p f g hf h
theorem exists_norm_le_of_isScaledDerivBounded {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) : ∃ C, ∀ z ∈ originComplement, ‖f z‖ ≤ C * slowWeight z ^ p :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.1
theorem isScaledDerivBounded_smul {f : ℂ → ℝ} {g : ℂ → A} (hf : IsScaledDerivBounded 0 f) (hg : IsScaledDerivBounded 0 g) : IsScaledDerivBounded 0 (fun z => f z • g z) := by
  have := ((Fact.out : ScaledDerivBoundedCalculus) ℝ A A).2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 0 0 f g hf hg
  rw [add_zero] at this
  exact isScaledDerivBounded_congr this fun z _ => by simp
theorem isScaledDerivBounded_of_eqOn_open_union (f : ℂ → A) (p : ℝ) (O O' : Set ℂ) (g g' : ℂ → A) (hf : ContDiffOn ℝ ∞ f originComplement) (hO : IsOpen O)
    (hO' : IsOpen O') (hc : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (h1 : Set.EqOn f g O) (h2 : Set.EqOn f g' O')
    (hg : IsScaledDerivBounded p g) (hg' : IsScaledDerivBounded p g') : IsScaledDerivBounded p f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.2.2.2.2.2.2.1 f p O O' g g' hf hO hO' hc h1 h2 hg hg'
end

section
variable [Fact ScaleFunctionsProperties]
theorem cutoff_spec (z : ℂ) : 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → diskCutoff z = 1) ∧ (1 ≤ ‖z‖ → diskCutoff z = 0) :=
  (Fact.out : ScaleFunctionsProperties).2.1 z
theorem cutoff_neg (z : ℂ) : diskCutoff (-z) = diskCutoff z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.1
theorem one_le_slowWeight (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem norm_le_slowWeight {z : ℂ} (h : 1 ≤ ‖z‖) : ‖z‖ ≤ slowWeight z := (((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 h).2.1
theorem one_sub_log_norm_le_slowWeight {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ ≤ 1 / 2) : 1 - Real.log ‖z‖ ≤ slowWeight z :=
  (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.2 h).2.1
theorem exists_nonneg_norm_le_of_isScaledDerivBounded [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {f : ℂ → A}
    (hf : IsScaledDerivBounded p f) : ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, ‖f z‖ ≤ C * slowWeight z ^ p := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_isScaledDerivBounded hf
  refine ⟨|C|, abs_nonneg _, fun z hz => (hC z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_slowWeight z)) _)
theorem isScaledDerivBounded_cutoff [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBounded 0 (diskCutoff : ℂ → ℝ) := by
  refine isScaledDerivBounded_of_eqOn_open_union diskCutoff 0 (Metric.ball 0 (1 / 2)) {z | 1 < ‖z‖} (fun _ => 1) (fun _ => 0)
    (Fact.out : ScaleFunctionsProperties).1.contDiffOn Metric.isOpen_ball (isOpen_lt continuous_const continuous_norm) ⟨3, fun z _ hR => ?_⟩
    (fun z hz => (cutoff_spec z).2.2.1 (le_of_lt (by simpa using hz)))
    (fun z hz => (cutoff_spec z).2.2.2 (le_of_lt hz)) (isScaledDerivBounded_const 1) (isScaledDerivBounded_const 0)
  by_contra hn
  simp only [Set.mem_union, Metric.mem_ball, dist_zero_right, Set.mem_setOf_eq, not_or, not_lt] at hn
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  have hl1 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hn.2
  have hl2 : -Real.log 2 ≤ Real.log ‖z‖ := by
    rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith [hn.1])
  have hc := cutoff_spec z
  have h2 := Real.log_two_lt_d9
  have hr : slowWeight z = √(1 + ‖z‖ ^ 2) - diskCutoff z * Real.log ‖z‖ := rfl
  nlinarith [mul_nonneg (sub_nonneg.2 hc.2.1) (neg_nonneg.2 hl1)]
end

section
variable [Fact WeightProperties]
theorem isScaledDerivBounded_connectionWeight : IsScaledDerivBounded 0 connectionWeight := (Fact.out : WeightProperties).2.2.2.1
theorem connectionWeight_pos {z : ℂ} (hz : z ∈ originComplement) : 0 < connectionWeight z := (Fact.out : WeightProperties).2.2.1.pos z hz
theorem connectionWeight_neg (z : ℂ) : connectionWeight (-z) = connectionWeight z := ((Fact.out : WeightProperties).2.2.2.2.2.1 z).2.2.1
end

theorem exists_norm_connectionWeight_smul_le_of_isRapidlyDecaying [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℂ → W} (hf : IsRapidlyDecaying f) : ∃ K, 0 ≤ K ∧ ∀ z ∈ originComplement, ‖connectionWeight z • f z‖ ≤ K * (slowWeight z)⁻¹ := by
  obtain ⟨C1, h1, hC1⟩ := exists_nonneg_norm_le_of_isScaledDerivBounded isScaledDerivBounded_connectionWeight
  obtain ⟨C2, h2, hC2⟩ := exists_nonneg_norm_le_of_isScaledDerivBounded (hf (-1))
  refine ⟨C1 * C2, mul_nonneg h1 h2, fun z hz => ?_⟩
  have a := hC1 z hz
  have b := hC2 z hz
  rw [Real.rpow_zero, mul_one] at a
  rw [Real.rpow_neg_one] at b
  rw [norm_smul, mul_assoc]
  exact mul_le_mul a b (norm_nonneg _) h1

theorem tendsto_cocompact_of_norm_sub_le_inv_slowWeight {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fact ScaleFunctionsProperties] {F : ℂ → W} {a : W} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖F z - a‖ ≤ K * (slowWeight z)⁻¹) : Tendsto F (cocompact ℂ) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t : Tendsto (fun z : ℂ => K * ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using (tendsto_norm_cocompact_atTop.inv_tendsto_atTop).const_mul K
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)] with z hz
  have hz0 : 0 < ‖z‖ := by linarith
  exact (h z hz).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hz0 (norm_le_slowWeight hz)) hK)
theorem tendsto_of_norm_sub_le_mul_inv_slowWeight {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fact ScaleFunctionsProperties] {F : ℝ → W} {a : W} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ r : ℝ, 0 < r → r < 1 / 2 → ‖F r - a‖ ≤ K * (slowWeight (r : ℂ))⁻¹) :
    Tendsto F (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun r => 1 - Real.log r) (𝓝[>] (0 : ℝ)) atTop := by
    have := tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    refine this.congr fun r => ?_
    simp [sub_eq_add_neg]
  have t : Tendsto (fun r => K * (1 - Real.log r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (h1.inv_tendsto_atTop).const_mul K
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  have hn : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.1.le
  have hz : (r : ℂ) ∈ originComplement := by
    show (r : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.2 hr.1.ne'
  have hl : Real.log r < 0 := Real.log_neg hr.1 (by linarith [hr.2])
  have hb := one_sub_log_norm_le_slowWeight hz (by rw [hn]; exact hr.2.le)
  rw [hn] at hb
  exact (h r hr.1 hr.2).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hb) hK)
end TorusPathConjugation
end MonopoleEquations
