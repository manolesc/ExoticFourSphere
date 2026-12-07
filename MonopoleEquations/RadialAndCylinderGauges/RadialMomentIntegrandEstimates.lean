import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace RadialMomentIntegral
open PlanarFieldEquations

lemma mem_puncturedDisc {r : ℝ} {z : ℂ} : z ∈ puncturedDisc r ↔ z ≠ 0 ∧ ‖z‖ < r := by
  simp [puncturedDisc, and_comm]

lemma isOpen_puncturedDisc (r : ℝ) : IsOpen (puncturedDisc r) := isOpen_ball.sdiff isClosed_singleton

lemma rpow_le_abs_add_abs_of_mem_Icc {r0 r1 b x : ℝ} (h0 : 0 < r0) (hx0 : r0 ≤ x) (hx1 : x ≤ r1) :
    x ^ b ≤ |r0 ^ b| + |r1 ^ b| := by
  have a0 := le_abs_self (r0 ^ b)
  have a1 := le_abs_self (r1 ^ b)
  have a2 := abs_nonneg (r0 ^ b)
  have a3 := abs_nonneg (r1 ^ b)
  rcases le_total 0 b with hb | hb
  · have := Real.rpow_le_rpow (h0.le.trans hx0) hx1 hb
    linarith
  · have := Real.rpow_le_rpow_of_nonpos h0 hx0 hb
    linarith

lemma smul_mem_puncturedDisc {ρ : ℝ} {z : ℂ} (hz : z ∈ puncturedDisc ρ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s • z ∈ puncturedDisc ρ := by
  rw [mem_puncturedDisc] at hz ⊢
  refine ⟨smul_ne_zero hs.1.ne' hz.1, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hs.1.le]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hz.2

lemma exists_norm_comp_smul_le_rpow_add {B : Type} [NormedAddCommGroup B] (ρ : ℝ) (hρ : 0 < ρ) (g : ℂ → B) (C b r0 r1 : ℝ)
    (hg : ContinuousOn g (puncturedDisc (2 * ρ))) (hC : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ρ → ‖g w‖ ≤ C * ‖w‖ ^ b)
    (h0 : 0 < r0) (h1 : r1 < 2 * ρ) :
    ∃ K M, 0 ≤ K ∧ 0 ≤ M ∧ ∀ z : ℂ, r0 ≤ ‖z‖ → ‖z‖ ≤ r1 → ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖g (s • z)‖ ≤ K * s ^ b + M := by
  have hcpt : IsCompact {w : ℂ | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ r1} :=
    (isCompact_closedBall (0 : ℂ) r1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun w hw => by simpa using hw.2)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (hg.mono fun w hw => by
    rw [mem_puncturedDisc]
    exact ⟨norm_pos_iff.1 (hρ.trans_le hw.1), hw.2.trans_lt h1⟩)
  refine ⟨|C| * (|r0 ^ b| + |r1 ^ b|), max M 0, by positivity, le_max_right _ _, ?_⟩
  intro z hz0 hz1 s hs
  have hs0 : 0 < s := hs.1
  have hnorm : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
  have hK : 0 ≤ |C| * (|r0 ^ b| + |r1 ^ b|) * s ^ b :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hs0.le b)
  by_cases hsz : ‖s • z‖ ≤ ρ
  · have hz : z ≠ 0 := norm_pos_iff.1 (h0.trans_le hz0)
    have hne : s • z ≠ 0 := smul_ne_zero hs0.ne' hz
    have hzb := rpow_le_abs_add_abs_of_mem_Icc (b := b) h0 hz0 hz1
    have hsb : 0 ≤ s ^ b := Real.rpow_nonneg hs0.le b
    have hnb : 0 ≤ ‖s • z‖ ^ b := Real.rpow_nonneg (norm_nonneg _) b
    calc ‖g (s • z)‖ ≤ C * ‖s • z‖ ^ b := hC _ hne hsz
      _ ≤ |C| * ‖s • z‖ ^ b := mul_le_mul_of_nonneg_right (le_abs_self C) hnb
      _ = |C| * (s ^ b * ‖z‖ ^ b) := by rw [hnorm, Real.mul_rpow hs0.le (norm_nonneg _)]
      _ ≤ |C| * (s ^ b * (|r0 ^ b| + |r1 ^ b|)) := by gcongr
      _ ≤ |C| * (|r0 ^ b| + |r1 ^ b|) * s ^ b + max M 0 := by
        have := le_max_right M 0; nlinarith
  · push_neg at hsz
    have : ‖g (s • z)‖ ≤ M := hM _ ⟨hsz.le, by
      rw [hnorm]; exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz1⟩
    linarith [le_max_left M 0]

lemma intervalIntegrable_of_norm_le_rpow_add {B : Type} [NormedAddCommGroup B] (g : ℝ → B) (b K M : ℝ) (hb : -1 < b)
    (hc : ContinuousOn g (Ioc 0 1)) (hle : ∀ s ∈ Ioc (0 : ℝ) 1, ‖g s‖ ≤ K * s ^ b + M) :
    IntervalIntegrable g volume 0 1 := by
  have hbi : IntervalIntegrable (fun s : ℝ => K * s ^ b + M) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul K).add intervalIntegrable_const
  refine hbi.mono_fun ?_ ?_
  · rw [uIoc_of_le zero_le_one]; exact hc.aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    exact (hle s hs).trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)

lemma pow_mul_le_rpow_add_of_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (m : ℕ) {K M b X : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hX : X ≤ K * s ^ b + M) : s ^ m * X ≤ K * s ^ ((m : ℝ) + b) + M := by
  have h0 : 0 ≤ s ^ m := pow_nonneg hs.1.le m
  have h1 : s ^ m ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have he : s ^ ((m : ℝ) + b) = s ^ m * s ^ b := by
    rw [Real.rpow_add hs.1, Real.rpow_natCast]
  have hsb : 0 ≤ s ^ b := Real.rpow_nonneg hs.1.le b
  rw [he]
  calc s ^ m * X ≤ s ^ m * (K * s ^ b + M) := mul_le_mul_of_nonneg_left hX h0
    _ = K * (s ^ m * s ^ b) + s ^ m * M := by ring
    _ ≤ K * (s ^ m * s ^ b) + M := by nlinarith

lemma continuousOn_pow_smul_comp_smul {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {ρ : ℝ} (g : ℂ → B)
    (hg : ContinuousOn g (puncturedDisc ρ)) {z : ℂ} (hz : z ∈ puncturedDisc ρ) (m : ℕ) :
    ContinuousOn (fun s : ℝ => s ^ m • g (s • z)) (Ioc 0 1) :=
  (continuousOn_pow m).smul (hg.comp (continuous_id.smul continuous_const).continuousOn
    fun s hs => smul_mem_puncturedDisc hz hs)

lemma hasFDerivAt_pow_smul_comp_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (k : ℕ) (s : ℝ)
    (z : ℂ) (hf : DifferentiableAt ℝ f (s • z)) :
    HasFDerivAt (fun z : ℂ => s ^ k • f (s • z)) ((s ^ (k + 1)) • fderiv ℝ f (s • z)) z := by
  have h1 : HasFDerivAt (fun z : ℂ => s • z) (s • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul s
  have h2 := (hf.hasFDerivAt.comp z h1).const_smul (s ^ k)
  have h3 : (s ^ k • (fderiv ℝ f (s • z)).comp (s • ContinuousLinearMap.id ℝ ℂ)) =
      (s ^ (k + 1)) • fderiv ℝ f (s • z) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_succ]
  rw [h3] at h2
  exact h2

end RadialMomentIntegral
end MonopoleEquations
