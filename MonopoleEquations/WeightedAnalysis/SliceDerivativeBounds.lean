import MonopoleEquations.WeightedAnalysis.CutoffAndWeightBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem iteratedDeriv_slice_fst_eq_iteratedFDeriv {H : ℝ × ℂ → A} (hH : ContDiff ℝ ∞ H) (i : ℕ) (t : ℝ) (w : ℂ) :
    iteratedDeriv i (fun s => H (s, w)) t = iteratedFDeriv ℝ i H (t, w) (fun _ => ((1 : ℝ), (0 : ℂ))) := by
  have e : (fun s => H (s, w)) = (fun q => H ((0, w) + q)) ∘ (ContinuousLinearMap.inl ℝ ℝ ℂ) := by
    funext s; simp
  have hc : ContDiff ℝ ∞ (fun q => H ((0, w) + q)) := hH.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc _
    (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  simp

theorem norm_iteratedFDeriv_slice_snd_le {Φ : ℝ × ℂ → A} (hΦ : ContDiff ℝ ∞ Φ) (j : ℕ) (t : ℝ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (fun w => Φ (t, w)) z‖ ≤
      ‖iteratedFDeriv ℝ j Φ (t, z)‖ * ‖ContinuousLinearMap.inr ℝ ℝ ℂ‖ ^ j := by
  have e : (fun w => Φ (t, w)) = (fun q => Φ ((t, 0) + q)) ∘ (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    funext w; simp
  have hc : ContDiff ℝ ∞ (fun q => Φ ((t, 0) + q)) := hΦ.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc _ (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp

theorem isScaledDerivBoundedFamily_of_eq_zero_of_one_le_norm [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] {H : ℝ × ℂ → A} (hH : ContDiff ℝ ∞ H)
    (hv : ∀ t z, 1 ≤ ‖z‖ → H (t, z) = 0) : IsScaledDerivBoundedFamily 0 (fun t z => H (t, z)) := by
  refine ⟨by simpa using hH.contDiffOn, fun i k T => ?_⟩
  set Φ : ℝ × ℂ → A := fun q => iteratedFDeriv ℝ i H q (fun _ => ((1 : ℝ), (0 : ℂ))) with hΦd
  have hΦ : ContDiff ℝ ∞ Φ := by
    refine contDiff_infty.2 fun n => ?_
    have h1 : ContDiff ℝ n (iteratedFDeriv ℝ i H) := hH.iteratedFDeriv_right (by exact_mod_cast le_top)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ × ℂ) A (fun _ => ((1 : ℝ), (0 : ℂ)))).contDiff.comp h1
  have hder : ∀ t w, iteratedDeriv i (fun s => H (s, w)) t = Φ (t, w) := fun t w => iteratedDeriv_slice_fst_eq_iteratedFDeriv hH i t w
  have hKc : IsCompact (Set.Icc (-T) T ×ˢ Metric.closedBall (0 : ℂ) 1) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hM : ∀ j, ∃ M, ∀ q ∈ Set.Icc (-T) T ×ˢ Metric.closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ j Φ q‖ ≤ M := fun j =>
    hKc.exists_bound_of_continuousOn (hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using hM
  set c := ‖ContinuousLinearMap.inr ℝ ℝ ℂ‖
  refine ⟨∑ j ∈ Finset.range (k + 1), (M j * c ^ j) ^ 2, fun t ht z hz => ?_⟩
  have e1 : (fun w => iteratedDeriv i (fun s => H (s, w)) t) = fun w => Φ (t, w) := funext fun w => hder t w
  simp only [e1]
  have hr : slowWeight z ^ (2 * (0 : ℝ)) = 1 := by simp
  rw [hr, mul_one]
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · unfold scaledJetNormSq
    refine Finset.sum_le_sum fun j _ => ?_
    have hb := (norm_iteratedFDeriv_slice_snd_le hΦ j t z).trans (mul_le_mul_of_nonneg_right
      (hM j (t, z) ⟨Set.mem_Icc.mpr (abs_le.mp ht), by simpa using hz1⟩) (by positivity))
    have hl0 : 0 ≤ lengthScale z ^ j := pow_nonneg (lengthScale_slowWeight_bounds z).1.le j
    have hl1 : lengthScale z ^ j ≤ 1 := pow_le_one₀ (lengthScale_slowWeight_bounds z).1.le (lengthScale_slowWeight_bounds z).2.1
    have h0 := norm_nonneg (iteratedFDeriv ℝ j (fun w => Φ (t, w)) z)
    have : lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => Φ (t, w)) z‖ ≤ M j * c ^ j := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  · have hloc : (fun w => Φ (t, w)) =ᶠ[𝓝 z] fun _ => (0 : A) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with w hw
      rw [← hder]
      have : (fun s => H (s, w)) = fun _ => 0 := funext fun s => hv s w (le_of_lt hw)
      rw [this]; simp [iteratedDeriv_eq_iteratedFDeriv]
    rw [scaledJetNormSq_congr_of_eventuallyEq k hloc, scaledJetNormSq_zero_fun]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _

theorem isScaledDerivBoundedFamily_of_eq_of_one_lt_norm [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] {H : ℝ × ℂ → A} {g : ℂ → A} (hH : ContDiff ℝ ∞ H)
    (hg : IsScaledDerivBounded 0 g) (hf : ∀ t z, 1 < ‖z‖ → H (t, z) = g z) : IsScaledDerivBoundedFamily 0 (fun t z => H (t, z)) := by
  have h1 : IsScaledDerivBoundedFamily 0 (fun t z => diskCutoff z • H (t, z)) :=
    isScaledDerivBoundedFamily_of_eq_zero_of_one_le_norm (H := fun q => diskCutoff q.2 • H q) ((contDiff_cutoff.comp contDiff_snd).smul hH)
      (fun t z hz => by simp [(cutoff_mem_unitInterval_and_support z).2.2.2 hz])
  have h2 : IsScaledDerivBoundedFamily 0 (fun t z => (1 - diskCutoff z) • (H (t, z) - g z)) := by
    refine isScaledDerivBoundedFamily_of_eq_zero_of_lt_slowWeight 4 0 ?_ fun t z _ hr => ?_
    · exact ((contDiff_const.sub (contDiff_cutoff.comp contDiff_snd)).contDiffOn).smul
        (hH.contDiffOn.sub (hg.contDiffOn.comp contDiff_snd.contDiffOn fun q hq => hq.2))
    · rcases norm_lt_or_one_lt_of_four_lt_slowWeight hr with h | h
      · simp [(cutoff_mem_unitInterval_and_support z).2.2.1 (by linarith)]
      · simp [hf t z h]
  have h3 : IsScaledDerivBoundedFamily 0 (fun t z => (1 - diskCutoff z) • g z) := isScaledDerivBoundedFamily_const (isScaledDerivBounded_zero_smul isScaledDerivBounded_one_sub_cutoff hg)
  refine isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add h1 h2) h3) fun t z _ => ?_
  simp only [smul_sub, sub_smul, one_smul]; abel

theorem isRapidlyDecaying_lengthScale_smul_of_eq_zero [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] {f : ℂ → A} (hf : IsScaledDerivBounded 0 f) (hv : ∀ z, 1 ≤ ‖z‖ → f z = 0) :
    IsRapidlyDecaying (fun z => lengthScale z • f z) := by
  intro p
  have hs : ContDiffOn ℝ ∞ (fun z => lengthScale z • f z) originComplement := isWeight_lengthScale.contDiffOn.smul hf.contDiffOn
  refine ⟨hs, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_scaledJetNormSq_bilinear_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A) k
  have hl := fun i => isWeight_lengthScale.scaledJetNormSq_le_sq i
  choose Cl hCl using hl
  have hb := fun i => hf.scaledJetNormSq_le i
  choose Cf hCf using hb
  obtain ⟨Cp, hCp⟩ := exists_rpow_norm_le_slowWeight_rpow 2 (by norm_num) (2 * p)
  set S := ∑ i ∈ Finset.range (k + 1), |Cl i| * |Cf (k - i)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨|C| * S * 4 * |Cp|, fun z hz => ?_⟩
  have hrp : 0 < slowWeight z ^ (2 * p) := Real.rpow_pos_of_pos (baseWeight_pos z) _
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have h1 := hC lengthScale f isWeight_lengthScale.contDiffOn hf.contDiffOn z hz
    simp only [ContinuousLinearMap.lsmul_apply] at h1
    have hsum : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i lengthScale z * scaledJetNormSq (k - i) f z ≤ S * lengthScale z ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have a1 : scaledJetNormSq i lengthScale z ≤ |Cl i| * lengthScale z ^ 2 := (hCl i z hz).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      have a2 : scaledJetNormSq (k - i) f z ≤ |Cf (k - i)| := by
        have := hCf (k - i) z hz; simp at this; exact this.trans (le_abs_self _)
      have b1 := scaledJetNormSq_nonneg isWeight_lengthScale.contDiffOn i z
      have b2 := scaledJetNormSq_nonneg hf.contDiffOn (k - i) z
      calc scaledJetNormSq i lengthScale z * scaledJetNormSq (k - i) f z ≤ (|Cl i| * lengthScale z ^ 2) * |Cf (k - i)| :=
            mul_le_mul a1 a2 b2 (by positivity)
        _ = |Cl i| * |Cf (k - i)| * lengthScale z ^ 2 := by ring
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i lengthScale z * scaledJetNormSq (k - i) f z :=
      Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg isWeight_lengthScale.contDiffOn i z) (scaledJetNormSq_nonneg hf.contDiffOn (k - i) z)
    have hell : lengthScale z ^ 2 ≤ 4 * (|Cp| * slowWeight z ^ (2 * p)) := by
      have e1 := (lengthScale_slowWeight_bounds_of_mem_puncturedPlane hz).1
      have e0 := (lengthScale_slowWeight_bounds z).1
      have e2 := hCp z hz hz1
      rw [show ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ 2 by norm_cast] at e2
      have e3 : Cp * slowWeight z ^ (2 * p) ≤ |Cp| * slowWeight z ^ (2 * p) := mul_le_mul_of_nonneg_right (le_abs_self _) hrp.le
      nlinarith
    calc scaledJetNormSq k (fun w => lengthScale w • f w) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i lengthScale z * scaledJetNormSq (k - i) f z := h1
      _ ≤ |C| * (S * lengthScale z ^ 2) := by
          calc _ ≤ |C| * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i lengthScale z * scaledJetNormSq (k - i) f z :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
            _ ≤ _ := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ ≤ |C| * (S * (4 * (|Cp| * slowWeight z ^ (2 * p)))) := by gcongr
      _ = |C| * S * 4 * |Cp| * slowWeight z ^ (2 * p) := by ring
  · have hloc : (fun w => lengthScale w • f w) =ᶠ[𝓝 z] fun _ => (0 : A) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with w hw
      simp [hv w (le_of_lt hw)]
    rw [scaledJetNormSq_congr_of_eventuallyEq k hloc, scaledJetNormSq_zero_fun]; positivity

theorem isRapidlyDecaying_lengthScale_mul_cutoff [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] : IsRapidlyDecaying (fun z => lengthScale z * diskCutoff z) := by
  have := isRapidlyDecaying_lengthScale_smul_of_eq_zero (f := diskCutoff) isScaledDerivBounded_cutoff fun z hz => (cutoff_mem_unitInterval_and_support z).2.2.2 hz
  simpa using this

theorem isScaledDerivBoundedFamily_lengthScale_smul_of_eq_zero [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] {K : ℝ → ℂ → A} (hK : IsScaledDerivBoundedFamily 0 K)
    (hv : ∀ t z, 1 < ‖z‖ → K t z = 0) (p : ℝ) : IsScaledDerivBoundedFamily p (fun t z => lengthScale z • K t z) := by
  have h1 : IsScaledDerivBoundedFamily p (fun t z => (lengthScale z * diskCutoff z) • K t z) := by
    simpa using isScaledDerivBoundedFamily_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A)
      (isScaledDerivBoundedFamily_const (isRapidlyDecaying_lengthScale_mul_cutoff p)) hK
  have h2 : IsScaledDerivBoundedFamily p (fun t z => (lengthScale z * (1 - diskCutoff z)) • K t z) := by
    refine isScaledDerivBoundedFamily_of_eq_zero_of_lt_slowWeight 4 p ?_ fun t z _ hr => ?_
    · exact ((isWeight_lengthScale.contDiffOn.comp contDiff_snd.contDiffOn fun q hq => hq.2).mul
        ((contDiff_const.sub (contDiff_cutoff.comp contDiff_snd)).contDiffOn)).smul hK.contDiffOn
    · rcases norm_lt_or_one_lt_of_four_lt_slowWeight hr with h | h
      · simp [(cutoff_mem_unitInterval_and_support z).2.2.1 (by linarith)]
      · simp [hv t z h]
  refine isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_add h1 h2) fun t z _ => ?_
  simp only [← add_smul]; congr 1; ring
end
end ModelOperatorWeights
end MonopoleEquations
