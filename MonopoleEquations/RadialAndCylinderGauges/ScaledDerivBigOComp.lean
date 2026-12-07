import MonopoleEquations.RadialAndCylinderGauges.ScaledDerivBigONormRpow
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledIteratedDerivativeBounds
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem fderiv_comp_apply_of_contDiffOn {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {ρ : ℝ} {f : ℂ → A}
    {O K : Set A} {H : A → B} (hH : ContDiffOn ℝ ∞ H O) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ))) (hmaps : ∀ z ∈ puncturedDisc (2 * ρ), f z ∈ K) (hKO : K ⊆ O)
    {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) (v : ℂ) :
    fderiv ℝ (fun y => H (f y)) z v = fderiv ℝ H (f z) (fderiv ℝ f z v) := by
  have h1 : DifferentiableAt ℝ H (f z) :=
    (hH.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hKO (hmaps z hz)))
  have h2 : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by simp)).differentiableAt ((isOpen_puncturedDisc _).mem_nhds hz)
  rw [show (fun y => H (f y)) = H ∘ f from rfl, fderiv_comp z h1 h2]
  rfl

theorem scaledIteratedFDerivBigO_zero_comp {ρ : ℝ} {f : ℂ → A} {O K : Set A} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ))) (hmaps : ∀ z ∈ puncturedDisc (2 * ρ), f z ∈ K)
    (hdt : ∀ i, ScaledIteratedFDerivBigO (-1) ρ i (derivAlongReal f)) (hdh : ∀ i, ScaledIteratedFDerivBigO (-1) ρ i (derivAlongImag f)) (n : ℕ) :
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (H : A → B), ContDiffOn ℝ ∞ H O →
      ∀ i ≤ n, ScaledIteratedFDerivBigO 0 ρ i (fun z => H (f z)) := by
  induction n with
  | zero =>
    intro B _ _ H hH i hi
    obtain rfl : i = 0 := by omega
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hKO)
    refine scaledIteratedFDerivBigO_zero_iff.2 ⟨M, fun z hz hr => ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact hM _ (hmaps z (mem_puncturedDisc_two_mul hz hr))
  | succ n ih =>
    intro B _ _ H hH i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact ih B H hH i (by omega)
    obtain rfl : i = n + 1 := by omega
    have hU := isOpen_puncturedDisc (2 * ρ)
    have hHf : ContDiffOn ℝ ∞ (fun z => H (f z)) (puncturedDisc (2 * ρ)) :=
      hH.comp hf fun z hz => hKO (hmaps z hz)
    have hH' : ContDiffOn ℝ ∞ (fderiv ℝ H) O := ((contDiffOn_infty_iff_fderiv_of_isOpen hO).1 hH).2
    have hH'f : ContDiffOn ℝ ∞ (fun z => fderiv ℝ H (f z)) (puncturedDisc (2 * ρ)) :=
      hH'.comp hf fun z hz => hKO (hmaps z hz)
    have ih' := ih (A →L[ℝ] B) (fderiv ℝ H) hH'
    have b1 := scaledIteratedFDerivBigO_bilinear_apply (ContinuousLinearMap.id ℝ (A →L[ℝ] B)) hH'f (contDiffOn_derivAlongReal hU hf) ih' (fun i _ => hdt i)
    have b2 := scaledIteratedFDerivBigO_bilinear_apply (ContinuousLinearMap.id ℝ (A →L[ℝ] B)) hH'f (contDiffOn_derivAlongImag hU hf) ih' (fun i _ => hdh i)
    rw [show (0 : ℝ) + -1 = 0 - 1 by norm_num] at b1 b2
    refine scaledIteratedFDerivBigO_succ_of_derivAlongReal_derivAlongImag hHf (scaledIteratedFDerivBigO_congr (fun z hz => ?_) b1) (scaledIteratedFDerivBigO_congr (fun z hz => ?_) b2)
    · simp only [derivAlongReal, ContinuousLinearMap.id_apply]
      exact (fderiv_comp_apply_of_contDiffOn hH hO hf hmaps hKO hz 1).symm
    · simp only [derivAlongImag, ContinuousLinearMap.id_apply]
      exact (fderiv_comp_apply_of_contDiffOn hH hO hf hmaps hKO hz Complex.I).symm

theorem exists_scaledDerivBigONearOrigin_comp_sub [FiniteDimensional ℝ A] {ρ : ℝ} (hρ : 0 < ρ) (G : A → A') (O : Set A) (c : A) (a : ℝ)
    (f : ℂ → A) (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) (hc : c ∈ O) (ha : 0 < a)
    (h : ScaledDerivBigONearOrigin a ρ fun z => f z - c) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ (∀ z ∈ puncturedDisc (2 * ρ'), f z ∈ O) ∧ ScaledDerivBigONearOrigin a ρ' fun z => G (f z) - G c := by
  obtain ⟨e, he, heO⟩ := Metric.isOpen_iff.1 hO c hc
  have hKO : closedBall c (e / 2) ⊆ O := (closedBall_subset_ball (by linarith)).trans heO
  have hK : IsCompact (closedBall c (e / 2)) := isCompact_closedBall c (e / 2)
  obtain ⟨C0, hC00, hC0⟩ := exists_nonneg_const_of_scaledIteratedFDerivBigO (h.2 0)
  simp only [pow_zero, one_mul, iteratedFDerivNorm, norm_iteratedFDeriv_zero] at hC0
  obtain ⟨x, hx0, hxC⟩ : ∃ x : ℝ, 0 < x ∧ C0 * x ≤ e / 2 := by
    refine ⟨e / 2 / (C0 + 1), by positivity, ?_⟩
    calc C0 * (e / 2 / (C0 + 1)) ≤ (C0 + 1) * (e / 2 / (C0 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = e / 2 := by field_simp
  obtain ⟨t, ht0, hta⟩ : ∃ t : ℝ, 0 < t ∧ t ^ a = x :=
    ⟨x ^ a⁻¹, Real.rpow_pos_of_pos hx0 _, Real.rpow_inv_rpow hx0.le ha.ne'⟩
  obtain ⟨ρ', hρ'0, hρ'ρ, hρ't⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ 2 * ρ' ≤ ρ ∧ 2 * ρ' ≤ t :=
    ⟨min (ρ / 2) (t / 2), by positivity, by linarith [min_le_left (ρ / 2) (t / 2)],
      by linarith [min_le_right (ρ / 2) (t / 2)]⟩
  have hmaps : ∀ z ∈ puncturedDisc (2 * ρ'), f z ∈ closedBall c (e / 2) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hzr : ‖z‖ < 2 * ρ' := by simpa using hz.1
    rw [mem_closedBall, dist_eq_norm]
    calc ‖f z - c‖ ≤ C0 * ‖z‖ ^ a := hC0 z hz0 (by linarith)
      _ ≤ C0 * t ^ a :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (by linarith) ha.le) hC00
      _ ≤ e / 2 := by rw [hta]; exact hxC
  refine ⟨ρ', hρ'0, by linarith, fun z hz => hKO (hmaps z hz), ?_⟩
  have hU := isOpen_puncturedDisc (2 * ρ')
  have hsub : puncturedDisc (2 * ρ') ⊆ puncturedDisc (2 * ρ) := puncturedDisc_mono (by linarith)
  have hfU : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ')) :=
    ((h.1.add (contDiffOn_const (c := c))).mono hsub).congr fun z _ => by simp
  have edt : derivAlongReal (fun z => f z - c) = derivAlongReal f := by funext z; simp [derivAlongReal, fderiv_sub_const]
  have edh : derivAlongImag (fun z => f z - c) = derivAlongImag f := by funext z; simp [derivAlongImag, fderiv_sub_const]
  have hdt0 : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongReal f) := edt ▸ scaledDerivBigONearOrigin_derivAlongReal h
  have hdh0 : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongImag f) := edh ▸ scaledDerivBigONearOrigin_derivAlongImag h
  have hdt' : ∀ i, ScaledIteratedFDerivBigO (-1) ρ' i (derivAlongReal f) := fun i => scaledIteratedFDerivBigO_mono_exponent (by linarith) (scaledIteratedFDerivBigO_mono_radius (by linarith) (hdt0.2 i))
  have hdh' : ∀ i, ScaledIteratedFDerivBigO (-1) ρ' i (derivAlongImag f) := fun i => scaledIteratedFDerivBigO_mono_exponent (by linarith) (scaledIteratedFDerivBigO_mono_radius (by linarith) (hdh0.2 i))
  have hG' : ContDiffOn ℝ ∞ (fderiv ℝ G) O := ((contDiffOn_infty_iff_fderiv_of_isOpen hO).1 hG).2
  have hc0 := scaledIteratedFDerivBigO_zero_comp hO hK hKO hfU hmaps hdt' hdh'
  have tipG' : ScaledDerivBigONearOrigin 0 ρ' (fun z => fderiv ℝ G (f z)) :=
    ⟨hG'.comp hfU (fun z hz => hKO (hmaps z hz)), fun j => hc0 j _ (fderiv ℝ G) hG' j le_rfl⟩
  have tdt : ScaledDerivBigONearOrigin (a - 1) ρ' (derivAlongReal f) := scaledDerivBigONearOrigin_mono_radius hdt0 (by linarith)
  have tdh : ScaledDerivBigONearOrigin (a - 1) ρ' (derivAlongImag f) := scaledDerivBigONearOrigin_mono_radius hdh0 (by linarith)
  have hGf : ContDiffOn ℝ ∞ (fun z => G (f z) - G c) (puncturedDisc (2 * ρ')) :=
    (hG.comp hfU (fun z hz => hKO (hmaps z hz))).sub contDiffOn_const
  refine scaledDerivBigONearOrigin_of_norm_le_of_partialDerivs hGf ?_ ?_ ?_
  · obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen hO (by simp)).mono hKO)
    have hdiff : ∀ y ∈ closedBall c (e / 2), DifferentiableAt ℝ G y := fun y hy =>
      (hG.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hKO hy))
    refine ⟨max L 0 * C0, fun z hz hr => ?_⟩
    have hzU := mem_puncturedDisc_two_mul hz hr
    have mv := (convex_closedBall c (e / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff
      (C := max L 0) (fun y hy => (hL y hy).trans (le_max_left L 0)) (mem_closedBall_self (by linarith)) (hmaps z hzU)
    calc ‖G (f z) - G c‖ ≤ max L 0 * ‖f z - c‖ := mv
      _ ≤ max L 0 * (C0 * ‖z‖ ^ a) :=
          mul_le_mul_of_nonneg_left (hC0 z hz (by linarith)) (le_max_right _ _)
      _ = _ := by ring
  · have := scaledDerivBigONearOrigin_bilinear tipG' tdt (ContinuousLinearMap.id ℝ (A →L[ℝ] A'))
    rw [zero_add] at this
    refine scaledDerivBigONearOrigin_congr this fun z hz => ?_
    simp only [derivAlongReal, fderiv_sub_const, ContinuousLinearMap.id_apply]
    exact (fderiv_comp_apply_of_contDiffOn hG hO hfU hmaps hKO hz 1).symm
  · have := scaledDerivBigONearOrigin_bilinear tipG' tdh (ContinuousLinearMap.id ℝ (A →L[ℝ] A'))
    rw [zero_add] at this
    refine scaledDerivBigONearOrigin_congr this fun z hz => ?_
    simp only [derivAlongImag, fderiv_sub_const, ContinuousLinearMap.id_apply]
    exact (fderiv_comp_apply_of_contDiffOn hG hO hfU hmaps hKO hz Complex.I).symm

end
end ScaledIteratedDerivativeBounds
end MonopoleEquations
