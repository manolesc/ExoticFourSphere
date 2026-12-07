import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities

open scoped RealInnerProductSpace
open MeasureTheory Complex Set Real

noncomputable section
namespace MonopoleEquations
namespace PeriodicDerivNormInequality

lemma zero_lt_two_pi : (0 : ℝ) < 2 * π := by positivity

lemma periodic_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) (T : ℝ)
    (hp : Function.Periodic g T) : Function.Periodic (deriv g) T := by
  intro θ
  have : (fun x => g (x + T)) = g := funext hp
  rw [← deriv_comp_add_const, this]

lemma intervalFrequencyCoeff_deriv (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2 * π))
    (k : ℤ) (hk : k ≠ 0) :
    fourierCoeffOn zero_lt_two_pi (deriv g) k = ((k : ℂ) * I) * fourierCoeffOn zero_lt_two_pi g k := by
  have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x => (hg.differentiable one_ne_zero x).hasDerivAt
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgT : g (2 * π) = g 0 := by simpa using hp 0
  have h := fourierCoeffOn_of_hasDerivAt zero_lt_two_pi hk (fun x _ => hd x) (hdc.intervalIntegrable _ _)
  rw [hgT, sub_self, mul_zero, zero_sub] at h
  rw [h]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hI : I ≠ 0 := I_ne_zero
  push_cast
  field_simp
  ring_nf

lemma memLp_two_of_continuous (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc a b))
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx))

lemma integral_norm_sq_le_deriv_of_mean_zero_complex (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2 * π))
    (h0 : ∫ θ in (0 : ℝ)..2 * π, g θ = 0) :
    ∫ θ in (0 : ℝ)..2 * π, ‖g θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖deriv g θ‖ ^ 2 := by
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have P1 := hasSum_sq_fourierCoeffOn zero_lt_two_pi (memLp_two_of_continuous g hg.continuous 0 (2 * π))
  have hsum_dg := hasSum_sq_fourierCoeffOn zero_lt_two_pi (memLp_two_of_continuous (deriv g) hdc 0 (2 * π))
  have hle := hasSum_le (fun k => ?_) P1 hsum_dg
  · simp only [smul_eq_mul, sub_zero] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr zero_lt_two_pi)
  · by_cases hk : k = 0
    · subst hk
      have hc0 : fourierCoeffOn zero_lt_two_pi g 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp [h0]
      rw [hc0, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [intervalFrequencyCoeff_deriv g hg hp k hk, norm_mul, norm_mul, norm_I, mul_one, mul_pow,
        Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOn zero_lt_two_pi g k‖]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def complexInnerCoord (w : E) : E →L[ℝ] ℂ := (innerSL ℝ w).smulRight (1 : ℂ)

lemma complexInnerCoord_apply (w x : E) : complexInnerCoord w x = ((⟪w, x⟫ : ℝ) : ℂ) := by
  simp [complexInnerCoord, Complex.real_smul]

lemma integral_norm_sq_le_deriv_of_mean_zero (f : ℝ → E) (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * π))
    (h0 : ∫ θ in (0 : ℝ)..2 * π, f θ = 0) :
    ∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖deriv f θ‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hfc := hf.continuous
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hi : ∀ i, ∫ θ in (0 : ℝ)..2 * π, ‖complexInnerCoord (b i) (f θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..2 * π, ‖complexInnerCoord (b i) (deriv f θ)‖ ^ 2 := by
    intro i
    set L := complexInnerCoord (b i)
    have hd : ∀ θ, deriv (fun θ => L (f θ)) θ = L (deriv f θ) := fun θ =>
      (L.hasFDerivAt.comp_hasDerivAt θ (hf.differentiable one_ne_zero θ).hasDerivAt).deriv
    have hs := integral_norm_sq_le_deriv_of_mean_zero_complex (fun θ => L (f θ)) (L.contDiff.comp hf) (fun θ => by simp only [hp θ])
      (by rw [L.intervalIntegral_comp_comm (hfc.intervalIntegrable _ _), h0, map_zero])
    simpa only [hd] using hs
  have S : ∀ v : ℝ → E, Continuous v → ∑ i, ∫ θ in (0 : ℝ)..2 * π, ‖complexInnerCoord (b i) (v θ)‖ ^ 2 =
      ∫ θ in (0 : ℝ)..2 * π, ‖v θ‖ ^ 2 := by
    intro v hv
    rw [← intervalIntegral.integral_finsetSum (fun i _ =>
      (by fun_prop : Continuous fun θ => ‖complexInnerCoord (b i) (v θ)‖ ^ 2).intervalIntegrable _ _)]
    congr 1; funext θ
    simp_rw [complexInnerCoord_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact b.sum_sq_inner_right (v θ)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rwa [S f hfc, S (deriv f) hdc] at hsum

lemma sq_norm_le_integral_sq_norm_add_integral_sq_norm_deriv (f : ℝ → E) (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * π)) (θ₀ : ℝ) :
    ‖f θ₀‖ ^ 2 ≤ 2 * (∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2) +
      ∫ θ in (0 : ℝ)..2 * π, ‖deriv f θ‖ ^ 2 := by
  have hfc := hf.continuous
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdp := periodic_deriv f _ hp
  have hgc : Continuous fun θ => ‖f θ‖ ^ 2 := by fun_prop
  have hDc : Continuous fun θ => ‖deriv f θ‖ ^ 2 := by fun_prop
  have hhc : Continuous fun θ => ‖f θ‖ ^ 2 + ‖deriv f θ‖ ^ 2 := hgc.add hDc
  have hic : Continuous fun θ => 2 * ⟪f θ, deriv f θ⟫ := by fun_prop
  have hgd : ∀ θ, HasDerivAt (fun θ => ‖f θ‖ ^ 2) (2 * ⟪f θ, deriv f θ⟫) θ := fun θ =>
    ((hf.differentiable one_ne_zero θ).hasDerivAt).norm_sq
  have hgd_le : ∀ θ, 2 * ⟪f θ, deriv f θ⟫ ≤ ‖f θ‖ ^ 2 + ‖deriv f θ‖ ^ 2 := fun θ => by
    have := real_inner_le_norm (f θ) (deriv f θ)
    nlinarith [sq_nonneg (‖f θ‖ - ‖deriv f θ‖)]
  obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = θ₀ - 2 * π := ⟨_, rfl⟩
  have ha : a + 2 * π = θ₀ := by rw [ha']; ring
  have hle_a : a ≤ θ₀ := by rw [ha']; linarith [pi_pos]
  have key : ∀ θ ∈ Icc a θ₀, ‖f θ₀‖ ^ 2 ≤
      ‖f θ‖ ^ 2 + ∫ t in a..θ₀, (‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) := by
    intro θ hθ
    have e1 : ∫ t in θ..θ₀, 2 * ⟪f t, deriv f t⟫ = ‖f θ₀‖ ^ 2 - ‖f θ‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t) (hic.intervalIntegrable _ _)
    have e2 : ∫ t in θ..θ₀, 2 * ⟪f t, deriv f t⟫ ≤
        ∫ t in θ..θ₀, (‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hθ.2 (hic.intervalIntegrable _ _)
        (hhc.intervalIntegrable _ _) (fun t _ => hgd_le t)
    have e3 : ∫ t in θ..θ₀, (‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) ≤
        ∫ t in a..θ₀, (‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) :=
      intervalIntegral.integral_mono_interval hθ.1 hθ.2 le_rfl
        (ae_of_all _ fun t => by positivity) (hhc.intervalIntegrable _ _)
    linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∫ t in a..θ₀, (‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) := ⟨_, rfl⟩
  rw [← hH] at key
  have avg : ∫ _ in a..θ₀, ‖f θ₀‖ ^ 2 ≤ ∫ u in a..θ₀, (‖f u‖ ^ 2 + H) :=
    intervalIntegral.integral_mono_on hle_a (intervalIntegrable_const (μ := volume))
      ((hgc.add continuous_const).intervalIntegrable _ _) key
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hgc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, hH,
    intervalIntegral.integral_add (hgc.intervalIntegrable _ _) (hDc.intervalIntegrable _ _)] at avg
  simp only [smul_eq_mul] at avg
  have hθa : θ₀ - a = 2 * π := by rw [ha']; ring
  rw [hθa] at avg
  have shift : ∀ F : ℝ → ℝ, Function.Periodic F (2 * π) →
      ∫ t in a..θ₀, F t = ∫ t in (0 : ℝ)..2 * π, F t := by
    intro F hF
    have := hF.intervalIntegral_add_eq a 0
    rwa [ha, zero_add] at this
  rw [shift _ (fun θ => by simp only [hp θ]), shift _ (fun θ => by simp only [hdp θ])] at avg
  set G := ∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2
  set D := ∫ θ in (0 : ℝ)..2 * π, ‖deriv f θ‖ ^ 2
  have G0 : 0 ≤ G := intervalIntegral.integral_nonneg zero_lt_two_pi.le (fun _ _ => by positivity)
  have h1pi : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  have h1 : 2 * π * (‖f θ₀‖ ^ 2 - G - D) ≤ 2 * π * G := by nlinarith
  have := le_of_mul_le_mul_left h1 zero_lt_two_pi
  linarith

end PeriodicDerivNormInequality

open PeriodicDerivNormInequality in
theorem periodicMeanZeroL2DerivBoundAndSupBound_holds : PeriodicMeanZeroL2DerivBoundAndSupBound := by
  intro E _ _ _ f hf hp
  exact ⟨fun h0 => integral_norm_sq_le_deriv_of_mean_zero f hf hp h0, fun θ₀ => sq_norm_le_integral_sq_norm_add_integral_sq_norm_deriv f hf hp θ₀⟩

instance instFactPeriodicMeanZeroL2DerivBoundAndSupBound : Fact PeriodicMeanZeroL2DerivBoundAndSupBound := ⟨periodicMeanZeroL2DerivBoundAndSupBound_holds⟩

end MonopoleEquations
