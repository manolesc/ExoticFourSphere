import MonopoleEquations.RadialAndCylinderGauges.SmoothExtensionOfBoundedLinearSystem
open scoped ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
namespace PuncturedDiscSmoothExtension
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma pow_mul_sum_choose_mul_le (n : ℕ) {x C₁ C : ℝ} (hx : 0 ≤ x) (hC₁ : 0 ≤ C₁) (a b : ℕ → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : ∀ i ≤ n, x * (x ^ i * a i) ≤ C₁) (hb : ∀ i ≤ n, x ^ (n - i) * b (n - i) ≤ C) :
    x ^ (n + 1) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C₁ * C := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hp : x ^ (n + 1) = x * x ^ i * x ^ (n - i) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hin, pow_succ, mul_comm]
  have e : x ^ (n + 1) * ((n.choose i : ℝ) * a i * b (n - i)) =
      (n.choose i : ℝ) * ((x * (x ^ i * a i)) * (x ^ (n - i) * b (n - i))) := by
    rw [hp]; ring
  rw [e, mul_assoc (n.choose i : ℝ) C₁ C]
  have hb' := hb0 (n - i)
  have hle := mul_le_mul (ha i hin) (hb i hin) (by positivity) hC₁
  exact mul_le_mul_of_nonneg_left hle (by positivity)

lemma iteratedFDerivNorm_eq_norm_iteratedFDerivWithin {δ : ℝ} (f : ℂ → A) (j : ℕ) {z : ℂ} (hz : z ∈ puncturedDisc δ) :
    iteratedFDerivNorm j f z = ‖iteratedFDerivWithin ℝ j f (puncturedDisc δ) z‖ := by
  rw [iteratedFDerivWithin_of_isOpen j (isOpen_puncturedDisc δ) hz]

lemma norm_iteratedFDerivWithin_succ_le_of_linear_deriv {δ : ℝ} (G : ℂ → A) (L₁ L₂ : ℂ → A →L[ℝ] A) (hG : ContDiffOn ℝ ∞ G (puncturedDisc δ))
    (hL₁ : ContDiffOn ℝ ∞ L₁ (puncturedDisc δ)) (hL₂ : ContDiffOn ℝ ∞ L₂ (puncturedDisc δ))
    (hE : ∀ z ∈ puncturedDisc δ, derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z)) (n : ℕ) {z : ℂ} (hz : z ∈ puncturedDisc δ) :
    ‖iteratedFDerivWithin ℝ (n + 1) G (puncturedDisc δ) z‖ ≤
      ‖reSmulRight A‖ * (‖ContinuousLinearMap.id ℝ (A →L[ℝ] A)‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i L₁ (puncturedDisc δ) z‖ * ‖iteratedFDerivWithin ℝ (n - i) G (puncturedDisc δ) z‖) +
      ‖imSmulRight A‖ * (‖ContinuousLinearMap.id ℝ (A →L[ℝ] A)‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i L₂ (puncturedDisc δ) z‖ * ‖iteratedFDerivWithin ℝ (n - i) G (puncturedDisc δ) z‖) := by
  set s := puncturedDisc δ
  have hs : UniqueDiffOn ℝ s := (isOpen_puncturedDisc δ).uniqueDiffOn
  set P₁ : ℂ → A := fun y => L₁ y (G y)
  set P₂ : ℂ → A := fun y => L₂ y (G y)
  have hGn := contDiffOn_infty.1 hG n
  have hL₁n := contDiffOn_infty.1 hL₁ n
  have hL₂n := contDiffOn_infty.1 hL₂ n
  have hP₁ : ContDiffOn ℝ n P₁ s := hL₁n.clm_apply hGn
  have hP₂ : ContDiffOn ℝ n P₂ s := hL₂n.clm_apply hGn
  have hcongr : Set.EqOn (fderivWithin ℝ G s) ((⇑(reSmulRight A) ∘ P₁) + (⇑(imSmulRight A) ∘ P₂)) s := by
    intro y hy
    rw [fderivWithin_of_isOpen (isOpen_puncturedDisc δ) hy, fderiv_eq_reSmulRight_add_imSmulRight, (hE y hy).1, (hE y hy).2]
    rfl
  rw [← norm_iteratedFDerivWithin_fderivWithin hs hz, iteratedFDerivWithin_congr hcongr hz,
    iteratedFDerivWithin_add_apply
      (((reSmulRight A).contDiff.comp_contDiffOn hP₁).contDiffWithinAt hz)
      (((imSmulRight A).contDiff.comp_contDiffOn hP₂).contDiffWithinAt hz) hs hz]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((reSmulRight A).norm_iteratedFDerivWithin_comp_left (hP₁.contDiffWithinAt hz) hs hz le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hb := (ContinuousLinearMap.id ℝ (A →L[ℝ] A)).norm_iteratedFDerivWithin_le_of_bilinear
      hL₁n hGn hs hz (n := n) le_rfl
    simpa only [ContinuousLinearMap.id_apply] using hb
  · refine ((imSmulRight A).norm_iteratedFDerivWithin_comp_left (hP₂.contDiffWithinAt hz) hs hz le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hb := (ContinuousLinearMap.id ℝ (A →L[ℝ] A)).norm_iteratedFDerivWithin_le_of_bilinear
      hL₂n hGn hs hz (n := n) le_rfl
    simpa only [ContinuousLinearMap.id_apply] using hb

lemma mem_puncturedDisc_two_mul {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ 0) (hzρ : ‖z‖ ≤ ρ) : z ∈ puncturedDisc (2 * ρ) :=
  (mem_puncturedDisc_iff _ _).2 ⟨by linarith, hz⟩

lemma exists_bound_norm_mul_pow_iteratedFDerivWithin {ρ : ℝ} (hρ : 0 < ρ) (L : ℂ → A →L[ℝ] A) (hT : ScaledDerivBigONearOrigin (-1) ρ L) (n : ℕ) :
    ∃ C ≥ 0, ∀ i ≤ n, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ →
      ‖z‖ * (‖z‖ ^ i * ‖iteratedFDerivWithin ℝ i L (puncturedDisc (2 * ρ)) z‖) ≤ C := by
  choose Cj hCj using hT.2
  refine ⟨∑ i ∈ Finset.range (n + 1), |Cj i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i hi z hz hzρ => ?_⟩
  have hx : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := hCj i z hz hzρ
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin L i (mem_puncturedDisc_two_mul hρ hz hzρ), Real.rpow_neg_one] at h1
  have hle : Cj i ≤ ∑ i ∈ Finset.range (n + 1), |Cj i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Cj i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  calc ‖z‖ * (‖z‖ ^ i * ‖iteratedFDerivWithin ℝ i L (puncturedDisc (2 * ρ)) z‖)
      ≤ ‖z‖ * (Cj i * ‖z‖⁻¹) := mul_le_mul_of_nonneg_left h1 hx.le
    _ = Cj i := by field_simp
    _ ≤ _ := hle

theorem scaledDerivBigONearOrigin_zero_of_linear_deriv [FiniteDimensional ℝ A] (ρ : ℝ) (G : ℂ → A) (L₁ L₂ : ℂ → A →L[ℝ] A) (hρ : 0 < ρ)
    (hG : ContDiffOn ℝ ∞ G (puncturedDisc (2 * ρ))) (hB : ∃ C, ∀ z ∈ puncturedDisc (2 * ρ), ‖G z‖ ≤ C)
    (hE : ∀ z ∈ puncturedDisc (2 * ρ), derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z))
    (h₁ : ScaledDerivBigONearOrigin (-1) ρ L₁) (h₂ : ScaledDerivBigONearOrigin (-1) ρ L₂) : ScaledDerivBigONearOrigin 0 ρ G := by
  obtain ⟨M, hM⟩ := hB
  have Q : ∀ n : ℕ, ∃ C ≥ 0, ∀ j ≤ n, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ →
      ‖z‖ ^ j * ‖iteratedFDerivWithin ℝ j G (puncturedDisc (2 * ρ)) z‖ ≤ C := by
    intro n
    induction n with
    | zero =>
      refine ⟨max M 0, le_max_right _ _, fun j hj z hz hzρ => ?_⟩
      rw [Nat.le_zero.1 hj, pow_zero, one_mul, norm_iteratedFDerivWithin_zero]
      exact (hM z (mem_puncturedDisc_two_mul hρ hz hzρ)).trans (le_max_left _ _)
    | succ n ih =>
      obtain ⟨C, hC0, hC⟩ := ih
      obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_norm_mul_pow_iteratedFDerivWithin hρ L₁ h₁ n
      obtain ⟨C₂, hC₂0, hC₂⟩ := exists_bound_norm_mul_pow_iteratedFDerivWithin hρ L₂ h₂ n
      set T₁ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C₁ * C
      set T₂ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C₂ * C
      set nI := ‖ContinuousLinearMap.id ℝ (A →L[ℝ] A)‖
      refine ⟨max C (‖reSmulRight A‖ * (nI * T₁) + ‖imSmulRight A‖ * (nI * T₂)), le_max_of_le_left hC0,
        fun j hj z hz hzρ => ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
      · exact (hC j (Nat.lt_succ_iff.1 hjn) z hz hzρ).trans (le_max_left _ _)
      have hj' : j = n + 1 := le_antisymm hj hjn
      subst hj'
      refine le_trans ?_ (le_max_right _ _)
      have hzs := mem_puncturedDisc_two_mul hρ hz hzρ
      have hx : 0 ≤ ‖z‖ := norm_nonneg z
      have hst := norm_iteratedFDerivWithin_succ_le_of_linear_deriv G L₁ L₂ hG h₁.1 h₂.1 hE n hzs
      have s₁ := pow_mul_sum_choose_mul_le n hx hC₁0 (fun i => ‖iteratedFDerivWithin ℝ i L₁ (puncturedDisc (2 * ρ)) z‖)
        (fun i => ‖iteratedFDerivWithin ℝ i G (puncturedDisc (2 * ρ)) z‖) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun i hi => hC₁ i hi z hz hzρ)
        (fun i _ => hC (n - i) (Nat.sub_le n i) z hz hzρ)
      have s₂ := pow_mul_sum_choose_mul_le n hx hC₂0 (fun i => ‖iteratedFDerivWithin ℝ i L₂ (puncturedDisc (2 * ρ)) z‖)
        (fun i => ‖iteratedFDerivWithin ℝ i G (puncturedDisc (2 * ρ)) z‖) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun i hi => hC₂ i hi z hz hzρ)
        (fun i _ => hC (n - i) (Nat.sub_le n i) z hz hzρ)
      have hp : 0 ≤ ‖z‖ ^ (n + 1) := by positivity
      calc ‖z‖ ^ (n + 1) * ‖iteratedFDerivWithin ℝ (n + 1) G (puncturedDisc (2 * ρ)) z‖
          ≤ ‖z‖ ^ (n + 1) * (‖reSmulRight A‖ * (nI * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i L₁ (puncturedDisc (2 * ρ)) z‖ *
                ‖iteratedFDerivWithin ℝ (n - i) G (puncturedDisc (2 * ρ)) z‖) +
            ‖imSmulRight A‖ * (nI * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i L₂ (puncturedDisc (2 * ρ)) z‖ *
                ‖iteratedFDerivWithin ℝ (n - i) G (puncturedDisc (2 * ρ)) z‖)) :=
            mul_le_mul_of_nonneg_left hst hp
        _ = ‖reSmulRight A‖ * (nI * (‖z‖ ^ (n + 1) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i L₁ (puncturedDisc (2 * ρ)) z‖ *
                ‖iteratedFDerivWithin ℝ (n - i) G (puncturedDisc (2 * ρ)) z‖)) +
            ‖imSmulRight A‖ * (nI * (‖z‖ ^ (n + 1) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i L₂ (puncturedDisc (2 * ρ)) z‖ *
                ‖iteratedFDerivWithin ℝ (n - i) G (puncturedDisc (2 * ρ)) z‖)) := by ring
        _ ≤ ‖reSmulRight A‖ * (nI * T₁) + ‖imSmulRight A‖ * (nI * T₂) := by
            gcongr
  refine ⟨hG, fun j => ?_⟩
  obtain ⟨C, _, hC⟩ := Q j
  refine ⟨C, fun z hz hzρ => ?_⟩
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin G j (mem_puncturedDisc_two_mul hρ hz hzρ), Real.rpow_zero, mul_one]
  exact hC j le_rfl z hz hzρ

end PuncturedDiscSmoothExtension
end MonopoleEquations
