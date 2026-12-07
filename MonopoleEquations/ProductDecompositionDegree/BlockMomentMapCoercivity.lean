import MonopoleEquations.ProductDecompositionDegree.MomentMapSubrepresentationBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace BlockMomentMapCoercivity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {π : Fin 3 → V →L[ℝ] V}

theorem increasingCutoff_mul_decreasingCutoff_cross_eq_zero (f : InterpolationProfile) (n : Fin 3 → ℝ) :
    (f.increasingCutoff (n 1) * f.decreasingCutoff (n 2)) * (f.increasingCutoff (n 2) * f.decreasingCutoff (n 1)) = 0 := by
  rcases (f.increasingCutoff_mem_unitInterval (n 1)).1.eq_or_lt with h | h
  · rw [← h]; ring
  · have hc : f.transitionPoint < n 1 := ((f.increasingCutoff_mem_unitInterval (n 1)).2.2.1).mp h
    rw [(f.decreasingCutoff_mem_unitInterval (n 1)).2.2.2 hc.le]; ring

theorem decreasingProfile_lt_half_of_halfLevelPoint_lt (f : InterpolationProfile) {x : ℝ} (hx : f.halfLevelPoint < x) : f.decreasingProfile x < 1 / 2 := by
  rcases le_or_gt f.transitionPoint x with h | h
  · rw [f.profile_eq_zero_of_le x h]; norm_num
  · have hA : StrictAntiOn f.decreasingProfile (Iic f.transitionPoint) := strictAntiOn_of_deriv_neg (convex_Iic _)
      f.contDiff_profiles.1.continuous.continuousOn (fun y hy => by rw [interior_Iic] at hy; exact f.deriv_profile_neg_of_lt y hy)
    have := hA (show f.halfLevelPoint ∈ Iic f.transitionPoint from le_of_lt f.thresholds_pos_lt.2.2.1) (show x ∈ Iic f.transitionPoint from h.le) hx
    rw [f.profile_values_at_thresholds.2] at this; exact this

theorem le_max_saturationPoint_of_cutoff_mul_le (f : InterpolationProfile) {n1 n2 C : ℝ} (hk : |f.decreasingProfile n1 + f.decreasingProfile n2 - 1| ≤ 1 / 2)
    (hs : f.increasingCutoff n1 * f.decreasingCutoff n2 * n1 ≤ C) : n1 ≤ max C f.saturationPoint := by
  rcases le_or_gt n1 f.saturationPoint with h | h
  · exact h.trans (le_max_right _ _)
  · have hp1 : f.decreasingProfile n1 = 0 := f.profile_eq_zero_of_le n1 (f.thresholds_pos_lt.2.2.2.le.trans h.le)
    have hp2 : 1 / 2 ≤ f.decreasingProfile n2 := by
      rw [hp1] at hk; have := (abs_le.mp hk).1; linarith
    have hn2 : n2 ≤ f.halfLevelPoint := by
      by_contra hc; have := decreasingProfile_lt_half_of_halfLevelPoint_lt f (not_le.mp hc); linarith
    have hb : f.decreasingCutoff n2 = 1 := (f.decreasingCutoff_mem_unitInterval n2).2.2.1 hn2
    have ha : f.increasingCutoff n1 = 1 := (f.increasingCutoff_mem_unitInterval n1).2.2.2 h.le
    rw [ha, hb, one_mul, one_mul] at hs
    exact hs.trans (le_max_left _ _)

theorem proj_zero_add_one_sum_sqrt_smul_of_coeff_two_eq_zero (hb : P.IrreducibleDecomposition 3 π) (c : Fin 3 → ℝ) (v : V) (hc : c 2 = 0) :
    (π 0 + π 1) (∑ i, √(c i) • π i v) = ∑ i, √(c i) • π i v := by
  simp only [Fin.sum_univ_three, hc, Real.sqrt_zero, zero_smul, add_zero,
    add_apply, map_add, map_smul, irreducibleDecomposition_apply_apply_eq_ite hb]
  simp

theorem proj_zero_add_two_sum_sqrt_smul_of_coeff_one_eq_zero (hb : P.IrreducibleDecomposition 3 π) (c : Fin 3 → ℝ) (v : V) (hc : c 1 = 0) :
    (π 0 + π 2) (∑ i, √(c i) • π i v) = ∑ i, √(c i) • π i v := by
  simp only [Fin.sum_univ_three, hc, Real.sqrt_zero, zero_smul, add_zero,
    add_apply, map_add, map_smul, irreducibleDecomposition_apply_apply_eq_ite hb]
  simp

def interpolationWeights (f : InterpolationProfile) (n : Fin 3 → ℝ) : Fin 3 → ℝ := ![1, f.increasingCutoff (n 1) * f.decreasingCutoff (n 2), f.increasingCutoff (n 2) * f.decreasingCutoff (n 1)]

theorem interpolationWeights_nonneg (f : InterpolationProfile) (n : Fin 3 → ℝ) (β : Fin 3) : 0 ≤ interpolationWeights f n β := by
  fin_cases β
  · show (0 : ℝ) ≤ 1; norm_num
  · exact mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1
  · exact mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1

theorem contDiff_interpolationWeights (f : InterpolationProfile) : ContDiff ℝ ∞ (interpolationWeights f) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun _ : Fin 3 → ℝ => (1 : ℝ)
    exact contDiff_const
  · show ContDiff ℝ ∞ fun n : Fin 3 → ℝ => f.increasingCutoff (n 1) * f.decreasingCutoff (n 2)
    exact (f.contDiff_profiles.2.1.comp (contDiff_apply ℝ ℝ 1)).mul (f.contDiff_profiles.2.2.comp (contDiff_apply ℝ ℝ 2))
  · show ContDiff ℝ ∞ fun n : Fin 3 → ℝ => f.increasingCutoff (n 2) * f.decreasingCutoff (n 1)
    exact (f.contDiff_profiles.2.1.comp (contDiff_apply ℝ ℝ 2)).mul (f.contDiff_profiles.2.2.comp (contDiff_apply ℝ ℝ 1))

theorem contDiff_decreasingProfile_add_sub_one (f : InterpolationProfile) : ContDiff ℝ ∞ (fun n : Fin 3 → ℝ => ![f.decreasingProfile (n 1) + f.decreasingProfile (n 2) - 1]) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  show ContDiff ℝ ∞ fun n : Fin 3 → ℝ => f.decreasingProfile (n 1) + f.decreasingProfile (n 2) - 1
  exact ((f.contDiff_profiles.1.comp (contDiff_apply ℝ ℝ 1)).add (f.contDiff_profiles.1.comp (contDiff_apply ℝ ℝ 2))).sub
    contDiff_const

theorem exists_pos_mul_inner_sq_le_norm_scaledMomentMap_sq [FiniteDimensional ℝ V] {s₁ s₂ : ℕ} {V₁ V₂ : Type} [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [FiniteDimensional ℝ V₂] {P₁ : QuaternionicRepresentation r s₁ V₁} {σ₁ : Fin s₁ → Fin s} {ι₁ : V₁ →L[ℝ] V}
    {ρ₁ : V →L[ℝ] V₁} {P₂ : QuaternionicRepresentation r s₂ V₂} {σ₂ : Fin s₂ → Fin s} {ι₂ : V₂ →L[ℝ] V} {ρ₂ : V →L[ℝ] V₂}
    (hJ : IsJointRepresentation P π P₁ σ₁ ι₁ ρ₁ P₂ σ₂ ι₂ ρ₂) (f : InterpolationProfile) :
    ∃ c > 0, ∀ (n : Fin 3 → ℝ) (v : V), c * ⟪(∑ β, interpolationWeights f n β • π β) v, v⟫ ^ 2 ≤
      ‖P.scaledMomentMap 1 ((∑ β, interpolationWeights f n β • π β) v) v‖ ^ 2 := by
  obtain ⟨hP, hP₁, hP₂⟩ := hJ.isQuaternionicUnitary
  have hb : P.IrreducibleDecomposition 3 π := hJ.irreducibleDecomposition
  obtain ⟨c₁, hc₁, hb₁⟩ := hJ.isProper.1.exists_pos_mul_norm_pow_four_le_weightedMomentMapNormSq (t := 1) (fun _ => one_pos)
  obtain ⟨c₂, hc₂, hb₂⟩ := hJ.isProper.2.exists_pos_mul_norm_pow_four_le_weightedMomentMapNormSq (t := 1) (fun _ => one_pos)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun n v => ?_⟩
  obtain ⟨e1, e2⟩ := scaledMomentMap_weighted_eq_sqrt_smul hP hb (interpolationWeights f n) (interpolationWeights_nonneg f n) v
  rw [e1, e2, sq_norm_scaledMomentMap_one]
  have hsq : 0 ≤ (‖∑ β, √(interpolationWeights f n β) • π β v‖ ^ 2) ^ 2 := by positivity
  have hprod : interpolationWeights f n 1 * interpolationWeights f n 2 = 0 := increasingCutoff_mul_decreasingCutoff_cross_eq_zero f n
  rcases mul_eq_zero.mp hprod with h0 | h0
  · have hu := (continuousLinearMap_apply_eq_of_eq hJ.second_incl_comp_proj_eq_block_sum _).trans (proj_zero_add_two_sum_sqrt_smul_of_coeff_one_eq_zero hb (interpolationWeights f n) v h0)
    calc _ ≤ c₂ * (‖∑ β, √(interpolationWeights f n β) • π β v‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hsq
      _ ≤ _ := mul_sq_sq_norm_le_weightedMomentMapNormSq_of_isSubrepresentation hP hP₂ hJ.isSubrepresentation_second hb₂ _ hu
  · have hu := (continuousLinearMap_apply_eq_of_eq hJ.first_incl_comp_proj_eq_block_sum _).trans (proj_zero_add_one_sum_sqrt_smul_of_coeff_two_eq_zero hb (interpolationWeights f n) v h0)
    calc _ ≤ c₁ * (‖∑ β, √(interpolationWeights f n β) • π β v‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hsq
      _ ≤ _ := mul_sq_sq_norm_le_weightedMomentMapNormSq_of_isSubrepresentation hP hP₁ hJ.isSubrepresentation_first hb₁ _ hu

theorem le_max_saturationPoint_of_weighted_sum_le (f : InterpolationProfile) (C : ℝ) : ∀ n : Fin 3 → ℝ, (∀ β, 0 ≤ n β) →
    (∀ j : Fin 1, |(![f.decreasingProfile (n 1) + f.decreasingProfile (n 2) - 1] : Fin 1 → ℝ) j| ≤ 1 / 2) →
    ∑ β, interpolationWeights f n β * n β ≤ C → ∀ β, n β ≤ max C f.saturationPoint := by
  intro n hn hk hs β
  have hk' : |f.decreasingProfile (n 1) + f.decreasingProfile (n 2) - 1| ≤ 1 / 2 := hk 0
  have hs' : 1 * n 0 + f.increasingCutoff (n 1) * f.decreasingCutoff (n 2) * n 1 + f.increasingCutoff (n 2) * f.decreasingCutoff (n 1) * n 2 ≤ C := by
    rw [Fin.sum_univ_three] at hs
    exact hs
  have t1 : 0 ≤ f.increasingCutoff (n 1) * f.decreasingCutoff (n 2) * n 1 :=
    mul_nonneg (mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1) (hn 1)
  have t2 : 0 ≤ f.increasingCutoff (n 2) * f.decreasingCutoff (n 1) * n 2 :=
    mul_nonneg (mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1) (hn 2)
  have t0 := hn 0
  fin_cases β
  · show n 0 ≤ max C f.saturationPoint
    exact (by linarith : n 0 ≤ C).trans (le_max_left _ _)
  · show n 1 ≤ max C f.saturationPoint
    exact le_max_saturationPoint_of_cutoff_mul_le f hk' (by linarith)
  · show n 2 ≤ max C f.saturationPoint
    refine le_max_saturationPoint_of_cutoff_mul_le f (n2 := n 1) ?_ (by linarith)
    rw [add_comm (f.decreasingProfile (n 2))]; exact hk'

end BlockMomentMapCoercivity
open BlockMomentMapCoercivity

theorem interpolationExtension_compatible : InterpolationExtensionCompatible := by
  intro r s s₁ s₂ V _ _ _ V₁ _ _ _ V₂ _ _ _ P π P₁ σ₁ ι₁ ρ₁ P₂ σ₂ ι₂ ρ₂ hJ f Ω hΩ
  exact ⟨hJ.irreducibleDecomposition, ⟨contDiff_interpolationWeights f, contDiff_decreasingProfile_add_sub_one f⟩, interpolationWeights_nonneg f, hΩ, exists_pos_mul_inner_sq_le_norm_scaledMomentMap_sq hJ f, fun C => ⟨max C f.saturationPoint, le_max_saturationPoint_of_weighted_sum_le f C⟩⟩

instance instFactInterpolationExtensionCompatible : Fact InterpolationExtensionCompatible := ⟨interpolationExtension_compatible⟩

end MonopoleEquations
