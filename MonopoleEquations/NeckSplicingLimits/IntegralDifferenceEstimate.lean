import MonopoleEquations.NeckSplicingLimits.ConcentrationAffineRescale
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration

lemma abs_integral_mul_sub_le (C Bn : Set RealFourSpace) (hC : IsClosed C) (g f : RealFourSpace → ℝ) (hg : Continuous g)
    (Φ c0 m B η ε' : ℝ) (hgΦ : ∀ x, |g x| ≤ Φ) (hgo : ∀ x ∉ Bn, g x = 0)
    (hfC : IntegrableOn f C) (hfB : IntegrableOn f Bn) (hgc : ∀ x ∈ C, |g x - c0| ≤ ε')
    (h1 : |(∫ x in C, f x) - m| ≤ η) (h2 : (∫ x in C, |f x|) ≤ B)
    (h3 : (∫ x in Bn \ C, |f x|) ≤ η) (hε' : 0 ≤ ε') :
    |(∫ x, g x * f x) - m * c0| ≤ ε' * B + |c0| * η + Φ * η := by
  have hΦ : 0 ≤ Φ := le_trans (abs_nonneg _) (hgΦ 0)
  have hgm : AEStronglyMeasurable g volume := hg.aestronglyMeasurable
  have hiB : IntegrableOn (fun x => g x * f x) Bn :=
    Integrable.bdd_mul (c := Φ) hfB hgm.restrict (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hgΦ x)
  have hi : Integrable (fun x => g x * f x) :=
    hiB.integrable_of_forall_notMem_eq_zero fun x hx => by simp [hgo x hx]
  have hsplit := integral_add_compl hC.measurableSet hi
  have hout : (∫ x in Cᶜ, g x * f x) = ∫ x in Bn \ C, g x * f x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC.measurableSet.compl
      (fun x hx => hx.2) fun x hx => ?_
    have : x ∉ Bn := fun hB => hx.2 ⟨hB, hx.1⟩
    simp [hgo x this]
  have hb1 : |∫ x in Bn \ C, g x * f x| ≤ Φ * η := by
    have := norm_integral_le_of_norm_le (f := fun x => g x * f x)
      ((hfB.mono_set (show Bn \ C ⊆ Bn from fun x hx => hx.1)).norm.const_mul Φ)
      (Eventually.of_forall fun x => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hgΦ x) (abs_nonneg _))
    rw [Real.norm_eq_abs, integral_const_mul] at this
    simp only [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left h3 hΦ)
  have hiC : IntegrableOn (fun x => (g x - c0) * f x) C :=
    Integrable.bdd_mul (c := Φ + |c0|) hfC (hgm.sub aestronglyMeasurable_const).restrict
      (Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hgΦ x) le_rfl))
  have hin : (∫ x in C, g x * f x) = (∫ x in C, (g x - c0) * f x) + c0 * ∫ x in C, f x := by
    rw [← integral_const_mul, ← integral_add hiC (hfC.const_mul c0)]
    congr 1; ext x; ring
  have hb2 : |∫ x in C, (g x - c0) * f x| ≤ ε' * B := by
    have := norm_integral_le_of_norm_le (f := fun x => (g x - c0) * f x) (hfC.norm.const_mul ε')
      ((ae_restrict_mem hC.measurableSet).mono fun x hx => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hgc x hx) (abs_nonneg _))
    rw [Real.norm_eq_abs, integral_const_mul] at this
    simp only [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left h2 hε')
  have hb3 : |c0 * (∫ x in C, f x) - m * c0| ≤ |c0| * η := by
    rw [show c0 * (∫ x in C, f x) - m * c0 = c0 * ((∫ x in C, f x) - m) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  rw [← hsplit, hout, hin]
  calc |(∫ x in C, (g x - c0) * f x) + c0 * (∫ x in C, f x) + (∫ x in Bn \ C, g x * f x) - m * c0|
      = |(∫ x in C, (g x - c0) * f x) + (c0 * (∫ x in C, f x) - m * c0) +
          (∫ x in Bn \ C, g x * f x)| := by congr 1; ring
    _ ≤ |∫ x in C, (g x - c0) * f x| + |c0 * (∫ x in C, f x) - m * c0| +
          |∫ x in Bn \ C, g x * f x| := abs_add_three _ _ _
    _ ≤ _ := by linarith

end BubbleTreeConcentration
end MonopoleEquations
