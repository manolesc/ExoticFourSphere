import MonopoleEquations.NeckSplicingLimits.AffineRescaleChangeOfVariables

open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeMeasureConvergence

lemma abs_integral_mul_sub_sum_le {J : Type} (C : Finset J) (a : J → RealFourSpace) (S : J → Set RealFourSpace) (φ G g₀ : RealFourSpace → ℝ) (M : J → ℝ)
    (Φ τ B τ3 τ5 : ℝ) (hτ : 0 ≤ τ) (hφb : ∀ y, |φ y| ≤ Φ)
    (hmeasS : ∀ c ∈ C, MeasurableSet (S c)) (hSd : Set.Pairwise (↑C) (fun c d => Disjoint (S c) (S d)))
    (hG : Integrable (fun y => φ y * G y)) (hg₀ : Integrable (fun y => φ y * g₀ y))
    (hGS : ∀ c ∈ C, IntegrableOn G (S c))
    (h1 : ∀ c ∈ C, ∀ y ∈ S c, |φ y - φ (a c)| ≤ τ)
    (h2 : ∀ c ∈ C, |(∫ y in S c, G y) - M c| ≤ τ)
    (h3 : ∀ c ∈ C, (∫ y in S c, |G y|) ≤ B)
    (h4 : |∫ y in (⋃ c ∈ C, S c)ᶜ, (φ y * G y - φ y * g₀ y)| ≤ τ3)
    (h5 : ∀ c ∈ C, |∫ y in S c, φ y * g₀ y| ≤ τ5) :
    |(∫ y, φ y * G y) - ((∫ y, φ y * g₀ y) + ∑ c ∈ C, M c * φ (a c))| ≤
      C.card * (τ * B + Φ * τ + τ5) + τ3 := by
  set V := ⋃ c ∈ C, S c with hVdef
  have hV : MeasurableSet V := Finset.measurableSet_biUnion C hmeasS
  have e1 := integral_add_compl hV hG
  have e2 := integral_add_compl hV hg₀
  have e3 : ∫ y in V, φ y * G y = ∑ c ∈ C, ∫ y in S c, φ y * G y :=
    integral_biUnion_finset C hmeasS hSd (fun c _ => hG.integrableOn)
  have e4 : ∫ y in V, φ y * g₀ y = ∑ c ∈ C, ∫ y in S c, φ y * g₀ y :=
    integral_biUnion_finset C hmeasS hSd (fun c _ => hg₀.integrableOn)
  have e5 : ∫ y in Vᶜ, (φ y * G y - φ y * g₀ y) = (∫ y in Vᶜ, φ y * G y) - ∫ y in Vᶜ, φ y * g₀ y :=
    integral_sub hG.integrableOn hg₀.integrableOn
  have key : ∀ c ∈ C, |(∫ y in S c, φ y * G y) - M c * φ (a c)| ≤ τ * B + Φ * τ := by
    intro c hc
    have i1 : IntegrableOn (fun y => φ y * G y - φ (a c) * G y) (S c) :=
      hG.integrableOn.sub ((hGS c hc).const_mul _)
    have i2 : IntegrableOn (fun y => φ (a c) * G y) (S c) := (hGS c hc).const_mul _
    have q1 : ∫ y in S c, φ y * G y =
        (∫ y in S c, (φ y * G y - φ (a c) * G y)) + φ (a c) * ∫ y in S c, G y := by
      rw [← integral_const_mul, ← integral_add i1 i2]
      congr 1; ext y; ring
    have q2 : |∫ y in S c, (φ y * G y - φ (a c) * G y)| ≤ τ * B := by
      have := norm_integral_le_of_norm_le (f := fun y => φ y * G y - φ (a c) * G y) (g := fun y => τ * |G y|) ((hGS c hc).abs.const_mul τ)
        ((ae_restrict_iff' (hmeasS c hc)).2 (Eventually.of_forall fun y hy => by
          rw [Real.norm_eq_abs, show φ y * G y - φ (a c) * G y = (φ y - φ (a c)) * G y by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right (h1 c hc y hy) (abs_nonneg _)))
      rw [Real.norm_eq_abs, integral_const_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (h3 c hc) hτ)
    have q3 : |φ (a c) * (∫ y in S c, G y) - M c * φ (a c)| ≤ Φ * τ := by
      rw [show φ (a c) * (∫ y in S c, G y) - M c * φ (a c) = φ (a c) * ((∫ y in S c, G y) - M c) by ring,
        abs_mul]
      exact mul_le_mul (hφb _) (h2 c hc) (abs_nonneg _) ((abs_nonneg _).trans (hφb (a c)))
    rw [q1]
    calc _ = |(∫ y in S c, (φ y * G y - φ (a c) * G y)) + (φ (a c) * (∫ y in S c, G y) - M c * φ (a c))| := by
          rw [add_sub_assoc]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add q2 q3)
  have s1 : |∑ c ∈ C, ((∫ y in S c, φ y * G y) - M c * φ (a c))| ≤ C.card * (τ * B + Φ * τ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul C _ _ key
    rwa [nsmul_eq_mul] at this
  have s2 : |∑ c ∈ C, ∫ y in S c, φ y * g₀ y| ≤ C.card * τ5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul C _ _ h5
    rwa [nsmul_eq_mul] at this
  have eq : (∫ y, φ y * G y) - ((∫ y, φ y * g₀ y) + ∑ c ∈ C, M c * φ (a c)) =
      (∑ c ∈ C, ((∫ y in S c, φ y * G y) - M c * φ (a c))) - (∑ c ∈ C, ∫ y in S c, φ y * g₀ y) +
        ∫ y in Vᶜ, (φ y * G y - φ y * g₀ y) := by
    rw [← e1, ← e2, e3, e4, e5, Finset.sum_sub_distrib]; ring
  rw [eq]
  have := abs_le.1 s1; have := abs_le.1 s2; have := abs_le.1 h4
  rw [abs_le]; constructor <;> nlinarith

end BubbleTreeMeasureConvergence
end MonopoleEquations
