import MonopoleEquations.BubblingCompactness.CutoffGaugeInterpolation
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugeGluing

theorem exists_gauge_annulus_of_halfAnnulus_gauges [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] (r s : ℕ) : ∃ K₁ K₂ : ℝ, 1 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ (A : GaugePotential r s) (gp gm : RealFourSpace → GaugeAmbientAlgebra r s) (B η : ℝ), ContDiffOn ℝ ∞ A (annulus 0 (1 / 2) 2) →
    IsSmoothUnitaryOn gp upperHalfAnnulus → IsSmoothUnitaryOn gm lowerHalfAnnulus → 0 ≤ B → 0 ≤ η → η < 1 / 2 →
    (∀ x ∈ upperHalfAnnulus, ‖gaugeTransform Frame.flat gp A x‖ ≤ B) → (∀ x ∈ lowerHalfAnnulus, ‖gaugeTransform Frame.flat gm A x‖ ≤ B) →
    (∀ x ∈ equatorialBand, ‖gp x * star (gm x) - 1‖ ≤ η) →
    ∃ g, IsSmoothUnitaryOn g (annulus 0 (2 / 3) (3 / 2)) ∧
      ∀ x ∈ annulus 0 (2 / 3) (3 / 2), ‖gaugeTransform Frame.flat g A x‖ ≤ K₁ * B + K₂ * η := by
  have hN := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  obtain ⟨Cn0, hCn0⟩ := hN.2.2.2.2.2.2 1
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_fderiv_firstCoordCutoff
  set Lt := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  set Lo := ‖(InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖
  set Cn := max Cn0 0
  have hCn : ∀ a ∈ GaugeAmbientAlgebra.unitaryThickening r s (1 / 2), ‖iteratedFDeriv ℝ 1 GaugeAmbientAlgebra.factorwiseNormalize a‖ ≤ Cn :=
    fun a ha => (hCn0 a ha).trans (le_max_left _ _)
  have hLt : 0 ≤ Lt := norm_nonneg _
  have hLo : 0 ≤ Lo := norm_nonneg _
  have hCn' : 0 ≤ Cn := le_max_right _ _
  have hK : 0 ≤ Lo * Cn * Lt := mul_nonneg (mul_nonneg hLo hCn') hLt
  refine ⟨2 + 4 * Lo * Cn * Lt, 2 * Lo * Cn * Cφ, by nlinarith, by positivity, ?_⟩
  intro A gp gm B η hA hp hm hB hη hη2 hbp hbm hcl
  obtain ⟨hu, hbS⟩ := norm_gaugeTransform_cutoffInterpolation_le A gp gm B η Cn Cφ hA hp hm hB hη2 hbp hbm hcl hCn hCφ
  let g : RealFourSpace → GaugeAmbientAlgebra r s := fun y => GaugeAmbientAlgebra.factorwiseNormalize (firstCoordCutoff y • gp y + (1 - firstCoordCutoff y) • gm y)
  let Rp : Set RealFourSpace := annulus 0 (2 / 3) (3 / 2) ∩ {x | 1 / 8 < x 0}
  let Rm : Set RealFourSpace := annulus 0 (2 / 3) (3 / 2) ∩ {x | x 0 < -1 / 8}
  have hRpo : IsOpen Rp := (isOpen_annulus _ _ _).inter (isOpen_lt continuous_const continuous_apply_zero)
  have hRmo : IsOpen Rm := (isOpen_annulus _ _ _).inter (isOpen_lt continuous_apply_zero continuous_const)
  have hann : annulus (0 : RealFourSpace) (2 / 3) (3 / 2) ⊆ annulus 0 (1 / 2) 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_annulus_zero_iff.1 hx; exact mem_annulus_zero_iff.2 ⟨by linarith, by linarith⟩
  have hRp : Rp ⊆ upperHalfAnnulus := fun x hx => ⟨hann hx.1, by
    have h : 1 / 8 < x 0 := hx.2
    show -‖x‖ / 2 < 1 * x 0
    nlinarith [norm_nonneg x]⟩
  have hRm : Rm ⊆ lowerHalfAnnulus := fun x hx => ⟨hann hx.1, by
    have h : x 0 < -1 / 8 := hx.2
    show -‖x‖ / 2 < -1 * x 0
    nlinarith [norm_nonneg x]⟩
  have hbandSub : equatorialBand ⊆ lowerHalfAnnulus := equatorialBand_subset_inter.trans inter_subset_right
  have hgp : EqOn g gp Rp := fun x hx => by
    have h : 1 / 8 < x 0 := hx.2
    simp only [g, firstCoordCutoff_eq_one_of_le h.le, one_smul, sub_self, zero_smul, add_zero]
    exact (hN.2.1 _ (hp.mem_unitary x (hRp hx))).2.1
  have hgm : EqOn g gm Rm := fun x hx => by
    have h : x 0 < -1 / 8 := hx.2
    simp only [g, firstCoordCutoff_eq_zero_of_le h.le, zero_smul, sub_zero, one_smul, zero_add]
    exact (hN.2.1 _ (hm.mem_unitary x (hRm hx))).2.1
  have hgS : EqOn g (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y) * gm y) equatorialBand := fun x hx => by
    have hmx := hm.mem_unitary x (hbandSub hx)
    have hHm : gp x * star (gm x) * gm x = gp x := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem hmx, mul_one]
    have e : firstCoordCutoff x • gp x + (1 - firstCoordCutoff x) • gm x = 1 * cutoffInterpolation gp gm x * gm x := by
      simp only [cutoffInterpolation, one_mul]
      rw [add_mul, smul_mul_assoc, sub_mul, hHm, one_mul, smul_sub, sub_smul, one_smul]
      abel
    have e2 := hN.2.2.2.2.2.1 1 (one_mem _) (gm x) hmx (cutoffInterpolation gp gm x)
    simp only [g]
    rw [e, e2, one_mul]
  have cover : ∀ x ∈ annulus (0 : RealFourSpace) (2 / 3) (3 / 2), x ∈ Rp ∨ x ∈ Rm ∨ x ∈ equatorialBand := by
    intro x hx
    by_cases h1 : 1 / 8 < x 0
    · exact Or.inl ⟨hx, h1⟩
    by_cases h2 : x 0 < -1 / 8
    · exact Or.inr (Or.inl ⟨hx, h2⟩)
    refine Or.inr (Or.inr ⟨hx, ?_⟩)
    show |x 0| < 1 / 5
    rw [abs_lt]; constructor <;> linarith
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    rcases cover x hx with h | h | h
    · exact ⟨Rp, hRpo, h, (hp.contDiffOn.mono (inter_subset_right.trans hRp)).congr
        fun y hy => hgp hy.2⟩
    · exact ⟨Rm, hRmo, h, (hm.contDiffOn.mono (inter_subset_right.trans hRm)).congr
        fun y hy => hgm hy.2⟩
    · exact ⟨equatorialBand, isOpen_equatorialBand, h, ((hu.contDiffOn.mul (hm.contDiffOn.mono hbandSub)).mono
        inter_subset_right).congr fun y hy => hgS hy.2⟩
  · intro x hx
    rcases cover x hx with h | h | h
    · rw [hgp h]; exact hp.mem_unitary x (hRp h)
    · rw [hgm h]; exact hm.mem_unitary x (hRm h)
    · rw [hgS h]; exact mul_mem (hu.mem_unitary x h) (hm.mem_unitary x (hbandSub h))
  · intro x hx
    have hKη : 0 ≤ 2 * Lo * Cn * Cφ * η := by positivity
    rcases cover x hx with h | h | h
    · rw [gaugeTransform_congr hRpo hgp A h]
      exact (hbp x (hRp h)).trans (by nlinarith)
    · rw [gaugeTransform_congr hRmo hgm A h]
      exact (hbm x (hRm h)).trans (by nlinarith)
    · rw [gaugeTransform_congr isOpen_equatorialBand hgS A h]
      exact (hbS x h).trans (le_of_eq (by ring))

end AnnulusGaugeGluing
end MonopoleEquations
