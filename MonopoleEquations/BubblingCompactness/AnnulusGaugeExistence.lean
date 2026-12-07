import MonopoleEquations.BubblingCompactness.HalfAnnulusGaugeGluing
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugeGluing

theorem exists_gaugeTransform_le_of_fieldStrength_le [Fact HalfAnnulusGaugeExists] [Fact OscillationLeDerivBound] [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] (r s : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (A : GaugePotential r s) (δ : ℝ), δ ≤ ε →
      ContDiffOn ℝ ∞ A (annulus 0 (1 / 2) 2) →
      (∀ x ∈ annulus 0 (1 / 2) 2, ∀ i j, ‖fieldStrength Frame.flat A x i j‖ ≤ δ) →
      ∃ g, IsSmoothUnitaryOn g (annulus 0 (2 / 3) (3 / 2)) ∧
        ∀ x ∈ annulus 0 (2 / 3) (3 / 2), ‖gaugeTransform Frame.flat g A x‖ ≤ C * δ := by
  have hN := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  obtain ⟨C₀, hC₀, hHG⟩ := (Fact.out : HalfAnnulusGaugeExists) r s
  have hUO : IsOpen (upperHalfAnnulus ∩ lowerHalfAnnulus) := isOpen_upperHalfAnnulus.inter isOpen_lowerHalfAnnulus
  obtain ⟨CK, hCK, hCB⟩ := (Fact.out : OscillationLeDerivBound) (upperHalfAnnulus ∩ lowerHalfAnnulus) compactEquatorialBand hUO isCompact_compactEquatorialBand isPreconnected_compactEquatorialBand compactEquatorialBand_subset_inter
  obtain ⟨K₁, K₂, hK₁, hK₂, hgl⟩ := exists_gauge_annulus_of_halfAnnulus_gauges r s
  set Lt := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  have hLt : 0 ≤ Lt := norm_nonneg _
  set c1 := CK * (8 * Lt * C₀)
  have hc1 : 0 ≤ c1 := by positivity
  refine ⟨K₁ * 2 * C₀ + K₂ * c1 + 1, 1 / (4 * (c1 + 1)), by positivity, by positivity, ?_⟩
  intro A δ hδ hA hF
  set xs : RealFourSpace := EuclideanSpace.single 1 1
  have hxsS : xs ∈ equatorialBand := single_one_mem_equatorialBand
  have hxsO : xs ∈ upperHalfAnnulus ∩ lowerHalfAnnulus := equatorialBand_subset_inter hxsS
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hF xs (upperHalfAnnulus_subset_annulus hxsO.1) 0 0)
  obtain ⟨gp, hgpU, hgpB⟩ := hHG A δ 1 (Or.inl rfl) hA hF
  obtain ⟨gm0, hgmU, hgmB⟩ := hHG A δ (-1) (Or.inr rfl) hA hF
  have hgp : IsSmoothUnitaryOn gp upperHalfAnnulus := hgpU
  have hgm0 : IsSmoothUnitaryOn gm0 lowerHalfAnnulus := hgmU
  have hAO : ContDiffOn ℝ ∞ A (upperHalfAnnulus ∩ lowerHalfAnnulus) := hA.mono (inter_subset_left.trans upperHalfAnnulus_subset_annulus)
  obtain ⟨hH, hdH⟩ := isSmoothUnitaryOn_mul_star_and_norm_fderiv_le hUO A hAO gp gm0 (isSmoothUnitaryOn_mono hgp inter_subset_left)
    (isSmoothUnitaryOn_mono hgm0 inter_subset_right) (C₀ * δ) (fun x hx => hgpB x hx.1) (fun x hx => hgmB x hx.2)
  have hosc := hCB (GaugeAmbientAlgebra r s) (fun y => gp y * star (gm0 y)) (4 * (2 * Lt * (C₀ * δ)))
    (hH.contDiffOn.differentiableOn (by simp)) (fun x hx => opNorm_le_four_mul_of_basis _ (hdH x hx))
  set h0 := gp xs * star (gm0 xs)
  have hh0 : h0 ∈ unitary (GaugeAmbientAlgebra r s) := hH.mem_unitary xs hxsO
  let gm : RealFourSpace → GaugeAmbientAlgebra r s := fun y => h0 * gm0 y
  have hgm : IsSmoothUnitaryOn gm lowerHalfAnnulus :=
    ⟨contDiffOn_const.mul hgm0.contDiffOn, fun x hx => mul_mem hh0 (hgm0.mem_unitary x hx)⟩
  have hAm : ContDiffOn ℝ ∞ A lowerHalfAnnulus := hA.mono lowerHalfAnnulus_subset_annulus
  have GC := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat lowerHalfAnnulus A gm0 (flat_isSmoothOn isOpen_lowerHalfAnnulus) hAm hgm0
  have hc : IsSmoothUnitaryOn (fun _ : RealFourSpace => h0) lowerHalfAnnulus := ⟨contDiffOn_const, fun _ _ => hh0⟩
  have GCc := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat lowerHalfAnnulus A _ (flat_isSmoothOn isOpen_lowerHalfAnnulus) hAm hc
  have hgmB' : ∀ x ∈ lowerHalfAnnulus, ‖gaugeTransform Frame.flat gm A x‖ ≤ 2 * C₀ * δ := by
    intro x hx
    rw [← GC.2.2.2.1 _ hc hx, mul_assoc]
    refine norm_cotangentTensor_le_two_mul _ fun i => ?_
    have ec : (gaugeTransform Frame.flat (fun _ : RealFourSpace => h0) (gaugeTransform Frame.flat gm0 A) x) i =
        InfinitesimalGaugeAlgebra.adjointAction h0 (gaugeTransform Frame.flat gm0 A x i) -
          InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Frame.flat.directionalDeriv i (fun _ : RealFourSpace => h0) x * star h0) := rfl
    rw [ec, flat_directionalDeriv]
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul, map_zero, sub_zero]
    rw [GCc.2.2.2.2.2.1 x hx]
    exact (norm_cotangentTensor_apply_le _ i).trans (hgmB x hx)
  have hcl : ∀ x ∈ equatorialBand, ‖gp x * star (gm x) - 1‖ ≤ c1 * δ := by
    intro x hx
    have e : gp x * star (gm x) - 1 = (gp x * star (gm0 x) - h0) * star h0 := by
      simp only [gm, star_mul, sub_mul, Unitary.mul_star_self_of_mem hh0, mul_assoc]
    rw [e, ((hN.2.1 _ (Unitary.star_mem hh0)).2.2 _).2]
    refine (hosc x (equatorialBand_subset_compactEquatorialBand hx) xs (equatorialBand_subset_compactEquatorialBand hxsS)).trans (le_of_eq ?_)
    simp only [c1]; ring
  have hη : c1 * δ < 1 / 2 := by
    have h1 : c1 * δ ≤ c1 * (1 / (4 * (c1 + 1))) := mul_le_mul_of_nonneg_left hδ hc1
    have h2 : c1 * (1 / (4 * (c1 + 1))) < 1 / 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨g, hgU, hgB⟩ := hgl A gp gm (2 * C₀ * δ) (c1 * δ) hA hgp hgm (by positivity)
    (by positivity) hη (fun x hx => (hgpB x hx).trans (by nlinarith)) hgmB' hcl
  refine ⟨g, hgU, fun x hx => (hgB x hx).trans ?_⟩
  calc K₁ * (2 * C₀ * δ) + K₂ * (c1 * δ) = (K₁ * 2 * C₀ + K₂ * c1) * δ := by ring
    _ ≤ (K₁ * 2 * C₀ + K₂ * c1 + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0

end AnnulusGaugeGluing
end MonopoleEquations
