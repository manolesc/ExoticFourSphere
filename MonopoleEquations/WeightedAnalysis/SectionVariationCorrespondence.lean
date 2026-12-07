import MonopoleEquations.WeightedAnalysis.InverseWeightOperatorL2Bound
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

theorem sqrtTwiceCoupling_mul_invSqrtTwiceCoupling (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) : D.sqrtTwiceCoupling * D.invSqrtTwiceCoupling = 1 :=
  funext fun f => ((hM.2.2.2.2.2.2 D hD).2.2.2.2.1 f).2.1

theorem invWeightOperator_isInverse_of_mem (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    D.fieldNormalization s z ∘L invWeightOperator D s z = 1 ∧ invWeightOperator D s z ∘L D.fieldNormalization s z = 1 ∧ (D.fieldNormalization s z).inverse = invWeightOperator D s z := by
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -⟩ := hM.2.2.2.2.2.2 D hD
  exact invWeightOperator_isInverse_of_ne_zero D (sqrtTwiceCoupling_mul_invSqrtTwiceCoupling hM D hD) s z (hwa.pos s z hz).ne' (hwh.pos s z hz).ne' (hwf.pos s z hz).ne'

theorem contDiffOn_and_integrable_inverse_of_weightedVariation (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (v : ℂ → FieldSpace)
    (hv : WeightedVariation (D.weightParameter s) v) : ContDiffOn ℝ ∞ (fun z => (D.fieldNormalization s z).inverse (v z)) originComplement ∧
    Integrable (weightedNormIntegrand (-3) 0 fun z => (D.fieldNormalization s z).inverse (v z)) := by
  obtain ⟨C0, hC0⟩ := hv.exists_weightedBounds 0
  obtain ⟨C', hC'⟩ := exists_bound_weightedNormSq_invWeightOperator hJ hG hM D hD 0 (-3) 0 (Or.inr ⟨rfl, le_rfl⟩) (fun _ => C0)
  have hE : Set.EqOn (fun z => (D.fieldNormalization s z).inverse (v z)) (fun z => invWeightOperator D s z (v z)) originComplement := fun z hz => by
    show (D.fieldNormalization s z).inverse (v z) = _
    rw [(invWeightOperator_isInverse_of_mem hM D hD s hz).2.2]
  have := hC' s v _ hv.contDiffOn (fun j hj => by obtain rfl : j = 0 := by omega
                                                  exact hC0) hE
  exact ⟨this.1, this.2.1⟩

theorem exists_section_variation_eq_of_weightedBounds (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hM : WeightProperties) (fb : FieldComponentProperties) (hL : ScaledJetPointwiseBound) (D : CouplingPath) (hD : D.IsAdmissible)
    (σs : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (hs : IsStandardScale σs) (d : ℝ) (hd : 0 < d) (C : ℕ → ℝ) (k : ℕ) :
    ∃ C', ∀ s (v : ℂ → FieldSpace), ContDiffOn ℝ ∞ v originComplement → (∀ z ∈ originComplement, v z = fieldNegationSymmetry (v (-z))) →
      (∀ j, WeightedBounds (D.weightParameter s) d j (C j) v) → ∃ u : rapidEquivariantSubmodule fieldNegationSymmetry, (∀ z ∈ originComplement, D.variation s u.1 z = v z) ∧ σs.levelNorm k u ≤ C' := by
  classical
  obtain ⟨Cs, hCs0, hCs⟩ := hs.exists_inner_self_comparable_weightedNormSq k
  obtain ⟨C1, hC1⟩ := exists_bound_weightedNormSq_invWeightOperator hJ hG hM D hD k k d (Or.inl hd) C
  refine ⟨√(Cs * C1), fun s v hv he hB => ?_⟩
  set U : ℂ → FieldSpace := fun z => if z = 0 then 0 else invWeightOperator D s z (v z) with hUdef
  have hE : Set.EqOn U (fun z => invWeightOperator D s z (v z)) originComplement := fun z hz => if_neg hz
  have hk := hC1 s v U hv (fun j _ => hB j) hE
  have hUs : ContDiffOn ℝ ∞ U originComplement := hk.1
  have hR : IsRapidlyDecaying U := fun q => ⟨hUs, fun m => by
    obtain ⟨CL, hCL⟩ := (hL FieldSpace m).2 (-q)
    obtain ⟨C2, hC2⟩ := exists_bound_weightedNormSq_invWeightOperator hJ hG hM D hD (m + 4) (-q) d (Or.inl hd) C
    have h := hC2 s v U hv (fun j _ => hB j) hE
    refine ⟨CL * weightedNormSq (-q) (m + 4) U, fun z hz => ?_⟩
    have h1 := hCL U hUs h.2.1 z hz
    have hρ : 0 < slowWeight z := by linarith [(hG.2.2.1 z).2.2.1]
    calc scaledJetNormSq m U z = slowWeight z ^ (2 * q) * (slowWeight z ^ (2 * -q) * scaledJetNormSq m U z) := by
          rw [← mul_assoc, ← Real.rpow_add hρ, show 2 * q + 2 * -q = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ slowWeight z ^ (2 * q) * (CL * weightedNormSq (-q) (m + 4) U) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ.le _)
      _ = _ := by ring⟩
  have hU0 : U 0 = 0 := if_pos rfl
  have hUe : ∀ z, U z = fieldNegationSymmetry (U (-z)) := fun z => by
    by_cases hz : z = 0
    · subst hz; rw [neg_zero, hU0, map_zero]
    · have hz' : -z ≠ 0 := neg_ne_zero.2 hz
      rw [hE hz, hE hz']
      show invWeightOperator D s z (v z) = fieldNegationSymmetry (invWeightOperator D s (-z) (v (-z)))
      rw [he z hz]
      exact congrArg (fun L : FieldSpace →L[ℝ] FieldSpace => L (v (-z))) (fieldNormalization_equivariant fb hM D hD s z).2
  refine ⟨⟨U, hR, hU0, hUe⟩, fun z hz => ?_, ?_⟩
  · show D.fieldNormalization s z (U z) = v z
    rw [hE hz]
    exact congrArg (fun L : FieldSpace →L[ℝ] FieldSpace => L (v z)) (invWeightOperator_isInverse_of_mem hM D hD s hz).1
  · apply Real.sqrt_le_sqrt
    exact le_trans (hCs _).1 (mul_le_mul_of_nonneg_left hk.2.2 hCs0.le)
end WeightedFieldDecomposition
open WeightedFieldDecomposition

theorem sectionVariationCorrespondence_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaledJetPointwiseBound] : SectionVariationCorrespondence := by
  intro D hD 𝒮 hMod
  exact ⟨fun s u => weightedVariation_and_weightedConfiguration Fact.out Fact.out Fact.out Fact.out Fact.out D hD s u,
    fun d hd C k => exists_section_variation_eq_of_weightedBounds Fact.out Fact.out Fact.out Fact.out Fact.out D hD 𝒮.configScale hMod.configScale_isStandard d hd C k,
    fun s v hv => contDiffOn_and_integrable_inverse_of_weightedVariation Fact.out Fact.out Fact.out D hD s v hv⟩

instance instFactSectionVariationCorrespondence [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]
    [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaledJetPointwiseBound] : Fact SectionVariationCorrespondence :=
  ⟨sectionVariationCorrespondence_holds⟩
end MonopoleEquations
