import MonopoleEquations.ControlledCharts.UniformDominationNearDivisor
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem inner_complexSecondDeriv_logSumSqTwoForms_nonneg [Fact FaceSymmetryProperties] {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (w : RealFourSpace) : 0 ≤ ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) w, w⟫ := by
  obtain ⟨-, -, -, hpos⟩ := (Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth.2 u hu
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact (hpos.1.2 w hw).le

theorem exists_const_complexSecondDeriv_depth_le [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact LogSumSqExtendsAcrossDivisor]
    {c : ConstantChoice} (hL : TubeDepthPropertiesFor c) (hDB : DepthFunctionPropertiesFor c) (hC : CornerChartPropertiesFor c) (hT : TubeChartPropertiesFor c.parameters) (hs1 : 1 ≤ c.initialDepth) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ E, ∀ u ∈ genericLocus, ∀ v,
      |⟪complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ C₁ * ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ := by
  choose δ hδ Cd hCd using exists_uniform_dominates_depth_near_divisor hL hDB hC hT hs1
  set S : ℝ := max (2 * c.initialDepth + 3) (∑ D, |2 * Real.log (δ D)|) with hSdef
  have hsum0 : 0 ≤ ∑ D, |2 * Real.log (δ D)| := Finset.sum_nonneg fun D _ => abs_nonneg _
  have hS0 : 0 ≤ S := le_trans hsum0 (le_max_right _ _)
  have hSδ : ∀ D, -(2 * Real.log (δ D)) ≤ S := fun D => by
    have h1 := neg_le_abs (2 * Real.log (δ D))
    have h2 : |2 * Real.log (δ D)| ≤ ∑ D, |2 * Real.log (δ D)| :=
      Finset.single_le_sum (f := fun D => |2 * Real.log (δ D)|) (fun D _ => abs_nonneg _) (Finset.mem_univ D)
    have h3 : ∑ D, |2 * Real.log (δ D)| ≤ S := le_max_right _ _
    linarith
  have hS1 : 2 * c.initialDepth + 3 ≤ S := le_max_left _ _
  obtain ⟨Ck, hCk⟩ := exists_dominates_depth_of_depth_le hL S
  have hCd0 : 0 ≤ ∑ D, |Cd D| := Finset.sum_nonneg fun D _ => abs_nonneg _
  refine ⟨|Ck| + ∑ D, |Cd D|, by positivity, fun E u hu v => ?_⟩
  have hdom : Dominates (|Ck| + ∑ D, |Cd D|) (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) := by
    by_cases hall : ∀ D, c.depth D u ≤ S
    · exact (hCk u hu hall E).mono (by linarith [le_abs_self Ck])
    · push Not at hall
      obtain ⟨D, hD⟩ := hall
      obtain ⟨p, hp, rfl⟩ := ((hL D).1 u hu).2.2.1 (by linarith)
      have hraw := ((hL D).2.1 p hp).1
      have hpδ : ‖p.1‖ < δ D := norm_fst_lt_of_lt_tubeLogWeight hs1 hp.1 (hδ D) (hSδ D) hS0 (by rw [← hraw]; exact hD)
      by_cases hj : ∃ j, c.initialDepth + 1 < endDepth D j p.2
      · obtain ⟨j, hj⟩ := hj
        exact dominates_of_inner_eq_zero (by positivity) (inner_complexSecondDeriv_logSumSqTwoForms_nonneg hu) (inner_complexSecondDeriv_depth_tubeChart_eq_zero hL hDB hC hp hj E)
      · push Not at hj
        have h2 : |Cd D| ≤ ∑ D, |Cd D| :=
          Finset.single_le_sum (f := fun D => |Cd D|) (fun D _ => abs_nonneg _) (Finset.mem_univ D)
        exact (hCd D p hp hj hpδ E).mono (by linarith [le_abs_self (Cd D), abs_nonneg Ck])
  exact (hdom v).2

end MonopoleEquations.DepthFunctionDomination

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.DepthFunctionDomination

theorem complexSecondDerivDepthLeLogSumSq [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact LogSumSqExtendsAcrossDivisor]
    [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact CornerChartProperties] [Fact TubeChartProperties] : ComplexSecondDerivDepthLeLogSumSq := by
  have hLa : ∀ᶠ c in constantChoiceFilter, TubeDepthPropertiesFor c := (Fact.out : TubeDepthProperties)
  have hDa : ∀ᶠ c in constantChoiceFilter, DepthFunctionPropertiesFor c := (Fact.out : DepthFunctionProperties)
  have hCa : ∀ᶠ c in constantChoiceFilter, CornerChartPropertiesFor c := (Fact.out : CornerChartProperties)
  have hT : ∀ᶠ k in smallRadiusThenLargeLength, TubeChartPropertiesFor k := (Fact.out : TubeChartProperties)
  have h1 := (hLa.and hDa).and hCa
  rw [eventually_constantChoiceFilter_iff] at h1
  unfold ComplexSecondDerivDepthLeLogSumSq
  filter_upwards [h1, hT] with k hk hTk
  filter_upwards [hk, eventually_ge_atTop 1] with s1 hs hs1
  obtain ⟨A, hA⟩ := hs.exists
  obtain ⟨r, hr⟩ := hA.exists
  obtain ⟨S2, hS2⟩ := hr.exists
  obtain ⟨r1, hr1⟩ := hS2.exists
  obtain ⟨s3, hs3⟩ := hr1.exists
  obtain ⟨C₁, hC₁, hmain⟩ := exists_const_complexSecondDeriv_depth_le (c := ⟨k, s1, A, r, S2, r1, s3⟩) hs3.1.1 hs3.1.2 hs3.2 hTk hs1
  refine ⟨C₁, hC₁, fun c hk' hs' E u hu v => ?_⟩
  rw [depth_congr (c := c) (c' := ⟨k, s1, A, r, S2, r1, s3⟩) hk' hs']
  exact hmain E u hu v

instance instFactComplexSecondDerivDepthLeLogSumSq
    [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact LogSumSqExtendsAcrossDivisor]
    [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact CornerChartProperties] [Fact TubeChartProperties] : Fact ComplexSecondDerivDepthLeLogSumSq := ⟨complexSecondDerivDepthLeLogSumSq⟩

end MonopoleEquations.BubbleGluing
