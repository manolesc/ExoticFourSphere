import MonopoleEquations.WeightedAnalysis.MollifierCommutator
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
open WeightedMollification

theorem standardScaleExistsMollifiers [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact StandardScaleOperatorBounds]
    [Fact FlatConvolutionProperties] [Fact ExistsAdmissibleThickening] [Fact MollifierWeightedBound] [Fact MollifierCommutatorSmall] : StandardScaleExistsMollifiers := by
  intro W _ _ _ σ s hs W' _ _ _ σ' s' hs' P γ B hP hB
  choose ε η hε hη h1 h2 h3 using exists_isAdmissibleRadius_commutator_le hB
  have hbd := ((Fact.out : StandardScaleOperatorBounds) W σ s hs W' σ' s' hs').2.2.2.2.2.1 P γ B hP hB
  have c0 := isSmoothSupportedIn_tsupport_cutoff
  have hK := tsupport_cutoff_subset_puncturedPlane
  have ec : ∀ n z, exhaustionCutoff n (-z) = exhaustionCutoff n z := fun n z => (((Fact.out : CutoffProperties).1 n).2.2.2 z).2.2.1
  have el : ∀ z, lengthScale (-z) = lengthScale z := fun z => ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.1
  have er : ∀ z, slowWeight (-z) = slowWeight z := fun z => ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.1
  have c1 : ∀ n, IsSmoothSupportedIn _ fun z => exhaustionCutoff n z * (slowWeight z * lengthScale z) := fun n => isSmoothSupportedIn_mul (c0 n) (hK n) isWeight_slowWeight_mul_lengthScale.contDiffOn
  have c2 : ∀ n, IsSmoothSupportedIn _ fun z => exhaustionCutoff n z * (slowWeight z * lengthScale z)⁻¹ := fun n =>
    isSmoothSupportedIn_mul (c0 n) (hK n) (isWeight_slowWeight_mul_lengthScale.contDiffOn.inv fun z hz => (isWeight_slowWeight_mul_lengthScale.pos z hz).ne')
  choose J hJ using fun n => exists_isWeightedMollifier σ (hε n).1 (hK n) (c0 n) (c0 n) (ec n) (ec n)
  choose Js hJs using fun n => exists_isWeightedMollifier σ (hε n).1 (hK n) (isSmoothSupportedIn_mul (c0 n) (hK n) contDiffOn_lengthScale_sq)
    (isSmoothSupportedIn_mul (c0 n) (hK n) contDiffOn_inv_lengthScale_sq) (fun z => by rw [ec, el]) (fun z => by rw [ec, el])
  choose J' hJ' using fun n => exists_isWeightedMollifier σ' (hε n).1 (hK n) (c1 n) (c2 n) (fun z => by rw [ec, el, er])
    (fun z => by rw [ec, el, er])
  choose Js' hJs' using fun n => exists_isWeightedMollifier σ' (hε n).1 (hK n) (isSmoothSupportedIn_mul (c2 n) (hK n) contDiffOn_lengthScale_sq)
    (isSmoothSupportedIn_mul (c1 n) (hK n) contDiffOn_inv_lengthScale_sq) (fun z => by rw [ec, el, er]) (fun z => by rw [ec, el, er])
  have s1 := fun n => isBoundedLinear_zero_of_isWeightedMollifier hs (hε n).1 (hK n) (c0 n) (c0 n) (hJ n)
  have s2 := fun n => isBoundedLinear_zero_of_isWeightedMollifier hs' (hε n).1 (hK n) (c1 n) (c2 n) (hJ' n)
  refine ⟨J, Js, J', Js', fun n => inner_zero_apply_eq_of_isWeightedMollifier_adjoint hs (hε n).1 (hK n) (c0 n) (c0 n) (hJ n) (hJs n),
    fun n => inner_zero_apply_eq_of_isWeightedMollifier_adjoint hs' (hε n).1 (hK n) (c1 n) (c2 n) (hJ' n) (hJs' n), s1, s2,
    exists_uniform_levelNorm_le_of_isWeightedMollifier hs hε (Fact.out : WeightClassProperties).1 fun n => by simpa using hJ n, exists_uniform_levelNorm_le_of_isWeightedMollifier hs' hε isWeight_slowWeight_mul_lengthScale hJ',
    tendsto_levelNorm_zero_sub_of_isWeightedMollifier hs (fun n => (hε n).1) hη h1 h2 hJ, fun k => ?_⟩
  refine exists_forall_le_const_mul_of_lt_of_ge (fun n u => s'.levelNorm k (P (J n u) - J' n (P u))) (s.levelNorm k) (fun _ => Real.sqrt_nonneg _) k
    (fun n hn => ?_) ?_
  · obtain ⟨C1, a1⟩ := hbd k
    obtain ⟨C2, a2⟩ := s1 n (k + 1)
    obtain ⟨C3, a3⟩ := s2 n k
    obtain ⟨C4, a4⟩ := hbd 0
    have ab : ∀ {C x y : ℝ}, 0 ≤ x → x ≤ y → C * x ≤ |C| * y := fun {C x y} hx h =>
      (mul_le_mul_of_nonneg_right (le_abs_self C) hx).trans (mul_le_mul_of_nonneg_left h (abs_nonneg C))
    refine ⟨|C1| * |C2| + |C3| * |C4|, fun u => (levelNorm_sub_le _ _ _ _).trans ?_⟩
    have b1 := (a1 (J n u)).trans (ab (Real.sqrt_nonneg _) ((a2 u).trans
      (ab (Real.sqrt_nonneg _) (levelNorm_mono s (Nat.zero_le k) u))))
    have b2 := (a3 (P u)).trans (ab (Real.sqrt_nonneg _) ((a4 u).trans
      (ab (Real.sqrt_nonneg _) (levelNorm_mono s (show 0 + 1 ≤ k by omega) u))))
    linarith
  · obtain ⟨C, hC⟩ := weightedNormSq_commutator_mollifier_le hP hB k k
    obtain ⟨D, hD⟩ := levelNorm_le_of_weightedNormSq_le hs hs' k k C
    exact ⟨D, fun n hn u => hD u _ (hC n _ (hε n) _ _ (hJ n) (hJ' n) (h3 n k hn) u)⟩

instance instFactStandardMollifier
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact StandardScaleOperatorBounds]
    [Fact FlatConvolutionProperties] [Fact ExistsAdmissibleThickening] [Fact MollifierWeightedBound] [Fact MollifierCommutatorSmall] : Fact StandardScaleExistsMollifiers := ⟨standardScaleExistsMollifiers⟩
end MonopoleEquations
