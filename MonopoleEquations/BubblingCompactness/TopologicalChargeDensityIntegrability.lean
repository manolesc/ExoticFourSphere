import MonopoleEquations.BubblingCompactness.FieldStrengthDerivativeDecay
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

variable {r s : ℕ}

theorem bracket_eq_neg_bracket (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem fieldStrength_apply_swap (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength Frame.flat A x j i = -fieldStrength Frame.flat A x i j := by
  simp [fieldStrength, flat_structureCoeff]
  rw [bracket_eq_neg_bracket]; abel

theorem contDiff_fieldStrength_flat (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fieldStrength Frame.flat A) :=
  (contDiff_piLp 2).2 fun i => (contDiff_piLp 2).2 fun j =>
    contDiffOn_univ.1 (contDiffOn_fieldStrength_flat isOpen_univ hA.contDiffOn i j)

theorem continuous_topologicalChargeDensity (f : GaugeFactor r s) : Continuous (topologicalChargeDensity f) := by
  unfold topologicalChargeDensity
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  split_ifs
  · have hP : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => selfDualComponents (InfinitesimalGaugeAlgebra r s) F a α := by
      have h := ((EuclideanSpace.proj α : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ).comp
        ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (selfDualComponents (InfinitesimalGaugeAlgebra r s)))).continuous
      exact h
    have hM : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) F a α := by
      have h := ((EuclideanSpace.proj α : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ).comp
        ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)))).continuous
      exact h
    exact (hP.pow 2).sub (hM.pow 2)
  · exact continuous_const

theorem factorInner_self_nonneg_and_le (f : GaugeFactor r s) (v : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f v v ∧ factorInner f v v ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine ⟨Finset.sum_nonneg fun α _ => ?_, Finset.sum_le_sum fun α _ => ?_⟩
  · split_ifs <;> nlinarith
  · rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith

theorem factorNormSq_nonneg_and_le (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w ∧ factorNormSq f w ≤ ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact ⟨Finset.sum_nonneg fun a _ => (factorInner_self_nonneg_and_le f (w a)).1,
    Finset.sum_le_sum fun a _ => (factorInner_self_nonneg_and_le f (w a)).2⟩

theorem norm_fieldStrength_flat_sq (A : GaugePotential r s) (x : RealFourSpace) : ‖fieldStrength Frame.flat A x‖ ^ 2 = flatFieldStrengthNormSq A x := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => PiLp.norm_sq_eq_of_L2 _ _

theorem abs_flatTopologicalChargeDensity_le [Fact TopologicalChargeDensityFormulas] (f : GaugeFactor r s) (A : GaugePotential r s) (x : RealFourSpace) :
    |flatTopologicalChargeDensity f A x| ≤ (‖selfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2 + ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2) * flatFieldStrengthNormSq A x := by
  have h := ((Fact.out (p := TopologicalChargeDensityFormulas)) f (fieldStrength Frame.flat A x) (fun i j => fieldStrength_apply_swap A x i j)).1
  rw [flatTopologicalChargeDensity, h, ← norm_fieldStrength_flat_sq]
  have h1 := factorNormSq_nonneg_and_le f (selfDualComponents _ (fieldStrength Frame.flat A x))
  have h2 := factorNormSq_nonneg_and_le f (antiSelfDualComponents _ (fieldStrength Frame.flat A x))
  have h3 : ‖selfDualComponents _ (fieldStrength Frame.flat A x)‖ ^ 2 ≤ ‖selfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2 * ‖fieldStrength Frame.flat A x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have h4 : ‖antiSelfDualComponents _ (fieldStrength Frame.flat A x)‖ ^ 2 ≤ ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2 * ‖fieldStrength Frame.flat A x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  rw [abs_le]; constructor <;> nlinarith

theorem integrable_flatFieldStrengthNormSq (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (C₀ : ℝ)
    (hC : ∀ i j y, ‖fieldStrength Frame.flat A y i j‖ ≤ C₀ / (1 + ‖y‖) ^ 4) : Integrable (flatFieldStrengthNormSq A) := by
  have hcont : Continuous (flatFieldStrengthNormSq A) := by
    have := (contDiff_fieldStrength_flat A hA).continuous.norm.pow 2
    refine this.congr fun x => ?_
    exact norm_fieldStrength_flat_sq A x
  have hg := (integrable_one_add_norm (E := RealFourSpace) (μ := volume) (r := 8)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul (16 * C₀ ^ 2)
  refine hg.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hd : 0 < 1 + ‖y‖ := by positivity
  have e : (1 + ‖y‖) ^ (-(8 : ℝ)) = 1 / (1 + ‖y‖) ^ 8 := by
    rw [Real.rpow_neg hd.le, one_div]; norm_cast
  have hb : ∀ i j, ‖fieldStrength Frame.flat A y i j‖ ^ 2 ≤ C₀ ^ 2 / (1 + ‖y‖) ^ 8 := fun i j => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hC i j y) 2
    rw [div_pow, ← pow_mul] at this; exact this
  have hs : flatFieldStrengthNormSq A y ≤ ∑ i : Fin 4, ∑ j : Fin 4, C₀ ^ 2 / (1 + ‖y‖) ^ 8 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
  have h0 : 0 ≤ flatFieldStrengthNormSq A y :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [Real.norm_of_nonneg h0, e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  calc flatFieldStrengthNormSq A y ≤ 4 * (4 * (C₀ ^ 2 / (1 + ‖y‖) ^ 8)) := by exact_mod_cast hs
    _ = 16 * C₀ ^ 2 * (1 / (1 + ‖y‖) ^ 8) := by ring

theorem integrable_flatTopologicalChargeDensity [Fact TopologicalChargeDensityFormulas] (f : GaugeFactor r s) (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A)
    (hi : Integrable (flatFieldStrengthNormSq A)) : Integrable (flatTopologicalChargeDensity f A) := by
  have hcont : Continuous (flatTopologicalChargeDensity f A) := (continuous_topologicalChargeDensity f).comp (contDiff_fieldStrength_flat A hA).continuous
  refine (hi.const_mul (‖selfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2 + ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]; exact abs_flatTopologicalChargeDensity_le f A y

end FieldStrengthDecayAtInfinity
end MonopoleEquations
