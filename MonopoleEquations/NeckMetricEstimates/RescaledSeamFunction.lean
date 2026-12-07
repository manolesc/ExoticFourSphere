import MonopoleEquations.NeckMetricEstimates.PositiveChartWithParameter
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

variable {κ A CB r Ks : ℝ}

def ChartWithSeamFunction (κ A CB r Ks : ℝ) : Type := {q : AdmissibleChart κ A CB r × (ℝ → ℝ) // ContDiff ℝ ∞ q.2 ∧
  ∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j → j ≤ 15 → |iteratedDeriv j (fun t => q.2 (q.1.1.centerHeight * t)) t| ≤ Ks}

def normalizedHeightRatio (I : ScaledChart) : RealFourSpace → ℝ := fun ξ => Real.exp (I.bubblingData.logScales I.exponent 0 (I.chartMap ξ) - I.bubblingData.logScales I.exponent 0 I.center)
def rescaledSeamFunction (q : ChartWithSeamFunction κ A CB r Ks) : ℝ → ℝ := fun t => q.1.2 (q.1.1.1.centerHeight * t)
def seamFunctionComp (q : ChartWithSeamFunction κ A CB r Ks) : RealFourSpace → ℝ := fun ξ => rescaledSeamFunction q (normalizedHeightRatio q.1.1.1 ξ)

theorem contDiff_rescaledSeamFunction (q : ChartWithSeamFunction κ A CB r Ks) : ContDiff ℝ ∞ (rescaledSeamFunction q) :=
  q.2.1.comp (contDiff_const.mul contDiff_id)

theorem hasUniformDerivBounds_fderiv_seamFunctionComp (hKs : 0 ≤ Ks)
    (hL : HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
      (fun I ξ => I.1.bubblingData.logScales I.1.exponent 0 (I.1.chartMap ξ) - I.1.bubblingData.logScales I.1.exponent 0 I.1.center))
    (ht : ∀ I : AdmissibleChart κ A CB r, ∀ ξ ∈ ball (0 : RealFourSpace) 1, normalizedHeightRatio I.1 ξ ∈ Icc (1 / 2 : ℝ) 2) :
    HasUniformDerivBounds 11 (fun _ : ChartWithSeamFunction κ A CB r Ks => ball (0 : RealFourSpace) 1) 1 (fun q => fderiv ℝ (seamFunctionComp q)) := by
  have hT : HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I => normalizedHeightRatio I.1) :=
    (uniformDerivBoundsSpecialFunctions_holds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) (fun _ => 1) 1 one_pos).2.1 _ hL
  have hT' : HasUniformDerivBounds 14 (fun _ : ChartWithSeamFunction κ A CB r Ks => ball (0 : RealFourSpace) 1) 1 (fun q => normalizedHeightRatio q.1.1.1) :=
    hasUniformDerivBounds_comp_index (fun q : ChartWithSeamFunction κ A CB r Ks => q.1.1) hT
  have hdT : HasUniformDerivBounds 13 (fun _ : ChartWithSeamFunction κ A CB r Ks => ball (0 : RealFourSpace) 1) 1 (fun q => fderiv ℝ (normalizedHeightRatio q.1.1.1)) :=
    (((uniformDerivBoundsClosedUnderAlgebra_holds (B := ℝ) (D := ℝ) 13 (fun _ : ChartWithSeamFunction κ A CB r Ks => ball (0 : RealFourSpace) 1) (fun _ => 1)
      (fun _ => 1)).2.2.2.2.2.2.2.2.2.2.2.2.2 _).mp hT').2
  have hF : HasUniformDerivBounds 11 (fun _ : ChartWithSeamFunction κ A CB r Ks => Icc (1 / 2 : ℝ) 2) 1 (fun q => deriv (rescaledSeamFunction q)) := by
    refine ⟨fun q t _ => Eventually.of_forall fun y =>
      ((contDiff_rescaledSeamFunction q).iterate_deriv 1).contDiffAt, Ks, hKs, fun q t ht j hj => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ', Real.norm_eq_abs, Pi.one_apply, mul_one]
    exact q.2.2 t ht (j + 1) (by omega) (by omega)
  have hGt := hasUniformDerivBounds_comp (ι := ChartWithSeamFunction κ A CB r Ks) (k := 10) (fun _ => Icc (1 / 2 : ℝ) 2) (fun q => deriv (rescaledSeamFunction q))
    (fun q => normalizedHeightRatio q.1.1.1) hF (fun q ξ hξ => ht q.1.1 ξ hξ) (fun q ξ hξ => hT'.1 q ξ hξ) (hasUniformDerivBounds_mono hdT (by norm_num))
  have hP := (uniformDerivBoundsClosedUnderAlgebra_holds (B := RealFourSpace →L[ℝ] ℝ) (D := RealFourSpace →L[ℝ] ℝ) 11 (fun _ : ChartWithSeamFunction κ A CB r Ks => ball (0 : RealFourSpace) 1)
    (fun _ => 1) (fun _ => 1)).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ (ContinuousLinearMap.lsmul ℝ ℝ) hGt (hasUniformDerivBounds_mono hdT (by norm_num))
  simp only [mul_one] at hP
  refine hasUniformDerivBounds_congr hP fun q ξ hξ => ?_
  filter_upwards [hT'.1 q ξ hξ] with y hy
  have h1 := (((contDiff_rescaledSeamFunction q).differentiable (by simp)) (normalizedHeightRatio q.1.1.1 y)).hasDerivAt.comp_hasFDerivAt y
    (hy.differentiableAt (by simp)).hasFDerivAt
  simp only [ContinuousLinearMap.lsmul_apply, Function.comp_apply]
  exact h1.fderiv

end MonopoleEquations.SeamChartEstimates
