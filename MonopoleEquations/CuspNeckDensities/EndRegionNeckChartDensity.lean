import MonopoleEquations.CuspNeckDensities.EndRegionDerivBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def NeckChartParams : Type := {i : (ℝ × ℝ) × ℝ // 0 ≤ i.1.1 ∧ 0 < i.1.2 ∧ i.1.1 * i.1.2 ≤ 1 / 2 ∧ |i.2| ≤ 1 / 4}

def neckChartDensity (c0 : ℝ) (i : NeckChartParams) (p : ℝ × ℂ) : ℝ :=
  twoLogCosecantProfile (i.1.1.1 * 1) (i.1.1.2 * (1 - i.1.2 * p.2.re)) + 2 * Real.log i.1.1.2 + c0

theorem hasUniformDerivBounds_neckChartDensity [Fact TwoLogCosecantProfileProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] (c0 : ℝ) :
    HasUniformDerivBounds 15 (fun _ : NeckChartParams => ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) 1 (neckChartDensity c0) := by
  have L := (Fact.out : TwoLogCosecantProfileProperties).hasUniformDerivBounds 15
  let p : NeckChartParams → {q : ℝ × ℝ // 0 ≤ q.1 ∧ 0 < q.2 ∧ q.1 * q.2 ≤ 1 / 2} :=
    fun i => ⟨i.1.1, i.2.1, i.2.2.1, i.2.2.2.1⟩
  have L' : HasUniformDerivBounds 15 (fun _ : NeckChartParams => closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1
      (fun i t => twoLogCosecantProfile (i.1.1.1 * t.1) (i.1.1.2 * t.2) + 2 * Real.log i.1.1.2) := hasUniformDerivBounds_reindex L p
  let Lh : NeckChartParams → (ℝ × ℂ →L[ℝ] ℝ × ℝ) := fun i =>
    (0 : ℝ × ℂ →L[ℝ] ℝ).prod ((-i.1.2) • (reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  let h : NeckChartParams → ℝ × ℂ → ℝ × ℝ := fun i x => ((1 : ℝ), 1 - i.1.2 * x.2.re)
  have hh : ∀ i, h i = fun x => ((1 : ℝ), (1 : ℝ)) + Lh i x := by
    intro i; funext x; ext <;> simp [h, Lh]; ring
  have hfd : ∀ i, fderiv ℝ (h i) = fun _ => Lh i := by
    intro i; funext x; rw [hh i]
    exact ((Lh i).hasFDerivAt.const_add ((1 : ℝ), (1 : ℝ))).fderiv
  have hLx : ∀ i x, ‖Lh i x‖ ≤ 1 / 4 * ‖x‖ := by
    intro i x
    have e1 : Lh i x = (0, -i.1.2 * x.2.re) := by simp [Lh]
    rw [e1, Prod.norm_def]
    simp only [norm_zero, Real.norm_eq_abs]
    apply max_le (by positivity)
    rw [abs_mul, abs_neg]
    have := i.2.2.2.2
    have h1 : |x.2.re| ≤ ‖x.2‖ := Complex.abs_re_le_norm _
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    have : 0 ≤ |x.2.re| := abs_nonneg _
    nlinarith
  have hLn : ∀ i, ‖Lh i‖ ≤ 1 :=
    fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      have := hLx i x; have := norm_nonneg x; linarith
  have hd : HasUniformDerivBounds 14 (fun _ : NeckChartParams => ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) 1 (fun i => fderiv ℝ (h i)) :=
    hasUniformDerivBounds_congr (hasUniformDerivBounds_const 14 _ (fun i => Lh i) 1 hLn)
      (fun i x _ => Filter.Eventually.of_forall fun y => by rw [hfd i])
  have hm : ∀ i, MapsTo (h i) (({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) := by
    intro i x hx
    rw [mem_closedBall, dist_eq_norm, hh i, add_sub_cancel_left]
    have := hLx i x
    have hx2 : ‖x.2‖ < 1 := mem_ball_zero_iff.1 hx.2
    have hx1 : x.1 = 0 := hx.1
    have : ‖x‖ ≤ 1 := by rw [Prod.norm_def, hx1, norm_zero]; exact max_le zero_le_one hx2.le
    nlinarith
  have hs : ∀ i, ∀ x ∈ ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1, IsSmoothNear (h i) x := by
    intro i x _
    rw [hh i]; exact isSmoothNear_of_contDiff (contDiff_const.add (Lh i).contDiff) x
  have hc := hasUniformDerivBounds_comp (k := 14) _ _ h L' hm hs hd
  have hk := hasUniformDerivBounds_add hc (hasUniformDerivBounds_const 15 (fun _ : NeckChartParams => ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (fun _ => c0) |c0|
    (fun _ => le_of_eq (Real.norm_eq_abs _)))
  refine hasUniformDerivBounds_congr hk (fun i x _ => Filter.Eventually.of_forall fun y => ?_)
  simp [neckChartDensity, h]

end MonopoleEquations.EndRegionCharts
