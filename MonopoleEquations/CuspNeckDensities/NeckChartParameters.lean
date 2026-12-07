import MonopoleEquations.CuspNeckDensities.UniformDerivBoundsCalculus
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


structure NeckChartParameters (P : LengthIndependentData) where
  modulus : ℝ
  radius : ℝ
  perturbation : ℝ
  centreTime : ℝ
  time : ℝ
  discPoint : ℂ
  three_baseModulus_le_modulus : 3 * P.baseModulus ≤ modulus
  thickRadius_le_radius : P.thickRadius ≤ radius
  radius_le_modulus : radius ≤ modulus
  abs_perturbation_le_one : |perturbation| ≤ 1
  abs_time_sub_centreTime_le_one : |time - centreTime| ≤ 1
  norm_discPoint_lt_one : ‖discPoint‖ < 1

namespace NeckChartParameters
variable {P : LengthIndependentData} (i : NeckChartParameters P)
def basePointSet : Set (ℝ × ℂ) := {(i.time, i.discPoint)}
def radialFactor (q : ℝ × ℂ) : ℝ := 1 - i.perturbation * neckRadiusRatio P * q.2.re
def scaledRadius (q : ℝ × ℂ) : ℝ := i.radius * i.radialFactor q
def neckCoordinate (q : ℝ × ℂ) : ℝ := lineNeckRescale P.profile P.profileInv (2 * i.modulus) (2 * modulusOfTime i.modulus i.centreTime q.1) (i.scaledRadius q)
def baseRadialFactor : ℝ := i.radialFactor (i.time, i.discPoint)
end NeckChartParameters

theorem exp_neg_bounds_of_abs_le_one {a : ℝ} (h : |a| ≤ 1) : 1 / 3 ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have e1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  constructor
  · have : Real.exp a ≤ 3 := (Real.exp_le_exp.mpr h2).trans e1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) this
  · exact (Real.exp_le_exp.mpr (by linarith)).trans e1

variable {P : LengthIndependentData}

theorem NeckChartParameters.baseRadialFactor_bounds (hS : P.StandardHypotheses) (i : NeckChartParameters P) : 127 / 128 ≤ i.baseRadialFactor ∧ i.baseRadialFactor ≤ 129 / 128 := by
  obtain ⟨r0, r1, -⟩ := neckRadiusRatio_bounds hS
  have h1 : |i.discPoint.re| ≤ 1 := (Complex.abs_re_le_norm _).trans i.norm_discPoint_lt_one.le
  have h2 : |i.perturbation * neckRadiusRatio P * i.discPoint.re| ≤ 1 / 128 := by
    rw [abs_mul, abs_mul, abs_of_pos r0]
    have := i.abs_perturbation_le_one
    have a0 := abs_nonneg i.perturbation; have a1 := abs_nonneg i.discPoint.re
    calc |i.perturbation| * neckRadiusRatio P * |i.discPoint.re| ≤ 1 * (1 / 128) * 1 := by gcongr
      _ = 1 / 128 := by norm_num
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  simp only [NeckChartParameters.baseRadialFactor, NeckChartParameters.radialFactor]
  constructor <;> linarith

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] {k : ℕ}

theorem hasUniformDerivBounds_snd_re : HasUniformDerivBounds k (NeckChartParameters.basePointSet (P := P)) 1 (fun _ q => q.2.re) := by
  have := hasUniformDerivBounds_affine (k := k) (S := NeckChartParameters.basePointSet (P := P)) (fun _ => (0 : ℝ))
    (fun _ => Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    (‖Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)‖ + 1) (fun i => ⟨by linarith, fun x hx => by
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx
      subst hx
      simp only [zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Real.norm_eq_abs]
      have := (Complex.abs_re_le_norm i.discPoint).trans i.norm_discPoint_lt_one.le
      linarith [norm_nonneg (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))]⟩)
  simpa using this

theorem hasUniformDerivBounds_exp_neg_sub (c : NeckChartParameters P → ℝ) (hc : ∀ i, |i.time - c i| ≤ 1) :
    HasUniformDerivBounds k (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => Real.exp (-(q.1 - c i))) := by
  apply hasUniformDerivBounds_exp
  have := hasUniformDerivBounds_affine (k := k) (S := NeckChartParameters.basePointSet (P := P)) c (fun _ => -(ContinuousLinearMap.fst ℝ ℝ ℂ))
    (‖-(ContinuousLinearMap.fst ℝ ℝ ℂ)‖ + 1) (fun i => ⟨by linarith, fun x hx => by
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx
      subst hx
      simp only [neg_apply, ContinuousLinearMap.coe_fst', Real.norm_eq_abs]
      have := hc i
      rw [show c i + -i.time = -(i.time - c i) by ring, abs_neg]
      linarith [norm_nonneg (-(ContinuousLinearMap.fst ℝ ℝ ℂ))]⟩)
  have e : (fun (i : NeckChartParameters P) (q : ℝ × ℂ) => -(q.1 - c i)) =
      fun i x => c i + (-(ContinuousLinearMap.fst ℝ ℝ ℂ)) x := by
    funext i q; simp; ring
  rw [e]; exact this

theorem hasUniformDerivBounds_radialFactor (hS : P.StandardHypotheses) : HasUniformDerivBounds k (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.radialFactor q) := by
  obtain ⟨r0, r1, -⟩ := neckRadiusRatio_bounds hS
  refine hasUniformDerivBounds_sub (hasUniformDerivBounds_const (fun _ => (1 : ℝ)) 1 (by simp)) (hasUniformDerivBounds_mul (hasUniformDerivBounds_const (fun i : NeckChartParameters P => i.perturbation * neckRadiusRatio P) 1 ?_) hasUniformDerivBounds_snd_re)
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos r0]
  have := i.abs_perturbation_le_one; have a0 := abs_nonneg i.perturbation
  nlinarith
end

abbrev NeckMapConstants : Type := {p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ 3 * p.2.1 ∧ p.2.1 ≤ 3 * p.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 2 / 3 * p.1}

theorem NeckChartParameters.modulus_pos_radius_pos (hS : P.StandardHypotheses) (i : NeckChartParameters P) : 0 < i.modulus ∧ 0 < i.radius ∧ 6900 ≤ i.modulus := by
  have := constant_bounds hS; have := le_thickRadius hS; have := i.three_baseModulus_le_modulus; have := i.thickRadius_le_radius
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem modulusOfTime_bounds {l τ σ : ℝ} (hl : 0 < l) (h : |σ - τ| ≤ 1) : l / 3 ≤ modulusOfTime l τ σ ∧ modulusOfTime l τ σ ≤ 3 * l := by
  obtain ⟨a, b⟩ := exp_neg_bounds_of_abs_le_one h
  unfold modulusOfTime
  constructor <;> nlinarith

def NeckChartParameters.toNeckMapConstants (hS : P.StandardHypotheses) (i : NeckChartParameters P) : NeckMapConstants := ⟨(2 * i.modulus, 2 * modulusOfTime i.modulus i.centreTime i.time, i.radius * i.baseRadialFactor), by
  obtain ⟨a, b, -⟩ := i.modulus_pos_radius_pos hS
  obtain ⟨c, d⟩ := modulusOfTime_bounds a i.abs_time_sub_centreTime_le_one
  obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
  have := i.radius_le_modulus
  refine ⟨by linarith, by simp only; linarith, by simp only; linarith, by simp only; positivity, ?_⟩
  simp only
  nlinarith⟩

def NeckChartParameters.neckRescaleFactors (i : NeckChartParameters P) (q : ℝ × ℂ) : ℝ × ℝ × ℝ := (1, Real.exp (-(q.1 - i.time)), i.baseRadialFactor⁻¹ * i.radialFactor q)

theorem hasUniformDerivBounds_neckRescaleFactors [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] (hS : P.StandardHypotheses) {k : ℕ} : HasUniformDerivBounds k (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.neckRescaleFactors q) := by
  refine hasUniformDerivBounds_prod (hasUniformDerivBounds_const (fun _ => (1 : ℝ)) 1 (by simp)) (hasUniformDerivBounds_prod (hasUniformDerivBounds_exp_neg_sub _ (fun i => by simp))
    (hasUniformDerivBounds_mul (hasUniformDerivBounds_const (fun i : NeckChartParameters P => i.baseRadialFactor⁻¹) 2 ?_) (hasUniformDerivBounds_radialFactor hS)))
  intro i
  obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem hasUniformDerivBounds_neckCoordinate_div_radius [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] [Fact UniformDerivBoundsClosedUnderComp] [Fact NeckRescaleProperties] (hS : P.StandardHypotheses) :
    HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.neckCoordinate q / i.radius) := by
  obtain ⟨c, -, hN, -⟩ := ((@Fact.out NeckRescaleProperties _) P.profile P.profileInv hS.isAdmissible.isNeckCoordinate).2.2 3 15 (by norm_num)
  have h1 := hasUniformDerivBounds_reindex (NeckChartParameters.toNeckMapConstants hS) hN
  have h2 := hasUniformDerivBounds_comp (k := 14) (S := NeckChartParameters.basePointSet (P := P)) (h := fun i q => i.neckRescaleFactors q) h1 ?_ ?_ (hasUniformDerivBounds_fderiv (hasUniformDerivBounds_neckRescaleFactors hS))
  · have h3 := hasUniformDerivBounds_mul (hasUniformDerivBounds_const (k := 15) (S := NeckChartParameters.basePointSet (P := P)) (fun i : NeckChartParameters P => i.baseRadialFactor) 2 ?_) h2
    · refine hasUniformDerivBounds_congr h3 ?_
      intro i x hx
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx
      subst hx
      obtain ⟨a, b, -⟩ := i.modulus_pos_radius_pos hS
      obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
      have hc : Continuous i.scaledRadius := by unfold NeckChartParameters.scaledRadius NeckChartParameters.radialFactor; fun_prop
      have p1 : 0 < i.scaledRadius (i.time, i.discPoint) := by
        show 0 < i.radius * i.baseRadialFactor; positivity
      have p2 : i.scaledRadius (i.time, i.discPoint) < 2 * i.modulus := by
        show i.radius * i.baseRadialFactor < 2 * i.modulus
        have := i.radius_le_modulus; nlinarith
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds p1), hc.continuousAt.eventually (gt_mem_nhds p2)]
        with q q1 q2
      simp only [Function.comp, NeckChartParameters.toNeckMapConstants, NeckChartParameters.neckRescaleFactors, NeckChartParameters.neckCoordinate, lineNeckRescale, if_neg (not_le.mpr q1), if_neg (not_le.mpr q2)]
      have e1 : 2 * i.modulus * 1 = 2 * i.modulus := by ring
      have e2 : 2 * modulusOfTime i.modulus i.centreTime i.time * Real.exp (-(q.1 - i.time)) = 2 * modulusOfTime i.modulus i.centreTime q.1 := by
        simp only [modulusOfTime]; rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
      have e3 : i.radius * i.baseRadialFactor * (i.baseRadialFactor⁻¹ * i.radialFactor q) = i.scaledRadius q := by
        simp only [NeckChartParameters.scaledRadius]; field_simp
      rw [e1, e2, e3]
      field_simp
    · intro i
      obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · intro i x hx
    rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx
    subst hx
    obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
    have : i.neckRescaleFactors (i.time, i.discPoint) = (1, 1, 1) := by
      simp only [NeckChartParameters.neckRescaleFactors, sub_self, neg_zero, Real.exp_zero]
      rw [show i.radialFactor (i.time, i.discPoint) = i.baseRadialFactor from rfl, inv_mul_cancel₀ (by linarith)]
    show i.neckRescaleFactors (i.time, i.discPoint) ∈ closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)
    rw [this]; exact mem_closedBall_self (by norm_num)
  · intro i x _
    refine Filter.Eventually.of_forall fun y => ?_
    have : ContDiff ℝ ∞ (fun q : ℝ × ℂ => i.neckRescaleFactors q) := by
      unfold NeckChartParameters.neckRescaleFactors NeckChartParameters.radialFactor
      have hre : ContDiff ℝ ∞ (fun q : ℝ × ℂ => q.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
      fun_prop
    exact this.contDiffAt

end MonopoleEquations.LongNeckCharts
