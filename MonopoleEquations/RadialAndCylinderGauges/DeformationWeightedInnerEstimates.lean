import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace DeformationCoercivity
open PlanarFieldEquations

theorem couplingWeightedInner_add_self (t : GaugeFactor 2 2 → ℝ) (a b : GaugeAlgebra) :
    couplingWeightedInner t (a + b) (a + b) = couplingWeightedInner t a a + 2 * couplingWeightedInner t a b + couplingWeightedInner t b b := by
  simp only [couplingWeightedInner, PiLp.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem couplingWeightedInner_self_nonneg {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) (a : GaugeAlgebra) : 0 ≤ couplingWeightedInner t a a :=
  Finset.sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (ht _).le

theorem couplingWeightedInner_self_le {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 1 / 2 ≤ t f) (a : GaugeAlgebra) : couplingWeightedInner t a a ≤ 2 * ‖a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have h := ht α.factor
  have hpos : 0 < t α.factor := by linarith
  rw [div_le_iff₀ hpos, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (a α))]

theorem deformationWeightedInner_add_self (t : GaugeFactor 2 2 → ℝ) (a b : DeformationTarget) :
    deformationWeightedInner t (a + b) (a + b) = deformationWeightedInner t a a + 2 * deformationWeightedInner t a b + deformationWeightedInner t b b := by
  simp only [deformationWeightedInner, WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, couplingWeightedInner_add_self, inner_add_left, inner_add_right,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [real_inner_comm b.snd a.snd]
  ring

theorem deformationWeightedInner_self_nonneg {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) (w : DeformationTarget) : 0 ≤ deformationWeightedInner t w w := by
  unfold deformationWeightedInner
  have h1 := couplingWeightedInner_self_nonneg ht w.fst.fst
  have h2 : 0 ≤ ∑ a, couplingWeightedInner t (w.fst.snd a) (w.fst.snd a) := Finset.sum_nonneg fun a _ => couplingWeightedInner_self_nonneg ht _
  have h3 : 0 ≤ ⟪w.snd, w.snd⟫ := real_inner_self_nonneg
  linarith

theorem deformationWeightedInner_self_le {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 1 / 2 ≤ t f) (w : DeformationTarget) : deformationWeightedInner t w w ≤ 2 * ‖w‖ ^ 2 := by
  unfold deformationWeightedInner
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ w.fst.snd,
    real_inner_self_eq_norm_sq]
  have h1 := couplingWeightedInner_self_le ht w.fst.fst
  have h2 : ∑ a, couplingWeightedInner t (w.fst.snd a) (w.fst.snd a) ≤ ∑ a, 2 * ‖w.fst.snd a‖ ^ 2 :=
    Finset.sum_le_sum fun a _ => couplingWeightedInner_self_le ht _
  rw [← Finset.mul_sum] at h2
  linarith

theorem norm_sq_add_norm_sq_eq_norm_sq_toLp (g : GaugeAlgebra) (y : EquationSpace) :
    ‖y‖ ^ 2 + ‖g‖ ^ 2 = ‖(WithLp.toLp 2 (WithLp.toLp 2 (g, y.fst), y.snd) : DeformationTarget)‖ ^ 2 := by
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  ring

theorem one_half_le_doubletCouplings {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (f : GaugeFactor 2 2) : 1 / 2 ≤ doubletCouplings t₀ t' f := by
  rcases f with f | f <;> fin_cases f <;> simp [doubletCouplings] <;> linarith

theorem continuous_derivAlongReal {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiff ℝ ∞ f) :
    Continuous (derivAlongReal f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_derivAlongImag {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiff ℝ ∞ f) :
    Continuous (derivAlongImag f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem contDiff_fst_apply {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) (j : Fin 4) : ContDiff ℝ ∞ (fun z => (v z).fst j) :=
  ((piLpProj GaugeAlgebra j).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).contDiff.comp hv

theorem contDiff_snd_of_contDiff {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun z => (v z).snd) :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hv

theorem exp_logConformalFactor_hyperbolicPlaneProductMetric (z : ℂ) : Real.exp (hyperbolicPlaneProductMetric.logConformalFactor z) = 1 := by simp [hyperbolicPlaneProductMetric]
theorem exp_two_mul_logConformalFactor_eq_one (z : ℂ) : Real.exp (2 * hyperbolicPlaneProductMetric.logConformalFactor z) = 1 := by simp [hyperbolicPlaneProductMetric]

theorem contDiff_potentialRe {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (potentialRe hyperbolicPlaneProductMetric v) := by
  have : potentialRe hyperbolicPlaneProductMetric v = fun z => (v z).fst 0 := by funext z; simp [potentialRe, exp_logConformalFactor_hyperbolicPlaneProductMetric]
  rw [this]; exact contDiff_fst_apply hv 0
theorem contDiff_potentialIm {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (potentialIm hyperbolicPlaneProductMetric v) := by
  have : potentialIm hyperbolicPlaneProductMetric v = fun z => (v z).fst 2 := by funext z; simp [potentialIm, exp_logConformalFactor_hyperbolicPlaneProductMetric]
  rw [this]; exact contDiff_fst_apply hv 2
theorem contDiff_firstFiberPotential {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (firstFiberPotential v) := contDiff_fst_apply hv 1
theorem contDiff_secondFiberPotential {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (secondFiberPotential v) := contDiff_fst_apply hv 3
theorem contDiff_spinorField {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (spinorField v) := contDiff_snd_of_contDiff hv

theorem contDiff_re : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
theorem contDiff_im : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff

theorem contDiff_logFirstFiberWarp : ContDiff ℝ ∞ (logFirstFiberWarp hyperbolicPlaneProductMetric) := by
  show ContDiff ℝ ∞ fun z : ℂ => Real.log (Real.cosh z.re)
  exact (Real.contDiff_cosh.comp contDiff_re).log fun z => (Real.cosh_pos _).ne'
theorem contDiff_logSecondFiberWarp : ContDiff ℝ ∞ (logSecondFiberWarp hyperbolicPlaneProductMetric) := by
  show ContDiff ℝ ∞ fun z : ℂ => Real.log (Real.cosh z.im)
  exact (Real.contDiff_cosh.comp contDiff_im).log fun z => (Real.cosh_pos _).ne'
theorem contDiff_logConformalWarpProduct : ContDiff ℝ ∞ (logConformalWarpProduct hyperbolicPlaneProductMetric) := by
  show ContDiff ℝ ∞ fun z : ℂ => (0 : ℝ) + Real.log (Real.cosh z.re * Real.cosh z.im)
  exact contDiff_const.add (((Real.contDiff_cosh.comp contDiff_re).mul (Real.contDiff_cosh.comp contDiff_im)).log
    fun z => (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne')

end DeformationCoercivity
end MonopoleEquations
