import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeInterpolation
open PlanarFieldEquations

def factorwiseNormalize (a : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 := (fun i => ‖a.1 i‖⁻¹ • a.1 i, fun j => ‖a.2 j‖⁻¹ • a.2 j)

theorem eq_one_of_nonneg_of_mul_self_eq_one {x : ℝ} (h0 : 0 ≤ x) (h : x * x = 1) : x = 1 := by nlinarith

theorem quaternion_star_mul_eq_one_iff_norm_eq_one (a : ℍ) : (star a * a = 1 ∧ a * star a = 1) ↔ ‖a‖ = 1 := by
  constructor
  · rintro ⟨h, -⟩
    have h1 : ‖star a * a‖ = 1 := by rw [h]; simp
    rw [norm_mul, norm_star] at h1
    exact eq_one_of_nonneg_of_mul_self_eq_one (norm_nonneg a) h1
  · intro h
    have h2 : Quaternion.normSq a = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, h]; simp
    rw [Quaternion.star_mul_self, Quaternion.self_mul_star, h2]; simp

theorem complex_star_mul_eq_one_iff_norm_eq_one (a : ℂ) : (star a * a = 1 ∧ a * star a = 1) ↔ ‖a‖ = 1 := by
  constructor
  · rintro ⟨h, -⟩
    have h1 : ‖star a * a‖ = 1 := by rw [h]; simp
    rw [norm_mul, norm_star] at h1
    exact eq_one_of_nonneg_of_mul_self_eq_one (norm_nonneg a) h1
  · intro h
    rw [Complex.star_def, Complex.conj_mul', Complex.mul_conj', h]; simp

theorem mem_unitary_gaugeAmbientAlgebra_iff (a : GaugeAmbientAlgebra 2 2) :
    a ∈ unitary (GaugeAmbientAlgebra 2 2) ↔ (∀ i, ‖a.1 i‖ = 1) ∧ ∀ j, ‖a.2 j‖ = 1 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 h
    refine ⟨fun i => (quaternion_star_mul_eq_one_iff_norm_eq_one _).1 ⟨?_, ?_⟩, fun j => (complex_star_mul_eq_one_iff_norm_eq_one _).1 ⟨?_, ?_⟩⟩
    · exact congrFun (congrArg Prod.fst h1) i
    · exact congrFun (congrArg Prod.fst h2) i
    · exact congrFun (congrArg Prod.snd h1) j
    · exact congrFun (congrArg Prod.snd h2) j
  · rintro ⟨h1, h2⟩
    refine Unitary.mem_iff.2 ⟨Prod.ext (funext fun i => ((quaternion_star_mul_eq_one_iff_norm_eq_one _).2 (h1 i)).1)
      (funext fun j => ((complex_star_mul_eq_one_iff_norm_eq_one _).2 (h2 j)).1), Prod.ext (funext fun i => ((quaternion_star_mul_eq_one_iff_norm_eq_one _).2 (h1 i)).2)
      (funext fun j => ((complex_star_mul_eq_one_iff_norm_eq_one _).2 (h2 j)).2)⟩

theorem norm_fst_apply_le (a : GaugeAmbientAlgebra 2 2) (i : Fin 2) : ‖a.1 i‖ ≤ ‖a‖ :=
  (norm_le_pi_norm a.1 i).trans (norm_fst_le a)
theorem norm_snd_apply_le (a : GaugeAmbientAlgebra 2 2) (j : Fin 2) : ‖a.2 j‖ ≤ ‖a‖ :=
  (norm_le_pi_norm a.2 j).trans (norm_snd_le a)

theorem factorwiseNormalize_of_mem_unitary {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : factorwiseNormalize u = u := by
  obtain ⟨h1, h2⟩ := (mem_unitary_gaugeAmbientAlgebra_iff u).1 hu
  exact Prod.ext (funext fun i => by show ‖u.1 i‖⁻¹ • u.1 i = u.1 i; rw [h1 i]; simp)
    (funext fun j => by show ‖u.2 j‖⁻¹ • u.2 j = u.2 j; rw [h2 j]; simp)

theorem components_ne_zero_of_norm_sub_one_lt_one {a : GaugeAmbientAlgebra 2 2} (ha : ‖a - 1‖ < 1) : (∀ i, a.1 i ≠ 0) ∧ ∀ j, a.2 j ≠ 0 := by
  constructor
  · intro i h0
    have := (norm_fst_apply_le (a - 1) i).trans_lt ha
    have e : (a - 1).1 i = a.1 i - 1 := rfl
    rw [e, h0, zero_sub, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  · intro j h0
    have := (norm_snd_apply_le (a - 1) j).trans_lt ha
    have e : (a - 1).2 j = a.2 j - 1 := rfl
    rw [e, h0, zero_sub, norm_neg, norm_one] at this
    exact lt_irrefl _ this

theorem factorwiseNormalize_mem_unitary {a : GaugeAmbientAlgebra 2 2} (ha : ‖a - 1‖ < 1) : factorwiseNormalize a ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨h1, h2⟩ := components_ne_zero_of_norm_sub_one_lt_one ha
  refine (mem_unitary_gaugeAmbientAlgebra_iff _).2 ⟨fun i => ?_, fun j => ?_⟩
  · show ‖‖a.1 i‖⁻¹ • a.1 i‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h1 i))]
  · show ‖‖a.2 j‖⁻¹ • a.2 j‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h2 j))]

theorem contDiffAt_inv_norm_smul_self {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : F} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : F => ‖y‖⁻¹ • y) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

theorem contDiffAt_factorwiseNormalize {a : GaugeAmbientAlgebra 2 2} (ha : ‖a - 1‖ < 1) : ContDiffAt ℝ ∞ factorwiseNormalize a := by
  obtain ⟨h1, h2⟩ := components_ne_zero_of_norm_sub_one_lt_one ha
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_) (contDiffAt_pi.2 fun j => ?_)
  · have p : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra 2 2 => a.1 i) := (contDiff_apply ℝ ℍ i).comp contDiff_fst
    exact ContDiffAt.comp a (contDiffAt_inv_norm_smul_self (h1 i)) p.contDiffAt
  · have p : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra 2 2 => a.2 j) := (contDiff_apply ℝ ℂ j).comp contDiff_snd
    exact ContDiffAt.comp a (contDiffAt_inv_norm_smul_self (h2 j)) p.contDiffAt

theorem inv_norm_smul_mul_mul_eq_of_norm_eq_one {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] {u v : K} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (a : K) : ‖u * a * v‖⁻¹ • (u * a * v) = u * (‖a‖⁻¹ • a) * v := by
  rw [norm_mul, norm_mul, hu, hv, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]

theorem factorwiseNormalize_unitary_mul_mul {u v : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) (hv : v ∈ unitary (GaugeAmbientAlgebra 2 2))
    (a : GaugeAmbientAlgebra 2 2) : factorwiseNormalize (u * a * v) = u * factorwiseNormalize a * v := by
  obtain ⟨h1, h2⟩ := (mem_unitary_gaugeAmbientAlgebra_iff u).1 hu
  obtain ⟨h3, h4⟩ := (mem_unitary_gaugeAmbientAlgebra_iff v).1 hv
  exact Prod.ext (funext fun i => inv_norm_smul_mul_mul_eq_of_norm_eq_one (h1 i) (h3 i) (a.1 i))
    (funext fun j => inv_norm_smul_mul_mul_eq_of_norm_eq_one (h2 j) (h4 j) (a.2 j))

theorem factorwiseNormalize_one : factorwiseNormalize 1 = 1 := factorwiseNormalize_of_mem_unitary (one_mem _)

theorem norm_imaginaryUnits_one : ‖imaginaryUnits 1‖ = 1 := by
  have h : ‖imaginaryUnits 1‖ * ‖imaginaryUnits 1‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [imaginaryUnits]
  exact eq_one_of_nonneg_of_mul_self_eq_one (norm_nonneg _) h

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  refine (mem_unitary_gaugeAmbientAlgebra_iff _).2 ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp [imaginaryUnitGauge, norm_imaginaryUnits_one]
  · simp [imaginaryUnitGauge]

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  ext x m
  simp [leftRightMulCLM, leftRightMulMatrix_one]

theorem fieldSymmetryAction_one_one_fst_apply (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction (1, 1, h) v).fst i = InfinitesimalGaugeAlgebra.adjointAction h (v.fst i) := by
  have : (fieldSymmetryAction (1, 1, h) v).fst = pullbackTensorMap (leftRightMulCLM (star 1) (star 1)) (InfinitesimalGaugeAlgebra.adjointAction h) v.fst := rfl
  rw [this, star_one, leftRightMulCLM_one_one, cotangentTensorMap_one_apply]

theorem radialCutoff_exp (w : ℂ) : radialCutoff (Complex.exp w) = Real.smoothTransition (2 - 2 * Real.exp w.re) := by
  simp [radialCutoff, Complex.norm_exp]

theorem contDiff_radialCutoff_exp : ContDiff ℝ ∞ (fun w : ℂ => radialCutoff (Complex.exp w)) := by
  simp_rw [radialCutoff_exp]
  have hr : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp hr)))

theorem radialCutoff_nonneg_and_le_one (z : ℂ) : 0 ≤ radialCutoff z ∧ radialCutoff z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cylinderMetric_logConformalFactor (τ : ℝ) (w : ℂ) : (cylinderMetric τ).logConformalFactor w = (coneExponent τ - 1) * radialCutoff (Complex.exp w) * w.re + w.re := by
  simp [cylinderMetric, warpedMetric, Complex.norm_exp, Real.log_exp]

theorem contDiff_exp_re : ContDiff ℝ ∞ (fun w : ℂ => (Complex.exp w).re) :=
  Complex.reCLM.contDiff.comp (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp)
theorem contDiff_exp_im : ContDiff ℝ ∞ (fun w : ℂ => (Complex.exp w).im) :=
  Complex.imCLM.contDiff.comp (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp)

theorem contDiff_cylinderMetric_logConformalFactor (τ : ℝ) : ContDiff ℝ ∞ (cylinderMetric τ).logConformalFactor := by
  rw [show (cylinderMetric τ).logConformalFactor = fun w => (coneExponent τ - 1) * radialCutoff (Complex.exp w) * w.re + w.re from funext (cylinderMetric_logConformalFactor τ)]
  have hr : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  exact ((contDiff_const.mul contDiff_radialCutoff_exp).mul hr).add hr

theorem one_add_mul_sub_one_pos (τ x y : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 1 ≤ y) :
    0 < 1 + (1 - (1 - τ) * x) * (y - 1) := by
  obtain ⟨h0, h1⟩ := hτ
  have : 0 ≤ 1 - (1 - τ) * x := by nlinarith
  nlinarith

theorem cylinderMetric_isSmoothPositiveOn_univ (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (cylinderMetric τ).IsSmoothPositiveOn Set.univ := by
  have hP : (cylinderMetric τ).firstFiberWarp = fun w => 1 + (1 - (1 - τ) * radialCutoff (Complex.exp w)) * (Real.cosh (Complex.exp w).re - 1) := rfl
  have hQ : (cylinderMetric τ).secondFiberWarp = fun w => 1 + (1 - (1 - τ) * radialCutoff (Complex.exp w)) * (Real.cosh (Complex.exp w).im - 1) := rfl
  refine ⟨isOpen_univ, (contDiff_cylinderMetric_logConformalFactor τ).contDiffOn, ?_, ?_, ?_⟩
  · rw [hP]
    exact (contDiff_const.add ((contDiff_const.sub (contDiff_const.mul contDiff_radialCutoff_exp)).mul
      ((Real.contDiff_cosh.comp contDiff_exp_re).sub contDiff_const))).contDiffOn
  · rw [hQ]
    exact (contDiff_const.add ((contDiff_const.sub (contDiff_const.mul contDiff_radialCutoff_exp)).mul
      ((Real.contDiff_cosh.comp contDiff_exp_im).sub contDiff_const))).contDiffOn
  · intro w _
    rw [hP, hQ]
    exact ⟨one_add_mul_sub_one_pos τ _ _ hτ (radialCutoff_nonneg_and_le_one _) (Real.one_le_cosh _), one_add_mul_sub_one_pos τ _ _ hτ (radialCutoff_nonneg_and_le_one _) (Real.one_le_cosh _)⟩

theorem contDiff_fst_zero_comp (f : ℂ → FieldSpace) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun w => (f w).fst 0) := by
  have : (fun w => (f w).fst 0) = fun w => (piLpProj (InfinitesimalGaugeAlgebra 2 2) (0 : Fin 4) ∘L orthogonalSumFst _ _) (f w) := rfl
  rw [this]
  exact (ContinuousLinearMap.contDiff _).comp hf

theorem contDiff_potentialRe_cylinderMetric (τ : ℝ) (f : ℂ → FieldSpace) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (potentialRe (cylinderMetric τ) f) := by
  have : potentialRe (cylinderMetric τ) f = fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • (f w).fst 0 := rfl
  rw [this]
  exact (Real.contDiff_exp.comp (contDiff_cylinderMetric_logConformalFactor τ)).smul (contDiff_fst_zero_comp f hf)

end GaugeInterpolation
end MonopoleEquations
