import MonopoleEquations.WeightedAnalysis.FiberDirectionPartBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

theorem rpow_sqrt_ratios_eq_exp (ρ l C E Pp Qq : ℝ) (hρ : 0 < ρ) (hl : 0 < l) (hC : 0 < C) (hE : 0 < E) (hP : 0 < Pp)
    (hQ : 0 < Qq) (κ : ℝ) :
    l ^ (κ - 1) * ((ρ * l ^ κ * √E)⁻¹ * C ^ (1 / 10 : ℝ)) * √(Pp * Qq) / (√(ρ / l) * C ^ (1 / 10 - 1 / 2 : ℝ)) =
      Real.exp (-(3 / 2) * Real.log ρ + 1 / 2 * (Real.log C - Real.log l) + 1 / 2 * (Real.log Pp + Real.log Qq - Real.log E)) ∧
    (ρ * l ^ κ * √E)⁻¹ * C ^ (κ - 1 / 10) * √(Pp * Qq) / (√(ρ / l) * C ^ (1 / 2 - 1 / 10 : ℝ)) =
      Real.exp (-(3 / 2) * Real.log ρ + (κ - 1 / 2) * (Real.log C - Real.log l) + 1 / 2 * (Real.log Pp + Real.log Qq - Real.log E)) ∧
    (ρ * l ^ κ * √E)⁻¹ * C ^ (κ / 2) * √(l ^ (κ - 1) * (Pp * Qq)) / (√(ρ / l) * C ^ (0 : ℝ)) =
      Real.exp (-(3 / 2) * Real.log ρ + κ / 2 * (Real.log C - Real.log l) + 1 / 2 * (Real.log Pp + Real.log Qq - Real.log E)) := by
  obtain ⟨a, rfl⟩ : ∃ a, ρ = Real.exp a := ⟨_, (Real.exp_log hρ).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, l = Real.exp b := ⟨_, (Real.exp_log hl).symm⟩
  obtain ⟨c, rfl⟩ : ∃ c, C = Real.exp c := ⟨_, (Real.exp_log hC).symm⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = Real.exp e := ⟨_, (Real.exp_log hE).symm⟩
  obtain ⟨p, rfl⟩ : ∃ p, Pp = Real.exp p := ⟨_, (Real.exp_log hP).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, Qq = Real.exp q := ⟨_, (Real.exp_log hQ).symm⟩
  simp only [Real.sqrt_eq_rpow, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_neg, ← Real.exp_mul, Real.log_exp,
    ← Real.exp_add, Real.rpow_zero, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 1; ring)

theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → ℝ} (h : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (h.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

def logCoefficientRatio (D : CouplingPath) (q : ℝ × ℂ) : ℝ := logOneAddCutoffCoshSubOne D Complex.reCLM q + logOneAddCutoffCoshSubOne D Complex.imCLM q - Real.log (coshWeight q.2)
def logWeight (D : CouplingPath) (a s : ℝ) (x : ℂ) : ℝ :=
  -(3 / 2) * Real.log (slowWeight x) + a * (Real.log (doubledLengthScale x) - Real.log (lengthScale x)) + 1 / 2 * logCoefficientRatio D (s, x)
def scaledLogDerivSlowWeight (z v : ℂ) : ℝ := lengthScale z * ((slowWeight z)⁻¹ * fderiv ℝ slowWeight z v)
def scaledLogDerivScaleRatio (z v : ℂ) : ℝ := lengthScale z * ((doubledLengthScale z)⁻¹ * fderiv ℝ doubledLengthScale z v - (lengthScale z)⁻¹ * fderiv ℝ lengthScale z v)
def scaledDerivLogCoefficientRatio (D : CouplingPath) (s : ℝ) (z v : ℂ) : ℝ := lengthScale z * fderiv ℝ (fun x => logCoefficientRatio D (s, x)) z v

theorem slowWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem partialLogDeriv_eq_fderiv_of_eq_exp {f G : ℂ → ℝ} {z : ℂ} (hz : z ∈ originComplement) (hf : ∀ x ∈ originComplement, f x = Real.exp (G x))
    (hG : DifferentiableAt ℝ G z) (j : Fin 2) : partialLogDeriv f z j = fderiv ℝ G z (coordDirection j) := by
  have he : f =ᶠ[𝓝 z] fun x => Real.exp (G x) := Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) hf
  unfold partialLogDeriv
  rw [he.fderiv_eq, (hG.hasFDerivAt.exp).fderiv, hf z hz]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

section
variable [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem contDiff_logCoefficientRatio : ContDiff ℝ ∞ (logCoefficientRatio D) := by
  unfold logCoefficientRatio
  refine ((contDiff_logOneAddCutoffCoshSubOne hD _).add (contDiff_logOneAddCutoffCoshSubOne hD _)).sub (ContDiff.log ?_ fun q => (slowWeight_pos q.2).ne')
  exact (Real.contDiff_cosh.comp (Complex.reCLM.contDiff.comp contDiff_snd)).mul
    (Real.contDiff_cosh.comp (Complex.imCLM.contDiff.comp contDiff_snd))
theorem logCoefficientRatio_eq_zero_of_one_le_norm (t : ℝ) {x : ℂ} (hx : 1 ≤ ‖x‖) : logCoefficientRatio D (t, x) = 0 := by
  simp [logCoefficientRatio, logOneAddCutoffCoshSubOne, coshWeight, (cutoff_mem_unitInterval_and_support x).2.2.2 hx, Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
theorem lengthScale_mul_fderiv_logWeight (a s : ℝ) {z : ℂ} (hz : z ∈ originComplement) (v : ℂ) : DifferentiableAt ℝ (logWeight D a s) z ∧
    lengthScale z * fderiv ℝ (logWeight D a s) z v = -(3 / 2) * scaledLogDerivSlowWeight z v + a * scaledLogDerivScaleRatio z v + 1 / 2 * scaledDerivLogCoefficientRatio D s z v := by
  have dρ := differentiableAt_of_contDiffOn_puncturedPlane isWeight_slowWeight.contDiffOn hz
  have dl := differentiableAt_of_contDiffOn_puncturedPlane isWeight_lengthScale.contDiffOn hz
  have dl1 := differentiableAt_of_contDiffOn_puncturedPlane isWeight_doubledLengthScale.contDiffOn hz
  have dK : DifferentiableAt ℝ (fun x => logCoefficientRatio D (s, x)) z :=
    ((contDiff_logCoefficientRatio hD).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z
  have hG := (((dρ.hasFDerivAt.log (baseWeight_pos z).ne').const_mul (-(3 / 2 : ℝ))).add
    (((dl1.hasFDerivAt.log (weights_neg_and_doubledLengthScale_bounds z).2.2.2.1.ne').sub (dl.hasFDerivAt.log (lengthScale_slowWeight_bounds z).1.ne')).const_mul a)).add
    (dK.hasFDerivAt.const_mul (1 / 2 : ℝ))
  have hG' : HasFDerivAt (logWeight D a s) _ z := hG
  refine ⟨hG'.differentiableAt, ?_⟩
  rw [hG'.fderiv]
  simp only [scaledLogDerivSlowWeight, scaledLogDerivScaleRatio, scaledDerivLogCoefficientRatio, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    smul_eq_mul]
  ring
end
end ModelOperatorWeights
end MonopoleEquations
