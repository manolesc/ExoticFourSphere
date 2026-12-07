import MonopoleEquations.BubblingCompactness.ParallelTransportIntegralEquation
open scoped ContDiff Topology Quaternion
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportIntegralEquation

variable {r s : ℕ}

def rescaledCoeff (b : ℝ × RealFourSpace → InfinitesimalGaugeAlgebra r s) (z : ℝ × (ℝ × RealFourSpace)) : GaugeAmbientAlgebra r s :=
  z.2.1 • InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (z.2.1 * z.1, z.2.2))

def rescaledCoeffPath (b : ℝ × RealFourSpace → InfinitesimalGaugeAlgebra r s) (p : ℝ × RealFourSpace) : UnitIntervalPathSpace r s := curryOnUnitInterval (rescaledCoeff b) p

def unitIntervalOne : unitInterval := ⟨1, unitInterval.one_mem⟩

def transportAtOne (b : ℝ × RealFourSpace → InfinitesimalGaugeAlgebra r s) (p : ℝ × RealFourSpace) : GaugeAmbientAlgebra r s := integralEquationSolution (rescaledCoeffPath b p) unitIntervalOne

variable {U : Set RealFourSpace} {b : ℝ × RealFourSpace → InfinitesimalGaugeAlgebra r s}

theorem contDiffOn_rescaledCoeff (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (rescaledCoeff b) (univ ×ˢ (univ ×ˢ U)) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × RealFourSpace) => b (z.2.1 * z.1, z.2.2))
      (univ ×ˢ (univ ×ˢ U)) :=
    hb.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × RealFourSpace) => (z.2.1 * z.1, z.2.2))).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2.2⟩)
  exact (contDiff_fst.comp contDiff_snd).contDiffOn.smul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn h1)

theorem rescaledCoeffPath_apply (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {t : ℝ} {x : RealFourSpace} (hx : x ∈ U)
    (σ : unitInterval) : rescaledCoeffPath b (t, x) σ = t • InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (t * σ.1, x)) :=
  curryOnUnitInterval_apply (contDiffOn_rescaledCoeff hb).continuousOn (⟨mem_univ _, hx⟩ : (t, x) ∈ univ ×ˢ U) σ

theorem extendToReal_rescaledCoeffPath (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {t : ℝ} {x : RealFourSpace} (hx : x ∈ U) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : extendToReal (rescaledCoeffPath b (t, x)) τ = t • InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (t * τ, x)) := by
  rw [extendToReal_of_mem_Icc _ hτ, rescaledCoeffPath_apply hb hx]

theorem contDiffOn_transportAtOne (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (transportAtOne b) (univ ×ˢ U) := by
  have hV : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have hβ : ContDiffOn ℝ ∞ (rescaledCoeffPath b) (univ ×ˢ U) := contDiffOn_curryOnUnitInterval hV (contDiffOn_rescaledCoeff hb)
  intro p hp
  have hK : ContDiffAt ℝ ∞ (fun p => 1 - mulPrimitiveOperator (rescaledCoeffPath b p)) p :=
    contDiffAt_const.sub (mulPrimitiveOperator.contDiff.contDiffAt.comp p (hβ.contDiffAt (hV.mem_nhds hp)))
  have hR : ContDiffAt ℝ ∞ Ring.inverse (1 - mulPrimitiveOperator (rescaledCoeffPath b p)) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) (isUnit_one_sub_mulPrimitiveOperator (rescaledCoeffPath b p)).unit
    rwa [IsUnit.unit_spec] at this
  have hI := hR.comp p hK
  have := ((ContinuousMap.evalCLM ℝ unitIntervalOne).contDiff.comp
    ((ContinuousLinearMap.apply ℝ (UnitIntervalPathSpace r s) (1 : UnitIntervalPathSpace r s)).contDiff)).contDiffAt.comp p hI
  exact this.contDiffWithinAt

theorem transportAtOne_zero (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U) : transportAtOne b (0, x) = 1 := by
  have h0 : rescaledCoeffPath b (0, x) = 0 := by
    ext1 σ; rw [rescaledCoeffPath_apply hb hx]; simp
  have h1 : (1 : UnitIntervalPathSpace r s) = 1 + mulPrimitiveOperator (rescaledCoeffPath b (0, x)) 1 := by rw [h0, map_zero]; simp
  rw [transportAtOne, ← eq_integralEquationSolution h1]; rfl

theorem transportAtOne_mul_eq_integralEquationSolution (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U) (t : ℝ)
    (c : unitInterval) : transportAtOne b (t * c.1, x) = integralEquationSolution (rescaledCoeffPath b (t, x)) c := by
  set φ := integralEquationSolution (rescaledCoeffPath b (t, x))
  have hm : ∀ σ : unitInterval, c.1 * σ.1 ∈ unitInterval := fun σ =>
    ⟨mul_nonneg c.2.1 σ.2.1, mul_le_one₀ c.2.2 σ.2.1 σ.2.2⟩
  let ψ : UnitIntervalPathSpace r s := ⟨fun σ => φ ⟨c.1 * σ.1, hm σ⟩, φ.continuous.comp (by fun_prop)⟩
  have hψ : ψ = 1 + mulPrimitiveOperator (rescaledCoeffPath b (t * c.1, x)) ψ := by
    ext1 σ
    have e1 : ψ σ = φ ⟨c.1 * σ.1, hm σ⟩ := rfl
    rw [e1, ContinuousMap.add_apply, ContinuousMap.one_apply, mulPrimitiveOperator_apply]
    conv_lhs => rw [show φ = 1 + mulPrimitiveOperator (rescaledCoeffPath b (t, x)) φ from integralEquationSolution_eq _]
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, mulPrimitiveOperator_apply]
    congr 1
    simp only
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := σ.1)
      (fun τ => extendToReal φ τ * extendToReal (rescaledCoeffPath b (t, x)) τ) c.1
    rw [mul_zero] at hs
    rw [← hs, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le σ.2.1] at hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans σ.2.2⟩
    have hu2 : c.1 * u ∈ Icc (0 : ℝ) 1 := hm ⟨u, hu1⟩
    simp only
    rw [extendToReal_rescaledCoeffPath hb hx hu1, extendToReal_rescaledCoeffPath hb hx hu2, extendToReal_of_mem_Icc _ hu1, extendToReal_of_mem_Icc _ hu2]
    have e2 : ψ ⟨u, hu1⟩ = φ ⟨c.1 * u, hu2⟩ := rfl
    rw [e2, mul_smul_comm, mul_smul_comm, smul_smul, mul_comm c.1 t, ← mul_assoc]
  have := DFunLike.congr_fun (eq_integralEquationSolution hψ) unitIntervalOne
  rw [transportAtOne, ← this]
  show φ _ = φ _
  congr 1; ext; simp [unitIntervalOne]

end ParallelTransportIntegralEquation
end MonopoleEquations
