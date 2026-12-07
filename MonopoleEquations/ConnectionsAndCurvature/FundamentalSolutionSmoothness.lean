import MonopoleEquations.ConnectionsAndCurvature.LinearODEFundamentalSolution
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LinearODEFundamentalSolution

open ParallelTransportIntegralEquation

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def rescaledCoeff (L : ℝ × RealFourSpace → R) (z : ℝ × (ℝ × RealFourSpace)) : R := z.2.1 • L (z.2.1 * z.1, z.2.2)

def rescaledCoeffPath (L : ℝ × RealFourSpace → R) (p : ℝ × RealFourSpace) : UnitIntervalContinuousMap R := curryOnUnitInterval (rescaledCoeff L) p

def unitIntervalOne : unitInterval := ⟨1, unitInterval.one_mem⟩

def fundamentalSolutionValue (L : ℝ × RealFourSpace → R) (p : ℝ × RealFourSpace) : R := fundamentalSolution (rescaledCoeffPath L p) unitIntervalOne

variable {U : Set RealFourSpace} {L : ℝ × RealFourSpace → R}

theorem contDiffOn_rescaledCoeff (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (rescaledCoeff L) (univ ×ˢ (univ ×ˢ U)) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × RealFourSpace) => L (z.2.1 * z.1, z.2.2))
      (univ ×ˢ (univ ×ˢ U)) :=
    hL.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × RealFourSpace) => (z.2.1 * z.1, z.2.2))).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2.2⟩)
  exact (contDiff_fst.comp contDiff_snd).contDiffOn.smul h1

theorem rescaledCoeffPath_apply (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) {t : ℝ} {x : RealFourSpace} (hx : x ∈ U)
    (σ : unitInterval) : rescaledCoeffPath L (t, x) σ = t • L (t * σ.1, x) :=
  curryOnUnitInterval_apply (contDiffOn_rescaledCoeff hL).continuousOn (⟨mem_univ _, hx⟩ : (t, x) ∈ univ ×ˢ U) σ

theorem extendByConst_rescaledCoeffPath (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) {t : ℝ} {x : RealFourSpace} (hx : x ∈ U) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : extendByConst (rescaledCoeffPath L (t, x)) τ = t • L (t * τ, x) := by
  rw [extendByConst_of_mem_Icc _ hτ, rescaledCoeffPath_apply hL hx]

theorem contDiffOn_fundamentalSolutionValue (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fundamentalSolutionValue L) (univ ×ˢ U) := by
  have hV : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have hβ : ContDiffOn ℝ ∞ (rescaledCoeffPath L) (univ ×ˢ U) := contDiffOn_curryOnUnitInterval hV (contDiffOn_rescaledCoeff hL)
  intro p hp
  have hK : ContDiffAt ℝ ∞ (fun p => 1 - primitiveMulCLM (rescaledCoeffPath L p)) p :=
    contDiffAt_const.sub ((primitiveMulCLM (R := R)).contDiff.contDiffAt.comp p (hβ.contDiffAt (hV.mem_nhds hp)))
  have hR : ContDiffAt ℝ ∞ Ring.inverse (1 - primitiveMulCLM (rescaledCoeffPath L p)) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) (isUnit_one_sub_primitiveMulCLM (rescaledCoeffPath L p)).unit
    rwa [IsUnit.unit_spec] at this
  have hI := hR.comp p hK
  have := ((ContinuousMap.evalCLM ℝ unitIntervalOne).contDiff.comp
    ((ContinuousLinearMap.apply ℝ (UnitIntervalContinuousMap R) (1 : UnitIntervalContinuousMap R)).contDiff)).contDiffAt.comp p hI
  exact this.contDiffWithinAt

theorem fundamentalSolutionValue_zero (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U) : fundamentalSolutionValue L (0, x) = 1 := by
  have h0 : rescaledCoeffPath L (0, x) = 0 := by
    ext1 σ; rw [rescaledCoeffPath_apply hL hx]; simp
  have h1 : (1 : UnitIntervalContinuousMap R) = 1 + primitiveMulCLM (rescaledCoeffPath L (0, x)) 1 := by rw [h0, map_zero]; simp
  rw [fundamentalSolutionValue, ← eq_fundamentalSolution_of_eq_one_add h1]; rfl

theorem fundamentalSolutionValue_mul_eq (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U) (t : ℝ)
    (c : unitInterval) : fundamentalSolutionValue L (t * c.1, x) = fundamentalSolution (rescaledCoeffPath L (t, x)) c := by
  set φ := fundamentalSolution (rescaledCoeffPath L (t, x))
  have hm : ∀ σ : unitInterval, c.1 * σ.1 ∈ unitInterval := fun σ =>
    ⟨mul_nonneg c.2.1 σ.2.1, mul_le_one₀ c.2.2 σ.2.1 σ.2.2⟩
  let ψ : UnitIntervalContinuousMap R := ⟨fun σ => φ ⟨c.1 * σ.1, hm σ⟩, φ.continuous.comp (by fun_prop)⟩
  have hψ : ψ = 1 + primitiveMulCLM (rescaledCoeffPath L (t * c.1, x)) ψ := by
    ext1 σ
    have e1 : ψ σ = φ ⟨c.1 * σ.1, hm σ⟩ := rfl
    rw [e1, ContinuousMap.add_apply, ContinuousMap.one_apply, primitiveMulCLM_apply]
    conv_lhs => rw [show φ = 1 + primitiveMulCLM (rescaledCoeffPath L (t, x)) φ from fundamentalSolution_eq_one_add _]
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, primitiveMulCLM_apply]
    congr 1
    simp only
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := σ.1)
      (fun τ => extendByConst (rescaledCoeffPath L (t, x)) τ * extendByConst φ τ) c.1
    rw [mul_zero] at hs
    rw [← hs, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le σ.2.1] at hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans σ.2.2⟩
    have hu2 : c.1 * u ∈ Icc (0 : ℝ) 1 := hm ⟨u, hu1⟩
    simp only
    rw [extendByConst_rescaledCoeffPath hL hx hu1, extendByConst_rescaledCoeffPath hL hx hu2, extendByConst_of_mem_Icc _ hu1, extendByConst_of_mem_Icc _ hu2]
    have e2 : ψ ⟨u, hu1⟩ = φ ⟨c.1 * u, hu2⟩ := rfl
    rw [e2, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_comm c.1 t, ← mul_assoc]
  have := DFunLike.congr_fun (eq_fundamentalSolution_of_eq_one_add hψ) unitIntervalOne
  rw [fundamentalSolutionValue, ← this]
  show φ _ = φ _
  congr 1; ext; simp [unitIntervalOne]

end LinearODEFundamentalSolution
end MonopoleEquations
