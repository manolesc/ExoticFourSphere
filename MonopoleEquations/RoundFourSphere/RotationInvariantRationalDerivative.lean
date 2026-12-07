import MonopoleEquations.RoundFourSphere.SelfDualComponentNonvanishing
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
open QuaternionPolarRotation

theorem positiveEnergyExistsRationalRotationDeriv_of_rotationInvariant [Fact RotationInvariantConnectionEnergyZero] : PositiveEnergyExistsRationalRotationDeriv := by
  intro r s v hv hm
  obtain ⟨hsm, hrig⟩ := (Fact.out : RotationInvariantConnectionEnergyZero) r s v hv
  have hopen : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hfd : ContinuousOn (fderiv ℝ v.framedAntiSelfDualFieldStrength) {0}ᶜ := hsm.continuousOn_fderiv_of_isOpen hopen (by simp)
  obtain ⟨y, hy, hPy⟩ : ∃ y : RealFourSpace, y ≠ 0 ∧ fderiv ℝ v.framedAntiSelfDualFieldStrength y (leftRightMulCLM (imaginaryUnits 0) 1 y) ≠ 0 := by
    by_contra H
    push Not at H
    have hI : imaginaryUnits 0 ≠ 0 := by
      intro h0; have := congrArg (fun q : ℍ => q.imI) h0; simp [imaginaryUnits] at this
    exact hm.ne' (hrig (imaginaryUnits 0) hI (imaginaryUnits_re 0) H)
  have hPc : ContinuousAt (fun y => fderiv ℝ v.framedAntiSelfDualFieldStrength y (leftRightMulCLM (imaginaryUnits 0) 1 y)) y :=
    (hfd.continuousAt (hopen.mem_nhds hy)).clm_apply (leftRightMulCLM (imaginaryUnits 0) 1).continuous.continuousAt
  obtain ⟨h, ρ, hh, hρ, hP⟩ := exists_rat_radius_apply_ne_zero _ y hy hPc hPy
  set z : RealFourSpace := EuclideanSpace.single 0 (ρ : ℝ) with hzdef
  obtain ⟨b, hb⟩ := exists_imaginaryUnits_apply_ne_zero h hh (fderiv ℝ v.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 z)) z hP
  obtain ⟨a, α, hab⟩ := exists_component_ne_zero hb
  set φ : ℝ → ℝ := fun σ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (h * NormedSpace.exp (σ • imaginaryUnits b)) 1 z) a α with hφdef
  have hz : z ≠ 0 := by
    intro h0
    have := congrArg (fun w : RealFourSpace => w 0) h0
    simp [hzdef] at this
    exact hρ.ne' this
  set γ : ℝ → RealFourSpace := fun σ => Real.cos σ • leftRightMulCLM h 1 z + Real.sin σ • leftRightMulCLM (h * imaginaryUnits b) 1 z with hγdef
  have hγ : ∀ σ, leftRightMulCLM (h * NormedSpace.exp (σ • imaginaryUnits b)) 1 z = γ σ := leftRightMulCLM_mul_exp_smul_imaginaryUnits h b z
  have hγne : ∀ σ, γ σ ≠ 0 := by
    intro σ he
    have := norm_leftRightMulCLM_one_apply (h * NormedSpace.exp (σ • imaginaryUnits b)) z
    rw [hγ, he, norm_zero, norm_mul, hh, norm_exp_smul_imaginaryUnits] at this
    exact hz (norm_eq_zero.1 (by linarith))
  have hφγ : φ = fun σ => selfDualComponent a α (v.framedAntiSelfDualFieldStrength (γ σ)) := by
    funext σ; simp only [hφdef, hγ, selfDualComponent_apply]
  have hγs : ContDiff ℝ ∞ γ := by
    rw [hγdef]; fun_prop
  have hφs : ContDiff ℝ ∞ φ := by
    rw [hφγ]
    refine (selfDualComponent a α).contDiff.comp ?_
    rw [contDiff_iff_contDiffAt]
    intro σ
    exact (hsm.contDiffAt (hopen.mem_nhds (hγne σ))).comp σ hγs.contDiffAt
  have hd0 : HasDerivAt φ (fderiv ℝ v.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 z) (leftRightMulCLM (h * imaginaryUnits b) 1 z) a α) 0 := by
    have hγd : HasDerivAt γ (-Real.sin 0 • leftRightMulCLM h 1 z + Real.cos 0 • leftRightMulCLM (h * imaginaryUnits b) 1 z) 0 :=
      ((Real.hasDerivAt_cos 0).smul_const _).add ((Real.hasDerivAt_sin 0).smul_const _)
    have hγ0 : γ 0 = leftRightMulCLM h 1 z := by simp [hγdef]
    have hF : HasFDerivAt v.framedAntiSelfDualFieldStrength (fderiv ℝ v.framedAntiSelfDualFieldStrength (γ 0)) (γ 0) :=
      ((hsm.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds (hγne 0))).hasFDerivAt
    have := (selfDualComponent a α).hasFDerivAt.comp_hasDerivAt 0 (hF.comp_hasDerivAt 0 hγd)
    have hφγ' : φ = ⇑(selfDualComponent a α) ∘ v.framedAntiSelfDualFieldStrength ∘ γ := hφγ
    rw [hφγ']
    rw [hγ0] at this
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at this
    exact this
  obtain ⟨σ₀, q, hq, hdq⟩ := exists_rat_value_deriv_ne_zero φ (hφs.of_le (by simp)) (hd0.deriv ▸ hab)
  refine ⟨h * NormedSpace.exp (σ₀ • imaginaryUnits b), ρ, q, a, α, by rw [norm_mul, hh, norm_exp_smul_imaginaryUnits, one_mul], hρ,
    hq, b, ?_⟩
  have hfun : (fun σ : ℝ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (h * NormedSpace.exp (σ₀ • imaginaryUnits b) * NormedSpace.exp (σ • imaginaryUnits b)) 1
      (EuclideanSpace.single 0 (ρ : ℝ))) a α) = fun σ => φ (σ₀ + σ) := by
    funext σ; simp only [hφdef, mul_assoc, ← exp_add_smul_imaginaryUnits, hzdef]
  rw [hfun, deriv_comp_const_add, add_zero]
  exact hdq

instance instFactPositiveEnergyExistsRationalRotationDeriv [Fact RotationInvariantConnectionEnergyZero] : Fact PositiveEnergyExistsRationalRotationDeriv := ⟨positiveEnergyExistsRationalRotationDeriv_of_rotationInvariant⟩

end MonopoleEquations
