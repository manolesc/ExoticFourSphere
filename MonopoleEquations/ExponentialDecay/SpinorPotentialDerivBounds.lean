import MonopoleEquations.ExponentialDecay.SpinorPotentialSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

section
variable {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}

lemma contDiff_logFirstFiberWarp_and_logSecondFiberWarp (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (logFirstFiberWarp (cylinderMetric τ)) ∧ ContDiff ℝ ∞ (logSecondFiberWarp (cylinderMetric τ)) := by
  have hs := cylinderMetric_isSmoothPositiveOn_univ hC hτ
  exact ⟨(contDiffOn_univ.1 hs.contDiffOn_firstFiberWarp).log (fun w => (hs.fiberWarps_pos w trivial).1.ne'),
    (contDiffOn_univ.1 hs.contDiffOn_secondFiberWarp).log (fun w => (hs.fiberWarps_pos w trivial).2.ne')⟩

lemma contDiff_derivAlong_logFiberWarps (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (derivAlongReal (logFirstFiberWarp (cylinderMetric τ))) ∧ ContDiff ℝ ∞ (derivAlongReal (logSecondFiberWarp (cylinderMetric τ))) ∧
    ContDiff ℝ ∞ (derivAlongImag (logFirstFiberWarp (cylinderMetric τ))) ∧ ContDiff ℝ ∞ (derivAlongImag (logSecondFiberWarp (cylinderMetric τ))) := by
  have h1 := (contDiff_infty_iff_fderiv.1 (contDiff_logFirstFiberWarp_and_logSecondFiberWarp hC hτ).1).2
  have h2 := (contDiff_infty_iff_fderiv.1 (contDiff_logFirstFiberWarp_and_logSecondFiberWarp hC hτ).2).2
  exact ⟨h1.clm_apply contDiff_const, h2.clm_apply contDiff_const, h1.clm_apply contDiff_const,
    h2.clm_apply contDiff_const⟩

lemma derivAlong_logConformalWarpProduct_eq (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {x : ℂ} (hx : x ∈ leftHalfPlane (-1)) :
    derivAlongReal (logConformalWarpProduct (cylinderMetric τ)) x = coneExponent τ + (derivAlongReal (logFirstFiberWarp (cylinderMetric τ)) x + derivAlongReal (logSecondFiberWarp (cylinderMetric τ)) x) ∧
    derivAlongImag (logConformalWarpProduct (cylinderMetric τ)) x = derivAlongImag (logFirstFiberWarp (cylinderMetric τ)) x + derivAlongImag (logSecondFiberWarp (cylinderMetric τ)) x := by
  have hs := cylinderMetric_isSmoothPositiveOn_univ hC hτ
  have hev : logConformalWarpProduct (cylinderMetric τ) =ᶠ[𝓝 x] fun w => coneExponent τ * w.re + (logFirstFiberWarp (cylinderMetric τ) w + logSecondFiberWarp (cylinderMetric τ) w) := by
    refine Filter.eventually_of_mem ((isOpen_leftHalfPlane _).mem_nhds hx) fun w hw => ?_
    have hw' : w.re ≤ -1 := le_of_lt hw
    simp only [logConformalWarpProduct, logFirstFiberWarp, logSecondFiberWarp, WarpedMetric.fiberWarpProduct]
    rw [(hC.1 τ hτ).2 w hw', Real.log_mul (hs.fiberWarps_pos w trivial).1.ne' (hs.fiberWarps_pos w trivial).2.ne']
  have hP := ((contDiff_logFirstFiberWarp_and_logSecondFiberWarp hC hτ).1.differentiable (by simp) x).hasFDerivAt
  have hQ := ((contDiff_logFirstFiberWarp_and_logSecondFiberWarp hC hτ).2.differentiable (by simp) x).hasFDerivAt
  have hR := (Complex.reCLM.hasFDerivAt (x := x)).const_mul (coneExponent τ)
  have hF := hR.add (hP.add hQ)
  have hfd : fderiv ℝ (logConformalWarpProduct (cylinderMetric τ)) x = _ := hev.fderiv_eq.trans hF.fderiv
  constructor
  · simp only [derivAlongReal]; rw [hfd]; simp
  · simp only [derivAlongImag]; rw [hfd]; simp

lemma exists_bound_iteratedFDerivNorm_derivAlong_logConformalWarpProduct (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ K, ∀ w : ℂ, w.re < -1 → iteratedFDerivNorm n (derivAlongReal (logConformalWarpProduct (cylinderMetric τ))) w ≤ K ∧ iteratedFDerivNorm n (derivAlongImag (logConformalWarpProduct (cylinderMetric τ))) w ≤ K := by
  obtain ⟨Cl, hCl⟩ := hC.2.1 n
  obtain ⟨-, hκ2⟩ := two_div_three_le_coneExponent_and_le_one hτ
  obtain ⟨s1, s2, s3, s4⟩ := contDiff_derivAlong_logFiberWarps hC hτ
  refine ⟨1 + 2 * |Cl|, fun w hw => ?_⟩
  have hwU : w ∈ leftHalfPlane (-1) := hw
  have hw0 : w.re ≤ 0 := by linarith
  have hb := hCl τ hτ w hw0
  have he : Cl * Real.exp (2 * w.re) ≤ |Cl| := by
    calc Cl * Real.exp (2 * w.re) ≤ |Cl| * Real.exp (2 * w.re) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |Cl| * 1 := mul_le_mul_of_nonneg_left (by rw [Real.exp_le_one_iff]; linarith) (abs_nonneg _)
      _ = |Cl| := mul_one _
  have n1 : 0 ≤ iteratedFDerivNorm n (derivAlongReal (logFirstFiberWarp (cylinderMetric τ))) w := norm_nonneg _
  have n2 : 0 ≤ iteratedFDerivNorm n (derivAlongImag (logFirstFiberWarp (cylinderMetric τ))) w := norm_nonneg _
  have n3 : 0 ≤ iteratedFDerivNorm n (derivAlongReal (logSecondFiberWarp (cylinderMetric τ))) w := norm_nonneg _
  have n4 : 0 ≤ iteratedFDerivNorm n (derivAlongImag (logSecondFiberWarp (cylinderMetric τ))) w := norm_nonneg _
  have hκ0 : |coneExponent τ| ≤ 1 := by rw [abs_of_pos (by linarith [(two_div_three_le_coneExponent_and_le_one hτ).1])]; exact hκ2
  constructor
  · have eq : Set.EqOn (derivAlongReal (logConformalWarpProduct (cylinderMetric τ))) (fun x => coneExponent τ + (derivAlongReal (logFirstFiberWarp (cylinderMetric τ)) x + derivAlongReal (logSecondFiberWarp (cylinderMetric τ)) x)) (leftHalfPlane (-1)) :=
      fun x hx => (derivAlong_logConformalWarpProduct_eq hC hτ hx).1
    rw [iteratedFDerivNorm_eq_of_eqOn (isOpen_leftHalfPlane _) eq hwU]
    have a1 := iteratedFDerivNorm_add_le (x := w) (n := n) (F := fun _ => coneExponent τ)
      (G := fun x => derivAlongReal (logFirstFiberWarp (cylinderMetric τ)) x + derivAlongReal (logSecondFiberWarp (cylinderMetric τ)) x) contDiffAt_const
      ((s1.add s2).contDiffAt.of_le (natCast_le_infty n))
    have a2 := iteratedFDerivNorm_add_le (x := w) (n := n) (s1.contDiffAt.of_le (natCast_le_infty n)) (s2.contDiffAt.of_le (natCast_le_infty n))
    have a3 := iteratedFDerivNorm_const_le (coneExponent τ) n w
    rw [Real.norm_eq_abs] at a3
    linarith
  · have eq : Set.EqOn (derivAlongImag (logConformalWarpProduct (cylinderMetric τ))) (fun x => derivAlongImag (logFirstFiberWarp (cylinderMetric τ)) x + derivAlongImag (logSecondFiberWarp (cylinderMetric τ)) x) (leftHalfPlane (-1)) :=
      fun x hx => (derivAlong_logConformalWarpProduct_eq hC hτ hx).2
    rw [iteratedFDerivNorm_eq_of_eqOn (isOpen_leftHalfPlane _) eq hwU]
    have a2 := iteratedFDerivNorm_add_le (x := w) (n := n) (s3.contDiffAt.of_le (natCast_le_infty n)) (s4.contDiffAt.of_le (natCast_le_infty n))
    linarith [abs_nonneg Cl]
end

end SpinorFieldDecay
end MonopoleEquations

namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay
section
variable {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}

def smulRightCLM (c : MatterSpaceEnd) : ℝ →L[ℝ] MatterSpaceEnd := (ContinuousLinearMap.id ℝ ℝ).smulRight c

lemma exists_bound_iteratedFDerivNorm_spinorPotential (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) {CA : ℕ → ℝ}
    (hA : ExpBoundedOnLeftHalfPlane (coneExponent τ) 0 CA (shiftedPotentialIm τ y u)) (n : ℕ) :
    ∃ K, ∀ w : ℂ, w.re < -1 → iteratedFDerivNorm n (spinorPotential τ u) w ≤ K := by
  obtain ⟨K4, hK4, h4⟩ := iteratedFDerivNorm_exp_smul_fiberPotentialCoupling_le hC hτ hu n
  obtain ⟨Kl, hKl⟩ := exists_bound_iteratedFDerivNorm_derivAlong_logConformalWarpProduct hC hτ n
  obtain ⟨hκ1, -⟩ := two_div_three_le_coneExponent_and_le_one hτ
  refine ⟨‖basePotentialCoupling‖ * (|CA n| + ‖torusVector y‖) + ‖smulRightCLM halfIdentity‖ * Kl + ‖smulRightCLM halfImaginaryUnit‖ * Kl + K4, fun w hw => ?_⟩
  have hs := leftHalfPlane_mono (show (-1 : ℝ) ≤ 1 / 2 by norm_num)
  have hwU : w ∈ leftHalfPlane (1 / 2) := hs hw
  have hw' : w.re < -1 := hw
  have hw0 : w.re ≤ 0 := by linarith
  obtain ⟨sdt, sdh⟩ := contDiff_derivAlong_logConformalWarpProduct hC hτ
  set pa : ℂ → MatterSpaceEnd := fun w => basePotentialCoupling (potentialIm (cylinderMetric τ) u w)
  set pb : ℂ → MatterSpaceEnd := fun w => smulRightCLM halfIdentity (derivAlongReal (logConformalWarpProduct (cylinderMetric τ)) w)
  set pc : ℂ → MatterSpaceEnd := fun w => smulRightCLM halfImaginaryUnit (derivAlongImag (logConformalWarpProduct (cylinderMetric τ)) w)
  set pd : ℂ → MatterSpaceEnd := fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • fiberPotentialCoupling (fiberPotentials u w)
  have hZ : spinorPotential τ u = fun w => pa w - pb w + pc w + pd w := by
    funext w; simp [spinorPotential, pa, pb, pc, pd, smulRightCLM]
  have ca : ContDiffAt ℝ n pa w := contDiffAt_of_contDiffOn_leftHalfPlane (basePotentialCoupling.contDiff.comp_contDiffOn (contDiffOn_potentialIm hC hτ hu)) hwU n
  have cb : ContDiffAt ℝ n pb w := ((smulRightCLM halfIdentity).contDiff.comp sdt).contDiffAt.of_le (natCast_le_infty n)
  have cc : ContDiffAt ℝ n pc w := ((smulRightCLM halfImaginaryUnit).contDiff.comp sdh).contDiffAt.of_le (natCast_le_infty n)
  have cd : ContDiffAt ℝ n pd w := contDiffAt_of_contDiffOn_leftHalfPlane (contDiffOn_exp_smul_fiberPotentialCoupling hC hτ hu) hwU n
  rw [hZ]
  have s1 := iteratedFDerivNorm_add_le (ca.sub cb |>.add cc) cd
  have s2 := iteratedFDerivNorm_add_le (ca.sub cb) cc
  have s3 := iteratedFDerivNorm_sub_le ca cb
  have ea : iteratedFDerivNorm n pa w ≤ ‖basePotentialCoupling‖ * (|CA n| + ‖torusVector y‖) := by
    refine (iteratedFDerivNorm_clm_apply_le basePotentialCoupling (contDiffAt_of_contDiffOn_leftHalfPlane (contDiffOn_potentialIm hC hτ hu) hwU n)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hAh : potentialIm (cylinderMetric τ) u = fun w => shiftedPotentialIm τ y u w - torusVector y := funext (potentialIm_cylinderMetric_eq_sub_torusVector τ y u)
    rw [hAh]
    refine (iteratedFDerivNorm_sub_le (contDiffAt_of_contDiffOn_leftHalfPlane (contDiffOn_shiftedPotentialIm hC hτ hu) hwU n) contDiffAt_const).trans ?_
    have h1 : iteratedFDerivNorm n (shiftedPotentialIm τ y u) w ≤ |CA n| := by
      refine (hA n w hw0).trans ?_
      calc CA n * Real.exp (coneExponent τ * w.re) ≤ |CA n| * Real.exp (coneExponent τ * w.re) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |CA n| * 1 := mul_le_mul_of_nonneg_left (by rw [Real.exp_le_one_iff]; nlinarith) (abs_nonneg _)
        _ = |CA n| := mul_one _
    linarith [iteratedFDerivNorm_const_le (torusVector y) n w]
  have eb : iteratedFDerivNorm n pb w ≤ ‖smulRightCLM halfIdentity‖ * Kl :=
    (iteratedFDerivNorm_clm_apply_le (smulRightCLM halfIdentity) (sdt.contDiffAt.of_le (natCast_le_infty n))).trans
      (mul_le_mul_of_nonneg_left (hKl w hw').1 (norm_nonneg _))
  have ec : iteratedFDerivNorm n pc w ≤ ‖smulRightCLM halfImaginaryUnit‖ * Kl :=
    (iteratedFDerivNorm_clm_apply_le (smulRightCLM halfImaginaryUnit) (sdh.contDiffAt.of_le (natCast_le_infty n))).trans
      (mul_le_mul_of_nonneg_left (hKl w hw').2 (norm_nonneg _))
  have ed : iteratedFDerivNorm n pd w ≤ K4 := by
    refine (h4 w hw').trans ?_
    calc K4 * Real.exp (w.re / 2) ≤ K4 * 1 :=
          mul_le_mul_of_nonneg_left (by rw [Real.exp_le_one_iff]; linarith) hK4
      _ = K4 := mul_one _
  linarith
end
end SpinorFieldDecay
end MonopoleEquations
