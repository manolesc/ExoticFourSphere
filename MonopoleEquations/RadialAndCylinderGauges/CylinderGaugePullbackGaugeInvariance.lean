import MonopoleEquations.RadialAndCylinderGauges.CylinderGaugePullbackWeightedBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology ComplexConjugate
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

theorem torusVector_inr_eq_of_gaugeAction (hW : WeightedVariationCharacterization) (hGF : GaugeActionCoordFormulas) (hFC : AwayFromOriginCalculus) (hA : FrameChangeActionProperties) (hCZ : CylinderCoverProperties)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y y' : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hc : WeightedConfiguration τ y c) (hc' : WeightedConfiguration τ y' c') (hg : IsSmoothUnitaryGauge puncturedPlane g) (hE : IsNegationEquivariant g)
    (hrel : ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) (b : Fin 2) : torusVector y (.inr b) = torusVector y' (.inr b) := by
  obtain ⟨hcs, -, -, -, hFt, hFh, -, -, -, -, -, -, -, -, C, -, hC⟩ := (hW τ hτ).2.2 y c hc
  obtain ⟨hcs', -, -, -, hFt', hFh', -, -, -, -, -, -, -, -, C', -, hC'⟩ := (hW τ hτ).2.2 y' c' hc'
  have hGd := contDiff_expPullback hg
  have hGD : Differentiable ℝ (expPullback g) := hGd.differentiable (by simp)
  have hGu : ∀ w, expPullback g w ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w => (isSmoothUnitaryGauge_expPullback hg).mem_unitary w trivial
  have hR := deriv_expPullback_eq_of_gaugeAction hGF hCZ hτ hcs hg hrel
  let P : GaugeAmbientAlgebra 2 2 →L[ℝ] ℂ := (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)
  let u : ℂ → ℂ := fun w => P (expPullback g w)
  have hPu : ∀ w, u w = (expPullback g w).2 b := fun w => rfl
  have hu : ContDiff ℝ ∞ u := P.contDiff.comp hGd
  have hun : ∀ w, ‖u w‖ = 1 := fun w => ((MonopoleEquations.mem_unitary_iff _).1 (hGu w)).2 b
  have hcx : ∀ x : ℝ, (⟨0, x⟩ : ℂ) = (x : ℂ) * Complex.I := fun x => by apply Complex.ext <;> simp
  let αs : ℂ → ℝ := fun w => potentialRe (cylinderMetric τ) (toCylinderFrame c) w (.inr b) - potentialRe (cylinderMetric τ) (toCylinderFrame c') w (.inr b)
  let αθ : ℂ → ℝ := fun w => potentialIm (cylinderMetric τ) (toCylinderFrame c) w (.inr b) - potentialIm (cylinderMetric τ) (toCylinderFrame c') w (.inr b)
  have hdt : ∀ w, derivAlongReal u w = u w * ((αs w : ℂ) * Complex.I) := by
    intro w
    have : derivAlongReal u w = (derivAlongReal (expPullback g) w).2 b := fderiv_continuousLinearMap_comp_apply P hGD w 1
    rw [this, (hR w).1]
    simp only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply, InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd, hcx, hPu, αs]
    push_cast; ring
  have hdh : ∀ w, derivAlongImag u w = u w * ((αθ w : ℂ) * Complex.I) := by
    intro w
    have : derivAlongImag u w = (derivAlongImag (expPullback g) w).2 b := fderiv_continuousLinearMap_comp_apply P hGD w Complex.I
    rw [this, (hR w).2]
    simp only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply, InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd, hcx, hPu, αθ]
    push_cast; ring
  have hper : ∀ w, u (w + Real.pi * Complex.I) = u w := by
    intro w; simp only [hPu]; rw [expPullback_add_piMulI hA hE]; simp [imaginaryUnitGauge]
  have hconst := integral_derivAlongImag_mul_conj_eq hu hper αs αθ hdt hdh
  have hint : ∀ w, derivAlongImag u w * conj (u w) = (αθ w : ℂ) * Complex.I := by
    intro w
    rw [hdh w]
    calc u w * ((αθ w : ℂ) * Complex.I) * conj (u w) = ((αθ w : ℂ) * Complex.I) * (u w * conj (u w)) := by ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hun]; simp
  let Ψ : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..Real.pi,
    derivAlongImag u ((s : ℂ) + θ * Complex.I) * conj (u ((s : ℂ) + θ * Complex.I))
  have hΨ : ∀ s, Ψ s = ∫ θ in (0 : ℝ)..Real.pi, (αθ ((s : ℂ) + θ * Complex.I) : ℂ) * Complex.I := by
    intro s; simp only [Ψ, hint]
  have hcont : ∀ s : ℝ, Continuous fun θ : ℝ => (αθ ((s : ℂ) + θ * Complex.I) : ℂ) * Complex.I := by
    intro s
    have hd : Continuous (derivAlongImag u) := (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    have : Continuous fun θ : ℝ => derivAlongImag u ((s : ℂ) + θ * Complex.I) * conj (u ((s : ℂ) + θ * Complex.I)) :=
      (hd.comp (by fun_prop)).mul (Complex.continuous_conj.comp (hu.continuous.comp (by fun_prop)))
    simpa only [hint] using this
  set d : ℝ := torusVector y' (.inr b) - torusVector y (.inr b)
  have htip : ∀ s ≤ (-2 : ℝ), ‖Ψ 0 - (Real.pi : ℂ) * ((d : ℂ) * Complex.I)‖ ≤
      ((C 0 + C' 0) * Real.pi) * Real.exp ((1 / 10) * s) := by
    intro s hs
    have e0 : Ψ 0 = Ψ s := hconst 0 s
    rw [e0, hΨ s]
    have e1 : (Real.pi : ℂ) * ((d : ℂ) * Complex.I) = ∫ θ in (0 : ℝ)..Real.pi, (d : ℂ) * Complex.I := by
      rw [intervalIntegral.integral_const]; simp [Complex.real_smul]
    rw [e1, ← intervalIntegral.integral_sub ((hcont s).intervalIntegrable _ _) intervalIntegrable_const]
    have hb : ∀ θ ∈ Set.uIoc (0 : ℝ) Real.pi, ‖(αθ ((s : ℂ) + θ * Complex.I) : ℂ) * Complex.I - (d : ℂ) * Complex.I‖ ≤
        (C 0 + C' 0) * Real.exp ((1 / 10) * s) := by
      intro θ _
      set w : ℂ := (s : ℂ) + θ * Complex.I
      have hw : w.re = s := by simp [w]
      have k1 := hC 0 w (by rw [hw]; exact hs)
      have k2 := hC' 0 w (by rw [hw]; exact hs)
      simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, hw] at k1 k2
      have m1 := abs_apply_le_norm (potentialIm (cylinderMetric τ) (toCylinderFrame c) w + torusVector y) (.inr b)
      have m2 := abs_apply_le_norm (potentialIm (cylinderMetric τ) (toCylinderFrame c') w + torusVector y') (.inr b)
      have : (αθ w : ℂ) * Complex.I - (d : ℂ) * Complex.I = (((αθ w - d : ℝ)) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have : αθ w - d = (potentialIm (cylinderMetric τ) (toCylinderFrame c) w + torusVector y) (.inr b) - (potentialIm (cylinderMetric τ) (toCylinderFrame c') w + torusVector y') (.inr b) := by
        simp only [αθ, d, PiLp.add_apply]; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos Real.pi_pos] at this
    linarith
  have hΨ0 : Ψ 0 = (Real.pi : ℂ) * ((d : ℂ) * Complex.I) := by
    have := le_zero_of_forall_le_mul_exp htip
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have ht := contDiffOn_potentialRe_and_potentialIm hτ hcs
  have ht' := contDiffOn_potentialRe_and_potentialIm hτ hcs'
  set φ : ℂ → GaugeAlgebra × GaugeAlgebra := fun z => (potentialRe (warpedMetric τ) c z - potentialRe (warpedMetric τ) c' z, potentialIm (warpedMetric τ) c z - potentialIm (warpedMetric τ) c' z)
  have hφs : ContDiffOn ℝ ∞ φ puncturedPlane := (ht.1.sub ht'.1).prodMk (ht.2.sub ht'.2)
  have hφF : AllDerivsWeightedL2AwayFromOrigin φ := allDerivsWeightedL2AwayFromOrigin_prodMk hFC (ht.1.sub ht'.1) (allDerivsWeightedL2AwayFromOrigin_sub hFC ht.1 hFt ht'.1 hFt')
    (ht.2.sub ht'.2) (allDerivsWeightedL2AwayFromOrigin_sub hFC ht.2 hFh ht'.2 hFh')
  obtain ⟨r, hr, hlim⟩ := ((hFC (GaugeAlgebra × GaugeAlgebra) (GaugeAlgebra × GaugeAlgebra) (GaugeAlgebra × GaugeAlgebra)).1 φ hφs hφF).2.2.2.2.2.2.2.2
  have hfar : ∀ n, 0 < r n → ‖Ψ 0‖ ≤ 2 * (r n * ∫ θ in (0 : ℝ)..Real.pi,
      ‖φ (r n * Complex.exp (θ * Complex.I))‖) := by
    intro n hrn
    have e0 : Ψ 0 = Ψ (Real.log (r n)) := hconst 0 _
    rw [e0, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hφc : Continuous fun θ : ℝ => ‖φ (r n * Complex.exp (θ * Complex.I))‖ :=
      (hφs.continuousOn.comp_continuous (by fun_prop) fun θ =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 hrn.ne') (Complex.exp_ne_zero _)).norm
    refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le (ae_of_all _ fun θ _ => ?_)
      ((continuous_const.mul (continuous_const.mul hφc)).intervalIntegrable _ _)
    rw [hint, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact component_bound_polar_of_large_radius hCZ τ b (r n) θ hrn
  have hlim2 := hlim.const_mul 2
  rw [mul_zero] at hlim2
  have hle : ‖Ψ 0‖ ≤ 0 := ge_of_tendsto hlim2
    ((hr.eventually_gt_atTop 0).mono fun n hn => hfar n hn)
  have h0 : (Real.pi : ℂ) * ((d : ℂ) * Complex.I) = 0 := by rw [← hΨ0]; exact norm_le_zero_iff.1 hle
  have hd0 : d = 0 := by
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
  simp only [d] at hd0
  linarith

end CylinderGaugePullback
end MonopoleEquations
