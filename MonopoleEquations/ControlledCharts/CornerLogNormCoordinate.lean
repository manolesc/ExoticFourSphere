import MonopoleEquations.ControlledCharts.CornerJetBoundVanishingOnFixedPoints
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

theorem smoothStep_and_derivs_eq_zero_of_neg {t : ℝ} (ht : t < 0) : smoothStep t = 0 ∧ deriv smoothStep t = 0 ∧ deriv (deriv smoothStep) t = 0 := by
  have h1 : ∀ s : ℝ, s < 0 → deriv smoothStep s = 0 := by
    intro s hs
    have : smoothStep =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
    rw [this.deriv_eq]; simp
  refine ⟨Real.smoothTransition.zero_of_nonpos ht.le, h1 t ht, ?_⟩
  have : deriv smoothStep =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with r hr; exact h1 r hr
  rw [this.deriv_eq]; simp

theorem derivs_smoothStep_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) : deriv smoothStep t = 0 ∧ deriv (deriv smoothStep) t = 0 := by
  have h1 : ∀ s : ℝ, 1 < s → deriv smoothStep s = 0 := by
    intro s hs
    have : smoothStep =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact Real.smoothTransition.one_of_one_le (le_of_lt hr)
    rw [this.deriv_eq]; simp
  refine ⟨h1 t ht, ?_⟩
  have : deriv smoothStep =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with r hr; exact h1 r hr
  rw [this.deriv_eq]; simp

theorem exists_bound_derivs_smoothStep : ∃ K, 0 ≤ K ∧ ∀ t, |deriv smoothStep t| ≤ K ∧ |deriv (deriv smoothStep) t| ≤ K := by
  have c1 : Continuous (deriv smoothStep) := contDiff_smoothStep.continuous_deriv (by simp)
  have c2 : Continuous (deriv (deriv smoothStep)) :=
    ((contDiff_infty_iff_deriv.mp contDiff_smoothStep).2).continuous_deriv (by simp)
  obtain ⟨K1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨K2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c2.continuousOn
  refine ⟨max (max K1 K2) 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · obtain ⟨-, a, b⟩ := smoothStep_and_derivs_eq_zero_of_neg ht; rw [a, b]; simp
  rcases lt_or_ge 1 t with ht' | ht'
  · obtain ⟨a, b⟩ := derivs_smoothStep_eq_zero_of_one_lt ht'; rw [a, b]; simp
  have e1 := h1 t ⟨ht, ht'⟩; have e2 := h2 t ⟨ht, ht'⟩
  rw [Real.norm_eq_abs] at e1 e2
  exact ⟨le_trans e1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans e2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩

theorem derivs_smoothStep_weighted_bound {K A s3 l : ℝ} (hK : ∀ t, |deriv smoothStep t| ≤ K ∧ |deriv (deriv smoothStep) t| ≤ K) (hK0 : 0 ≤ K)
    (ha : 0 ≤ A + l) (hσ : 0 ≤ A + s3 + 1) :
    |deriv smoothStep (l - s3)| * (A + l) ≤ K * (A + s3 + 1) ∧
      |deriv (deriv smoothStep) (l - s3)| * (A + l) ^ 2 ≤ K * (A + s3 + 1) ^ 2 := by
  rcases lt_or_ge 1 (l - s3) with h | h
  · obtain ⟨a, b⟩ := derivs_smoothStep_eq_zero_of_one_lt h; rw [a, b]; simp only [abs_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  · have hs : A + l ≤ A + s3 + 1 := by linarith
    exact ⟨mul_le_mul (hK _).1 hs ha hK0,
      mul_le_mul (hK _).2 (pow_le_pow_left₀ ha hs 2) (sq_nonneg _) hK0⟩

theorem sq_add_sq_half_inv_mul_eq_div (a b p q : ℝ) (h : a * a + b * b ≠ 0) :
    (1 / 2 * ((a * a + b * b)⁻¹ * (a * p + a * p + (b * q + b * q)))) ^ 2 +
      (1 / 2 * ((a * a + b * b)⁻¹ * (a * -q + a * -q + (b * p + b * p)))) ^ 2 =
      (p * p + q * q) / (a * a + b * b) := by
  set Z := a * a + b * b with hZ
  have e1 : a * p + a * p + (b * q + b * q) = 2 * (a * p + b * q) := by ring
  have e2 : a * -q + a * -q + (b * p + b * p) = 2 * (b * p - a * q) := by ring
  rw [e1, e2]
  have e3 : (a * p + b * q) ^ 2 + (b * p - a * q) ^ 2 = Z * (p * p + q * q) := by rw [hZ]; ring
  field_simp
  nlinarith [e3]

section
variable [Fact OrthogonalComplexStructureFacts]

def logNormCoordinate (h : ComplexTwoSpace →L[ℂ] ℂ) (y : RealFourSpace) : ℝ := Real.log ‖h (realFourSpaceToComplexPair y)‖

def reCoordinateCLM (h : ComplexTwoSpace →L[ℂ] ℂ) : RealFourSpace →L[ℝ] ℝ := Complex.reCLM ∘L (h.restrictScalars ℝ) ∘L (complexPairEquivRealFourSpace.symm : RealFourSpace →L[ℝ] ComplexTwoSpace)
def imCoordinateCLM (h : ComplexTwoSpace →L[ℂ] ℂ) : RealFourSpace →L[ℝ] ℝ := Complex.imCLM ∘L (h.restrictScalars ℝ) ∘L (complexPairEquivRealFourSpace.symm : RealFourSpace →L[ℝ] ComplexTwoSpace)
theorem reCoordinateCLM_apply (h : ComplexTwoSpace →L[ℂ] ℂ) (y : RealFourSpace) : reCoordinateCLM h y = (h (realFourSpaceToComplexPair y)).re := by simp [reCoordinateCLM, complexPairEquivRealFourSpace_symm_apply]
theorem imCoordinateCLM_apply (h : ComplexTwoSpace →L[ℂ] ℂ) (y : RealFourSpace) : imCoordinateCLM h y = (h (realFourSpaceToComplexPair y)).im := by simp [imCoordinateCLM, complexPairEquivRealFourSpace_symm_apply]

theorem logNormCoordinate_eq (h : ComplexTwoSpace →L[ℂ] ℂ) : logNormCoordinate h = fun y => (1 / 2 : ℝ) * Real.log (reCoordinateCLM h y * reCoordinateCLM h y + imCoordinateCLM h y * imCoordinateCLM h y) := by
  funext y
  rw [logNormCoordinate, reCoordinateCLM_apply, imCoordinateCLM_apply, ← Complex.normSq_apply, ← Complex.sq_norm, Real.log_pow]; push_cast; ring

theorem fderiv_logNormCoordinate_apply (h : ComplexTwoSpace →L[ℂ] ℂ) {x : RealFourSpace} (hx : h (realFourSpaceToComplexPair x) ≠ 0) (v : RealFourSpace) :
    fderiv ℝ (logNormCoordinate h) x v = (1 / 2 : ℝ) * ((reCoordinateCLM h x * reCoordinateCLM h x + imCoordinateCLM h x * imCoordinateCLM h x)⁻¹ *
      (reCoordinateCLM h x * reCoordinateCLM h v + reCoordinateCLM h x * reCoordinateCLM h v + (imCoordinateCLM h x * imCoordinateCLM h v + imCoordinateCLM h x * imCoordinateCLM h v))) := by
  have hq : reCoordinateCLM h x * reCoordinateCLM h x + imCoordinateCLM h x * imCoordinateCLM h x ≠ 0 := by
    rw [reCoordinateCLM_apply, imCoordinateCLM_apply, ← Complex.normSq_apply]; exact Complex.normSq_pos.mpr hx |>.ne'
  have d1 := (reCoordinateCLM h).hasFDerivAt (x := x)
  have d2 := (imCoordinateCLM h).hasFDerivAt (x := x)
  have dq : HasFDerivAt (fun y => reCoordinateCLM h y * reCoordinateCLM h y + imCoordinateCLM h y * imCoordinateCLM h y)
      ((reCoordinateCLM h) x • reCoordinateCLM h + (reCoordinateCLM h) x • reCoordinateCLM h + ((imCoordinateCLM h) x • imCoordinateCLM h + (imCoordinateCLM h) x • imCoordinateCLM h)) x := (d1.mul d1).add (d2.mul d2)
  have dl := (dq.log hq).const_mul (1 / 2 : ℝ)
  rw [logNormCoordinate_eq, dl.fderiv]
  simp [smul_eq_mul]
  ring

theorem coordinateCLM_complexStructure (h : ComplexTwoSpace →L[ℂ] ℂ) (v : RealFourSpace) : reCoordinateCLM h (complexStructure v) = -imCoordinateCLM h v ∧ imCoordinateCLM h (complexStructure v) = reCoordinateCLM h v := by
  constructor
  · rw [reCoordinateCLM_apply, imCoordinateCLM_apply, realFourSpaceToComplexPair_complexStructure, map_smul]; simp
  · rw [reCoordinateCLM_apply, imCoordinateCLM_apply, realFourSpaceToComplexPair_complexStructure, map_smul]; simp

variable [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem isSmoothNear_and_complexSecondDeriv_eq_zero_logNormCoordinate (h : ComplexTwoSpace →L[ℂ] ℂ) {x : RealFourSpace} (hx : h (realFourSpaceToComplexPair x) ≠ 0) :
    IsSmoothNear (logNormCoordinate h) x ∧ complexSecondDeriv (logNormCoordinate h) x = 0 ∧ ∀ v, (fderiv ℝ (logNormCoordinate h) x v) ^ 2 + (fderiv ℝ (logNormCoordinate h) x (complexStructure v)) ^ 2 =
      ‖h (realFourSpaceToComplexPair v)‖ ^ 2 / ‖h (realFourSpaceToComplexPair x)‖ ^ 2 := by
  have hp := (Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt (h := fun z => h z) (x := x) (h.analyticAt _)
  refine ⟨(hp.2.2.2.1 hx).1, (hp.2.2.2.1 hx).2, fun v => ?_⟩
  rw [fderiv_logNormCoordinate_apply h hx, fderiv_logNormCoordinate_apply h hx, (coordinateCLM_complexStructure h v).1, (coordinateCLM_complexStructure h v).2]
  have hq : reCoordinateCLM h x * reCoordinateCLM h x + imCoordinateCLM h x * imCoordinateCLM h x ≠ 0 := by
    rw [reCoordinateCLM_apply, imCoordinateCLM_apply, ← Complex.normSq_apply]; exact Complex.normSq_pos.mpr hx |>.ne'
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, ← reCoordinateCLM_apply, ← imCoordinateCLM_apply,
    ← reCoordinateCLM_apply, ← imCoordinateCLM_apply]
  exact sq_add_sq_half_inv_mul_eq_div _ _ _ _ hq
end

end MonopoleEquations.CornerOverlapCorrection
