import MonopoleEquations.ControlledCharts.FaceComplexPairCoordinates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection

theorem exists_bound_deriv_smoothStep : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv smoothStep x| ≤ K ∧ |deriv (deriv smoothStep) x| ≤ K := by
  have hcd : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff (n := ⊤)
  have c1 : Continuous (deriv smoothStep) := hcd.continuous_deriv (by simp)
  have c2 : Continuous (deriv (deriv smoothStep)) :=
    (hcd.iterate_deriv 2).continuous.congr (fun x => by simp [Function.iterate_succ])
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨K2, hK2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c2.continuousOn
  have hz : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv smoothStep =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    rcases not_and_or.1 hx with h | h
    · have : ∀ᶠ y in 𝓝 x, y < 0 := eventually_lt_nhds (by linarith)
      have e : smoothStep =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [this] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
      filter_upwards [e.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq]; simp
    · have : ∀ᶠ y in 𝓝 x, 1 < y := eventually_gt_nhds (by linarith)
      have e : smoothStep =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [this] with y hy using Real.smoothTransition.one_of_one_le hy.le
      filter_upwards [e.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq]; simp
  refine ⟨max (max K1 K2) 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ⟨le_trans (hK1 x hx) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (hK2 x hx) (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  · have h1 := hz x hx
    rw [h1.self_of_nhds, h1.deriv_eq]; simp

theorem abs_smoothStep_le_one (x : ℝ) : |smoothStep x| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]; exact Real.smoothTransition.le_one x

theorem abs_le_of_smoothStep_mul_bounds {s N n r al C K σ0 σ1 σ2 ρ0 Hρ Hg L1 L2 R1 R2 : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hN : 0 ≤ N) (hr : 0 ≤ r) (hal : 1 ≤ al) (hC : 0 ≤ C) (hK : 0 ≤ K) (h0 : |σ0| ≤ 1)
    (h1 : |σ1| ≤ K) (h2 : |σ2| ≤ K) (hρ0 : |ρ0| ≤ C * s) (hHg : |Hg| ≤ C * N ^ 2)
    (hHρ : |Hρ| ≤ C * (2 * n * N + s * N ^ 2)) (hR1 : |R1| ≤ C * (n + s * N))
    (hR2 : |R2| ≤ C * (n + s * N)) (hn0 : 0 ≤ n) (hn : n ≤ 2 * s * (C * N + r))
    (hL1 : |L1| ≤ 2 * r) (hL2 : |L2| ≤ 2 * r) :
    |σ0 * Hρ + ρ0 * (σ1 * Hg + σ2 * r ^ 2) + σ1 * (L1 * R1 + L2 * R2)| ≤
      20 * (1 + K) * (1 + C) ^ 2 * (s * al ^ 2 * (r ^ 2 / al ^ 2 + N ^ 2)) := by
  have hal0 : 0 < al := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = s * al ^ 2 * (r ^ 2 / al ^ 2 + N ^ 2) := ⟨_, rfl⟩
  rw [← hQ]
  have hal2 : 1 ≤ al ^ 2 := by nlinarith
  have hx : 0 ≤ r ^ 2 / al ^ 2 := by positivity
  have qN : s * N ^ 2 ≤ Q := by
    rw [hQ]
    have : s * N ^ 2 * 1 ≤ s * N ^ 2 * al ^ 2 := mul_le_mul_of_nonneg_left hal2 (by positivity)
    have h5 : 0 ≤ s * al ^ 2 * (r ^ 2 / al ^ 2) := by positivity
    linear_combination this + h5
  have qr : s * r ^ 2 ≤ Q := by
    rw [hQ]; have e : s * r ^ 2 = s * al ^ 2 * (r ^ 2 / al ^ 2) := by field_simp
    rw [e]; have : 0 ≤ s * al ^ 2 * N ^ 2 := by positivity
    linear_combination this
  have qrN : s * (r * N) ≤ Q := by
    have e1 : r * N ≤ (r ^ 2 / al ^ 2 + al ^ 2 * N ^ 2) / 2 := by
      have h3 : 0 ≤ (r / al - al * N) ^ 2 := sq_nonneg _
      have e2 : r ^ 2 / al ^ 2 = (r / al) ^ 2 := by ring
      have e4 : r = al * (r / al) := by field_simp
      rw [e2]; nth_rewrite 1 [e4]; linear_combination h3 / 2
    have e3 : s * (r ^ 2 / al ^ 2) ≤ s * al ^ 2 * (r ^ 2 / al ^ 2) := by
      have := mul_le_mul_of_nonneg_left hal2 (mul_nonneg hs hx)
      linear_combination this
    rw [hQ]
    have e5 := mul_le_mul_of_nonneg_left e1 hs
    have e6 : 0 ≤ s * al ^ 2 * N ^ 2 := by positivity
    have e8 : 0 ≤ s * al ^ 2 * (r ^ 2 / al ^ 2) := by positivity
    linear_combination e5 + e3 / 2 + e6 / 2 + e8 / 2
  have hQ0 : 0 ≤ Q := le_trans (by positivity) qN
  have hsN : 0 ≤ s * N ^ 2 := by positivity
  have hsr : 0 ≤ s * r ^ 2 := by positivity
  have hsrN : 0 ≤ s * (r * N) := by positivity
  have t1 : |σ0 * Hρ| ≤ C * (4 * C + 1) * (s * N ^ 2) + 4 * C * (s * (r * N)) := by
    rw [abs_mul]
    have a : 2 * n * N ≤ 4 * C * (s * N ^ 2) + 4 * (s * (r * N)) := by
      have := mul_le_mul_of_nonneg_right hn (by linarith : (0:ℝ) ≤ 2 * N)
      linear_combination this
    have b : |Hρ| ≤ C * (4 * C + 1) * (s * N ^ 2) + 4 * C * (s * (r * N)) := by
      have := mul_le_mul_of_nonneg_left a hC
      linear_combination hHρ + this
    have := mul_le_mul h0 b (abs_nonneg _) (by norm_num)
    linarith
  have t2 : |ρ0 * (σ1 * Hg)| ≤ K * C ^ 2 * (s * N ^ 2) := by
    rw [abs_mul, abs_mul]
    calc |ρ0| * (|σ1| * |Hg|) ≤ (C * s) * (K * (C * N ^ 2)) := by gcongr
      _ = _ := by ring
  have t3 : |ρ0 * (σ2 * r ^ 2)| ≤ K * C * (s * r ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc |ρ0| * (|σ2| * r ^ 2) ≤ (C * s) * (K * r ^ 2) := by gcongr
      _ = _ := by ring
  have hR : ∀ R : ℝ, |R| ≤ C * (n + s * N) → |R| ≤ C * (2 * C + 1) * (s * N) + 2 * C * (s * r) := by
    intro R hR
    have := mul_le_mul_of_nonneg_left hn hC
    linear_combination hR + this
  have hσ : |σ1 * (L1 * R1 + L2 * R2)| ≤
      K * (4 * C * (2 * C + 1) * (s * (r * N)) + 8 * C * (s * r ^ 2)) := by
    rw [abs_mul]
    have hp : 0 ≤ C * (2 * C + 1) * (s * N) + 2 * C * (s * r) := by positivity
    have a1 : |L1 * R1| ≤ 2 * r * (C * (2 * C + 1) * (s * N) + 2 * C * (s * r)) := by
      rw [abs_mul]; exact mul_le_mul hL1 (hR R1 hR1) (abs_nonneg _) (by positivity)
    have a2 : |L2 * R2| ≤ 2 * r * (C * (2 * C + 1) * (s * N) + 2 * C * (s * r)) := by
      rw [abs_mul]; exact mul_le_mul hL2 (hR R2 hR2) (abs_nonneg _) (by positivity)
    have a3 := abs_add_le (L1 * R1) (L2 * R2)
    have : |L1 * R1 + L2 * R2| ≤ 4 * C * (2 * C + 1) * (s * (r * N)) + 8 * C * (s * r ^ 2) := by
      linear_combination a3 + a1 + a2
    exact mul_le_mul h1 this (abs_nonneg _) hK
  have tot := abs_add_le (σ0 * Hρ + ρ0 * (σ1 * Hg + σ2 * r ^ 2)) (σ1 * (L1 * R1 + L2 * R2))
  have tot2 := abs_add_le (σ0 * Hρ) (ρ0 * (σ1 * Hg + σ2 * r ^ 2))
  have tot3 : |ρ0 * (σ1 * Hg + σ2 * r ^ 2)| ≤ |ρ0 * (σ1 * Hg)| + |ρ0 * (σ2 * r ^ 2)| := by
    rw [mul_add]; exact abs_add_le _ _
  have e1 := mul_le_mul_of_nonneg_left qN (by positivity : (0:ℝ) ≤ C * (4 * C + 1) + K * C ^ 2)
  have e2 := mul_le_mul_of_nonneg_left qrN (by positivity : (0:ℝ) ≤ 4 * C + K * (4 * C * (2 * C + 1)))
  have e3 := mul_le_mul_of_nonneg_left qr (by positivity : (0:ℝ) ≤ K * C + K * (8 * C))
  have e7 : (C * (4 * C + 1) + K * C ^ 2 + (4 * C + K * (4 * C * (2 * C + 1))) + (K * C + K * (8 * C))) * Q
      ≤ 20 * (1 + K) * (1 + C) ^ 2 * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ0
    nlinarith [mul_nonneg hK hC, mul_nonneg hK (sq_nonneg C), sq_nonneg C]
  linear_combination tot + tot2 + tot3 + t1 + t2 + t3 + hσ + e1 + e2 + e3 + e7

section
variable [Fact OrthogonalComplexStructureFacts]

def logNormFst (y : RealFourSpace) : ℝ := Real.log ‖(realFourSpaceToComplexPair y).1‖
def shiftedFacePotential (m s3 : ℝ) (g : RealFourSpace → ℝ) (y : RealFourSpace) : ℝ := -m * logNormFst y + g y - s3

def fstCoordCLM : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ) ∘L (complexPairEquivRealFourSpace.symm : RealFourSpace →L[ℝ] ComplexTwoSpace)
theorem fstCoordCLM_apply (v : RealFourSpace) : fstCoordCLM v = (realFourSpaceToComplexPair v).1 := by simp [fstCoordCLM, complexPairEquivRealFourSpace_symm_apply]

theorem hasFDerivAt_logNormFst {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) : ∃ β : RealFourSpace →L[ℝ] ℝ, HasFDerivAt logNormFst β y ∧
    ∀ w, β w = ⟪(realFourSpaceToComplexPair y).1, (realFourSpaceToComplexPair w).1⟫ / ‖(realFourSpaceToComplexPair y).1‖ ^ 2 := by
  have hL : HasFDerivAt (fun y => fstCoordCLM y) fstCoordCLM y := fstCoordCLM.hasFDerivAt
  have h2 := hL.norm_sq
  have hne : ‖fstCoordCLM y‖ ^ 2 ≠ 0 := by rw [fstCoordCLM_apply]; positivity
  have h3 := (h2.log hne).const_mul (1 / 2 : ℝ)
  have e : logNormFst = fun y => 1 / 2 * Real.log (‖fstCoordCLM y‖ ^ 2) := by
    funext x; rw [Real.log_pow, fstCoordCLM_apply, logNormFst]; push_cast; ring
  refine ⟨_, e ▸ h3, fun w => ?_⟩
  simp [fstCoordCLM_apply]
  field_simp

theorem sq_add_sq_complexStructure_eq_div {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) (β : RealFourSpace →L[ℝ] ℝ)
    (hβ : ∀ w, β w = ⟪(realFourSpaceToComplexPair y).1, (realFourSpaceToComplexPair w).1⟫ / ‖(realFourSpaceToComplexPair y).1‖ ^ 2) (v : RealFourSpace) :
    β v ^ 2 + β (complexStructure v) ^ 2 = ‖(realFourSpaceToComplexPair v).1‖ ^ 2 / ‖(realFourSpaceToComplexPair y).1‖ ^ 2 := by
  rw [hβ, hβ, realFourSpaceToComplexPair_complexStructure]
  have hs : ‖(realFourSpaceToComplexPair y).1‖ ^ 2 ≠ 0 := by positivity
  simp only [Prod.smul_fst, smul_eq_mul, Complex.inner]
  rw [Complex.sq_norm, Complex.sq_norm]
  have : Complex.normSq (realFourSpaceToComplexPair y).1 ≠ 0 := by rwa [← Complex.sq_norm]
  field_simp
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem contDiffAt_logNormFst {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) : ContDiffAt ℝ ∞ logNormFst y := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) ((realFourSpaceToComplexPair y).1) :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 ha)).comp _ (contDiffAt_norm ℝ ha)
  have h2 : ContDiffAt ℝ ∞ (fun y => fstCoordCLM y) y := fstCoordCLM.contDiff.contDiffAt
  have h1' : ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) (fstCoordCLM y) := by rw [fstCoordCLM_apply]; exact h1
  have := h1'.comp y h2
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [logNormFst, fstCoordCLM_apply]

theorem isSmoothNear_logNormFst {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) : IsSmoothNear logNormFst y := by
  have hc : ContinuousAt (fun x => (realFourSpaceToComplexPair x).1) y := (continuous_fst.comp continuous_realFourSpaceToComplexPair).continuousAt
  filter_upwards [hc.eventually_ne ha] with x hx using contDiffAt_logNormFst hx

theorem isSmoothNear_shiftedFacePotential {m s3 : ℝ} {g : RealFourSpace → ℝ} {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) (hg : IsSmoothNear g y) :
    IsSmoothNear (shiftedFacePotential m s3 g) y := by
  filter_upwards [isSmoothNear_logNormFst ha, hg] with x h1 h2
  exact ((contDiffAt_const.mul h1).add h2).sub contDiffAt_const

end

end MonopoleEquations.FaceOverlapCorrection
