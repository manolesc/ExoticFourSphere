import MonopoleEquations.ExponentialDecay.ExponentialIteratedDerivativeBounds
open scoped ContDiff Topology Nat
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ConformalFactorDerivBounds
open PlanarFieldEquations

lemma iteratedFDerivNorm_metricCoefficients_le (m : WarpedMetric) (hσ : ContDiff ℝ ∞ m.logConformalFactor) (hP : ContDiff ℝ ∞ (logFirstFiberWarp m)) (hQ : ContDiff ℝ ∞ (logSecondFiberWarp m))
    (j : ℕ) (z : ℂ) :
    iteratedFDerivNorm j (metricCoefficients m) z ≤ iteratedFDerivNorm j (fun x => Real.exp (m.logConformalFactor x)) z + (iteratedFDerivNorm j (derivAlongReal m.logConformalFactor) z + (iteratedFDerivNorm j (derivAlongImag m.logConformalFactor) z +
      (iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp m)) z + (iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp m)) z + (iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp m)) z + iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp m)) z))))) := by
  have e0 : ContDiff ℝ ∞ (fun x => Real.exp (m.logConformalFactor x)) := Real.contDiff_exp.comp hσ
  have s1 := contDiff_derivAlongReal hσ
  have s2 := contDiff_derivAlongImag hσ
  have s3 := contDiff_derivAlongReal hP
  have s4 := contDiff_derivAlongImag hP
  have s5 := contDiff_derivAlongReal hQ
  have hcdIm := contDiff_derivAlongImag hQ
  have p5 := iteratedFDerivNorm_prodMk_le s5 hcdIm j z
  have p4 := iteratedFDerivNorm_prodMk_le s4 (s5.prodMk hcdIm) j z
  have p3 := iteratedFDerivNorm_prodMk_le s3 (s4.prodMk (s5.prodMk hcdIm)) j z
  have p2 := iteratedFDerivNorm_prodMk_le s2 (s3.prodMk (s4.prodMk (s5.prodMk hcdIm))) j z
  have p1 := iteratedFDerivNorm_prodMk_le s1 (s2.prodMk (s3.prodMk (s4.prodMk (s5.prodMk hcdIm)))) j z
  have p0 := iteratedFDerivNorm_prodMk_le e0 (s1.prodMk (s2.prodMk (s3.prodMk (s4.prodMk (s5.prodMk hcdIm))))) j z
  have e : metricCoefficients m = fun x => (Real.exp (m.logConformalFactor x), derivAlongReal m.logConformalFactor x, derivAlongImag m.logConformalFactor x, derivAlongReal (logFirstFiberWarp m) x, derivAlongImag (logFirstFiberWarp m) x,
      derivAlongReal (logSecondFiberWarp m) x, derivAlongImag (logSecondFiberWarp m) x) := rfl
  rw [e]
  linarith

lemma iteratedFDerivNorm_comp_exp_le (L : ℂ → ℝ) (hL : ContDiff ℝ ∞ L) (c : ℕ → ℝ) (b s : ℝ)
    (hc : ∀ i z, iteratedFDerivNorm i (derivAlongReal L) z ≤ c i ∧ iteratedFDerivNorm i (derivAlongImag L) z ≤ c i)
    (hb : ∀ z : ℂ, ‖z‖ ≤ Real.exp s → |L z| ≤ b) (n : ℕ) {w : ℂ} (hw : w.re ≤ s) :
    iteratedFDerivNorm n (fun v => L (Complex.exp v)) w ≤
      n ! * (b + ∑ i ∈ Finset.range (n + 1), 2 * c i) * expCompConst n s ^ n := by
  have c0 : ∀ i, 0 ≤ c i := fun i => (norm_nonneg _).trans (hc i 0).1
  have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), 2 * c i :=
    Finset.sum_nonneg fun i _ => by have := c0 i; linarith
  have hz : ‖Complex.exp w‖ ≤ Real.exp s := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hw
  refine iteratedFDerivNorm_comp_cexp_le hL.contDiffOn n hw fun i hi => ?_
  cases i with
  | zero =>
    have h := hb _ hz
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    linarith
  | succ k =>
    have h1 := iteratedFDerivNorm_succ_le_add L hL k (Complex.exp w)
    have h2 := hc k (Complex.exp w)
    have h3 : 2 * c k ≤ ∑ i ∈ Finset.range (n + 1), 2 * c i :=
      Finset.single_le_sum (f := fun i => 2 * c i) (fun i _ => by have := c0 i; simp; linarith)
        (Finset.mem_range.2 (by omega))
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb _ hz)
    linarith [h2.1, h2.2]

lemma abs_log_le_of_one_le_of_le {x y : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ y) : |Real.log x| ≤ y := by
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_self (by linarith)).trans h2

lemma coshWeight_le_cosh_sq {z : ℂ} {R : ℝ} (h : ‖z‖ ≤ R) : coshWeight z ≤ Real.cosh R ^ 2 := by
  have a : Real.cosh z.re ≤ Real.cosh R := Real.cosh_le_cosh.2
    ((Complex.abs_re_le_norm z).trans (h.trans (le_abs_self R)))
  have b : Real.cosh z.im ≤ Real.cosh R := Real.cosh_le_cosh.2
    ((Complex.abs_im_le_norm z).trans (h.trans (le_abs_self R)))
  rw [sq]
  exact mul_le_mul a b (Real.cosh_pos _).le (Real.cosh_pos _).le

lemma contDiff_logFiberWarps_warpedMetric_and_bound (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (logFirstFiberWarp (warpedMetric τ)) ∧ ContDiff ℝ ∞ (logSecondFiberWarp (warpedMetric τ)) ∧ ∀ (R : ℝ) (z : ℂ), ‖z‖ ≤ R →
      |logFirstFiberWarp (warpedMetric τ) z| ≤ Real.cosh R ^ 2 ∧ |logSecondFiberWarp (warpedMetric τ) z| ≤ Real.cosh R ^ 2 := by
  obtain ⟨-, hP, hQ, -, hz⟩ := hM.2.2.2.2.2.1 τ hτ
  have pP : ∀ z, 1 ≤ (warpedMetric τ).firstFiberWarp z := fun z => (hz z).2.2.2.2.1
  have pQ : ∀ z, 1 ≤ (warpedMetric τ).secondFiberWarp z := fun z => (hz z).2.2.2.2.2.1
  refine ⟨hP.log fun z => by have := pP z; positivity, hQ.log fun z => by have := pQ z; positivity,
    fun R z h => ?_⟩
  have hW : (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z ≤ coshWeight z := (hz z).2.2.2.2.2.2.1
  have a := pP z
  have b := pQ z
  have hw := coshWeight_le_cosh_sq h
  constructor
  · exact abs_log_le_of_one_le_of_le a (by nlinarith)
  · exact abs_log_le_of_one_le_of_le b (by nlinarith)

lemma nonneg_of_forall_iteratedFDerivNorm_derivAlongReal_le (c : ℕ → ℝ) (hc : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (warpedMetric τ))) z ≤ c j)
    (j : ℕ) : 0 ≤ c j :=
  (norm_nonneg _).trans (hc j 0 ⟨le_rfl, zero_le_one⟩ 0)

theorem exists_iteratedFDerivNorm_logFiberWarps_cylinderMetric_le (hM : InterpolatedMetricFamilyProperties) (s : ℝ) : ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (n : ℕ) (w : ℂ),
    w.re ≤ s → iteratedFDerivNorm (n + 1) (logFirstFiberWarp (cylinderMetric τ)) w ≤ b n ∧ iteratedFDerivNorm (n + 1) (logSecondFiberWarp (cylinderMetric τ)) w ≤ b n := by
  choose c hc using hM.2.2.2.2.2.2.2.1
  have c0 := nonneg_of_forall_iteratedFDerivNorm_derivAlongReal_le c fun j τ hτ z => (hc j τ hτ z).1
  refine ⟨fun n => ((n + 1) ! : ℕ) * (Real.cosh (Real.exp s) ^ 2 +
      ∑ i ∈ Finset.range (n + 1 + 1), 2 * c i) * expCompConst (n + 1) s ^ (n + 1), fun n => ?_, fun τ hτ n w hw => ?_⟩
  · have h1 : 0 ≤ ∑ i ∈ Finset.range (n + 1 + 1), 2 * c i :=
      Finset.sum_nonneg fun i _ => by have := c0 i; linarith
    have h2 := one_le_expCompConst (n + 1) s
    positivity
  · obtain ⟨sP, sQ, hb⟩ := contDiff_logFiberWarps_warpedMetric_and_bound hM hτ
    constructor
    · exact iteratedFDerivNorm_comp_exp_le (logFirstFiberWarp (warpedMetric τ)) sP c _ s (fun i z => ⟨(hc i τ hτ z).1, (hc i τ hτ z).2.1⟩)
        (fun z h => (hb _ z h).1) (n + 1) hw
    · exact iteratedFDerivNorm_comp_exp_le (logSecondFiberWarp (warpedMetric τ)) sQ c _ s (fun i z => ⟨(hc i τ hτ z).2.2.1, (hc i τ hτ z).2.2.2.1⟩)
        (fun z h => (hb _ z h).2) (n + 1) hw

lemma coneExponent_mem_Icc {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 ≤ coneExponent τ ∧ coneExponent τ ≤ 1 := by
  have := hτ.1
  have := hτ.2
  simp only [coneExponent]
  constructor <;> linarith

def smulReCLM (κ : ℝ) : ℂ →L[ℝ] ℝ := κ • Complex.reCLM

lemma smulReCLM_apply (κ : ℝ) (v : ℂ) : smulReCLM κ v = κ * v.re := by simp [smulReCLM]

lemma norm_smulReCLM_le_one {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : ‖smulReCLM κ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [smulReCLM_apply, norm_mul, one_mul, Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (Complex.abs_re_le_norm u)

lemma cylinderMetric_isSmoothPositiveOn_univ (hC : CylinderChartProperties) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : (cylinderMetric τ).IsSmoothPositiveOn univ := (hC.1 τ hτ).1.isSmoothPositiveOn_source

lemma logConformalFactor_cylinderMetric_eventuallyEq_smulReCLM (hC : CylinderChartProperties) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {w : ℂ} (h : w.re < -1) :
    (cylinderMetric τ).logConformalFactor =ᶠ[𝓝 w] fun v => smulReCLM (coneExponent τ) v := by
  have ho : IsOpen {v : ℂ | v.re < -1} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [ho.mem_nhds h] with v hv
  rw [(hC.1 τ hτ).2 v (le_of_lt hv), smulReCLM_apply]

lemma one_div_eight_le_exp_neg_one : (1 / 8 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

theorem exists_iteratedFDerivNorm_logConformalFactor_cylinderMetric_le (hM : InterpolatedMetricFamilyProperties) (hC : CylinderChartProperties) (s : ℝ) : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (n : ℕ) (w : ℂ), w.re ≤ s → iteratedFDerivNorm (n + 1) (cylinderMetric τ).logConformalFactor w ≤ a n := by
  choose c hc using hM.2.2.2.2.2.2.2.1
  have c0 := nonneg_of_forall_iteratedFDerivNorm_derivAlongReal_le c fun j τ hτ z => (hc j τ hτ z).1
  have hterm : ∀ n, 0 ≤ ((n + 1) ! : ℕ) * (∑ i ∈ Finset.range (n + 1 + 1), c i) * expCompConst (n + 1) s ^ (n + 1) := by
    intro n
    have h1 : 0 ≤ ∑ i ∈ Finset.range (n + 1 + 1), c i := Finset.sum_nonneg fun i _ => c0 i
    have h2 := one_le_expCompConst (n + 1) s
    positivity
  refine ⟨fun n => ((n + 1) ! : ℕ) * (∑ i ∈ Finset.range (n + 1 + 1), c i) * expCompConst (n + 1) s ^ (n + 1) + 1,
    fun n => by have := hterm n; linarith, fun τ hτ n w hw => ?_⟩
  have hk := coneExponent_mem_Icc hτ
  rcases lt_or_ge w.re (-1) with h | h
  · have e : iteratedFDerivNorm (n + 1) (cylinderMetric τ).logConformalFactor w = iteratedFDerivNorm (n + 1) (fun v => smulReCLM (coneExponent τ) v) w := by
      show ‖iteratedFDeriv ℝ (n + 1) _ w‖ = ‖iteratedFDeriv ℝ (n + 1) _ w‖
      rw [((logConformalFactor_cylinderMetric_eventuallyEq_smulReCLM hC hτ h).iteratedFDeriv ℝ (n + 1)).eq_of_nhds]
    have := (iteratedFDerivNorm_succ_continuousLinearMap_le (smulReCLM (coneExponent τ)) n w).trans (norm_smulReCLM_le_one hk.1 hk.2)
    have := hterm n
    simp only at *
    linarith
  · obtain ⟨hsm, -⟩ := hM.2.2.2.2.2.1 τ hτ
    have sexp : ContDiff ℝ ∞ Complex.exp := contDiff_complexExp
    have hOm : MapsTo Complex.exp univ puncturedPlane := fun x _ => by simp [puncturedPlane, Complex.exp_ne_zero]
    have s1 : ContDiff ℝ ∞ (fun v => (warpedMetric τ).logConformalFactor (Complex.exp v)) :=
      contDiffOn_univ.1 (hsm.contDiffOn_logConformalFactor.comp sexp.contDiffOn hOm)
    have s2 : ContDiff ℝ ∞ (fun v => Complex.reCLM v) := Complex.reCLM.contDiff
    have hn : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have h8 : (1 / 8 : ℝ) ≤ ‖Complex.exp w‖ := by
      rw [hn]; exact one_div_eight_le_exp_neg_one.trans (Real.exp_le_exp.2 h)
    have b1 : iteratedFDerivNorm (n + 1) (fun v => (warpedMetric τ).logConformalFactor (Complex.exp v)) w ≤
        ((n + 1) ! : ℕ) * (∑ i ∈ Finset.range (n + 1 + 1), c i) * expCompConst (n + 1) s ^ (n + 1) :=
      iteratedFDerivNorm_comp_cexp_le hsm.contDiffOn_logConformalFactor (n + 1) hw fun i hi =>
        ((hc i τ hτ _).2.2.2.2.1 h8).trans (Finset.single_le_sum (f := c) (fun i _ => c0 i)
          (Finset.mem_range.2 (by omega)))
    have b2 : iteratedFDerivNorm (n + 1) (fun v => Complex.reCLM v) w ≤ 1 :=
      (iteratedFDerivNorm_succ_continuousLinearMap_le Complex.reCLM n w).trans (by simp)
    have e : (cylinderMetric τ).logConformalFactor = fun v => (warpedMetric τ).logConformalFactor (Complex.exp v) + Complex.reCLM v := rfl
    show ‖iteratedFDeriv ℝ (n + 1) _ w‖ ≤ _
    rw [e, fun_iteratedFDeriv_add_apply (s1.of_le (natCast_le_top _)).contDiffAt (s2.of_le (natCast_le_top _)).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add b1 b2)

theorem exists_iteratedFDerivNorm_exp_logConformalFactor_le (hM : InterpolatedMetricFamilyProperties) (hC : CylinderChartProperties) (s : ℝ) : ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (n : ℕ) (w : ℂ), w.re ≤ s →
      iteratedFDerivNorm n (fun v => Real.exp ((cylinderMetric τ).logConformalFactor v)) w ≤ K n * Real.exp (coneExponent τ * w.re) := by
  obtain ⟨a, a0, ha⟩ := exists_iteratedFDerivNorm_logConformalFactor_cylinderMetric_le hM hC s
  choose c hc using hM.2.2.2.2.2.2.2.1
  set D : ℕ → ℝ := fun n => 1 + ∑ i ∈ Finset.range (n + 1), a i with hD
  have D1 : ∀ n, 1 ≤ D n := fun n => by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), a i := Finset.sum_nonneg fun i _ => a0 i
    simp only [hD]; linarith
  have hX : ∀ n, 0 ≤ Real.exp (c 0 + s) * D n ^ n * Real.exp 1 := fun n => by
    have := D1 n
    positivity
  refine ⟨fun n => (n ! : ℕ) * (1 + Real.exp (c 0 + s) * D n ^ n * Real.exp 1), fun n => ?_,
    fun τ hτ n w hw => ?_⟩
  · have := hX n
    positivity
  have hk := coneExponent_mem_Icc hτ
  have hn0 : (0 : ℝ) ≤ (n ! : ℕ) := by positivity
  have hE := Real.exp_pos (coneExponent τ * w.re)
  rcases lt_or_ge w.re (-1) with h | h
  · have ev : (fun v => Real.exp ((cylinderMetric τ).logConformalFactor v)) =ᶠ[𝓝 w] fun v => Real.exp (smulReCLM (coneExponent τ) v) :=
      (logConformalFactor_cylinderMetric_eventuallyEq_smulReCLM hC hτ h).fun_comp Real.exp
    have e : iteratedFDerivNorm n (fun v => Real.exp ((cylinderMetric τ).logConformalFactor v)) w = iteratedFDerivNorm n (fun v => Real.exp (smulReCLM (coneExponent τ) v)) w := by
      show ‖iteratedFDeriv ℝ n _ w‖ = ‖iteratedFDeriv ℝ n _ w‖
      rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds]
    rw [e]
    have b := iteratedFDerivNorm_real_exp_comp_le (f := fun v => smulReCLM (coneExponent τ) v) (smulReCLM (coneExponent τ)).contDiff n w le_rfl (fun i h1 hi => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact (iteratedFDerivNorm_succ_continuousLinearMap_le _ k w).trans (norm_smulReCLM_le_one hk.1 hk.2))
    rw [smulReCLM_apply, one_pow, mul_one] at b
    refine b.trans ?_
    have := hX n
    show _ ≤ ((n ! : ℕ) : ℝ) * (1 + Real.exp (c 0 + s) * D n ^ n * Real.exp 1) * Real.exp (coneExponent τ * w.re)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn0 (by linarith)) hE.le
  · have sσ : ContDiff ℝ ∞ (cylinderMetric τ).logConformalFactor := contDiffOn_univ.1 (cylinderMetric_isSmoothPositiveOn_univ hC hτ).contDiffOn_logConformalFactor
    have b := iteratedFDerivNorm_real_exp_comp_le sσ n w (D1 n) (fun i h1 hi => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have h2 : a k ≤ ∑ i ∈ Finset.range (n + 1), a i :=
        Finset.single_le_sum (f := a) (fun i _ => a0 i) (Finset.mem_range.2 (by omega))
      have := ha τ hτ k w hw
      simp only [hD]; linarith)
    have hn : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have h8 : (1 / 8 : ℝ) ≤ ‖Complex.exp w‖ := by
      rw [hn]; exact one_div_eight_le_exp_neg_one.trans (Real.exp_le_exp.2 h)
    have h0 : |(warpedMetric τ).logConformalFactor (Complex.exp w)| ≤ c 0 := by
      have := (hc 0 τ hτ (Complex.exp w)).2.2.2.2.1 h8
      simpa using this
    have hσ : (cylinderMetric τ).logConformalFactor w ≤ c 0 + s := by
      have e : (cylinderMetric τ).logConformalFactor w = (warpedMetric τ).logConformalFactor (Complex.exp w) + w.re := rfl
      rw [e]; linarith [le_abs_self ((warpedMetric τ).logConformalFactor (Complex.exp w))]
    have hκ : -1 ≤ coneExponent τ * w.re := by
      rcases le_total w.re 0 with h3 | h3
      · nlinarith [hk.1, hk.2]
      · have := mul_nonneg hk.1 h3; linarith
    have h1 : 1 ≤ Real.exp 1 * Real.exp (coneExponent τ * w.re) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    refine b.trans ?_
    have hDn : 0 ≤ D n ^ n := by have := D1 n; positivity
    have h4 : Real.exp ((cylinderMetric τ).logConformalFactor w) ≤ Real.exp (c 0 + s) := Real.exp_le_exp.2 hσ
    have h5 : Real.exp ((cylinderMetric τ).logConformalFactor w) * D n ^ n ≤
        (1 + Real.exp (c 0 + s) * D n ^ n * Real.exp 1) * Real.exp (coneExponent τ * w.re) := by
      have h6 : Real.exp (c 0 + s) * D n ^ n ≤
          Real.exp (c 0 + s) * D n ^ n * (Real.exp 1 * Real.exp (coneExponent τ * w.re)) :=
        le_mul_of_one_le_right (by positivity) h1
      have h7 := mul_le_mul_of_nonneg_right h4 hDn
      nlinarith
    calc (n ! : ℕ) * Real.exp ((cylinderMetric τ).logConformalFactor w) * D n ^ n
        = (n ! : ℕ) * (Real.exp ((cylinderMetric τ).logConformalFactor w) * D n ^ n) := by ring
      _ ≤ (n ! : ℕ) * ((1 + Real.exp (c 0 + s) * D n ^ n * Real.exp 1) * Real.exp (coneExponent τ * w.re)) :=
          mul_le_mul_of_nonneg_left h5 hn0
      _ = _ := by ring

theorem exists_cylinderMetric_expBoundedOnLeftHalfPlane (hM : InterpolatedMetricFamilyProperties) (hC : CylinderChartProperties) (s : ℝ) : ∃ K : ℕ → ℝ, ∀ τ ∈ Icc (0 : ℝ) 1,
    (cylinderMetric τ).IsSmoothPositiveOn univ ∧ ExpBoundedOnLeftHalfPlane 0 s K (metricCoefficients (cylinderMetric τ)) ∧
      ExpBoundedOnLeftHalfPlane (coneExponent τ) s K fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) := by
  obtain ⟨a, a0, ha⟩ := exists_iteratedFDerivNorm_logConformalFactor_cylinderMetric_le hM hC s
  obtain ⟨b, b0, hb⟩ := exists_iteratedFDerivNorm_logFiberWarps_cylinderMetric_le hM s
  obtain ⟨E, E0, hE⟩ := exists_iteratedFDerivNorm_exp_logConformalFactor_le hM hC s
  refine ⟨fun j => E j * Real.exp |s| + 2 * a j + 4 * b j, fun τ hτ => ⟨cylinderMetric_isSmoothPositiveOn_univ hC hτ, ?_, ?_⟩⟩
  · intro j w hw
    have hk := coneExponent_mem_Icc hτ
    have hsm := cylinderMetric_isSmoothPositiveOn_univ hC hτ
    have sσ : ContDiff ℝ ∞ (cylinderMetric τ).logConformalFactor := contDiffOn_univ.1 hsm.contDiffOn_logConformalFactor
    have sP0 : ContDiff ℝ ∞ (cylinderMetric τ).firstFiberWarp := contDiffOn_univ.1 hsm.contDiffOn_firstFiberWarp
    have sQ0 : ContDiff ℝ ∞ (cylinderMetric τ).secondFiberWarp := contDiffOn_univ.1 hsm.contDiffOn_secondFiberWarp
    have sP : ContDiff ℝ ∞ (logFirstFiberWarp (cylinderMetric τ)) := sP0.log fun z => (hsm.fiberWarps_pos z trivial).1.ne'
    have sQ : ContDiff ℝ ∞ (logSecondFiberWarp (cylinderMetric τ)) := sQ0.log fun z => (hsm.fiberWarps_pos z trivial).2.ne'
    have h0 := iteratedFDerivNorm_metricCoefficients_le (cylinderMetric τ) sσ sP sQ j w
    have h1 := iteratedFDerivNorm_derivAlongReal_le _ sσ j w
    have h2 := iteratedFDerivNorm_derivAlongImag_le _ sσ j w
    have h3 := iteratedFDerivNorm_derivAlongReal_le _ sP j w
    have h4 := iteratedFDerivNorm_derivAlongImag_le _ sP j w
    have h5 := iteratedFDerivNorm_derivAlongReal_le _ sQ j w
    have h6 := iteratedFDerivNorm_derivAlongImag_le _ sQ j w
    have h7 := ha τ hτ j w hw
    have h8 := hb τ hτ j w hw
    have h9 := hE τ hτ j w hw
    have hκ : coneExponent τ * w.re ≤ |s| := by
      have hs := le_abs_self s
      rcases le_total w.re 0 with h3 | h3
      · have := mul_nonneg hk.1 (neg_nonneg.2 h3)
        have := abs_nonneg s
        nlinarith
      · nlinarith [hk.1, hk.2]
    have h10 : E j * Real.exp (coneExponent τ * w.re) ≤ E j * Real.exp |s| :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hκ) (E0 j)
    simp only [zero_mul, Real.exp_zero, mul_one]
    linarith [h8.1, h8.2]
  · intro j w hw
    have h9 := hE τ hτ j w hw
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 : 1 ≤ Real.exp |s| := Real.one_le_exp (abs_nonneg s)
    have h2 := mul_le_mul_of_nonneg_left h1 (E0 j)
    have := a0 j
    have := b0 j
    simp only at *
    linarith

theorem exists_iteratedFDerivBoundedOn_metricCoefficients_hyperbolic (hM : InterpolatedMetricFamilyProperties) (j : ℕ) : ∃ K, IteratedFDerivBoundedOn j K (metricCoefficients hyperbolicPlaneProductMetric) univ := by
  choose c hc using hM.2.2.2.2.2.2.2.1
  have hm : warpedMetric 1 = hyperbolicPlaneProductMetric := hM.2.2.2.1
  have c0 := nonneg_of_forall_iteratedFDerivNorm_derivAlongReal_le c fun j τ hτ z => (hc j τ hτ z).1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsm := hM.2.2.1
  have sσ : ContDiff ℝ ∞ hyperbolicPlaneProductMetric.logConformalFactor := contDiffOn_univ.1 hsm.contDiffOn_logConformalFactor
  have sP : ContDiff ℝ ∞ (logFirstFiberWarp hyperbolicPlaneProductMetric) :=
    (contDiffOn_univ.1 hsm.contDiffOn_firstFiberWarp).log fun z => (hsm.fiberWarps_pos z trivial).1.ne'
  have sQ : ContDiff ℝ ∞ (logSecondFiberWarp hyperbolicPlaneProductMetric) :=
    (contDiffOn_univ.1 hsm.contDiffOn_secondFiberWarp).log fun z => (hsm.fiberWarps_pos z trivial).2.ne'
  have ht : derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor = fun _ => (0 : ℝ) := by
    funext z; simp [derivAlongReal, hyperbolicPlaneProductMetric]
  have hh : derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor = fun _ => (0 : ℝ) := by
    funext z; simp [derivAlongImag, hyperbolicPlaneProductMetric]
  have he : (fun x => Real.exp (hyperbolicPlaneProductMetric.logConformalFactor x)) = fun _ => (1 : ℝ) := by
    funext z; simp [hyperbolicPlaneProductMetric]
  refine ⟨1 + 4 * ∑ i ∈ Finset.range (j + 1), c i, fun i hi z _ => ?_⟩
  have h0 := iteratedFDerivNorm_metricCoefficients_le hyperbolicPlaneProductMetric sσ sP sQ i z
  rw [ht, hh, he] at h0
  have a1 := iteratedFDerivNorm_const_le (1 : ℝ) i z
  have a2 := iteratedFDerivNorm_const_le (0 : ℝ) i z
  have q := hc i 1 h1 z
  rw [hm] at q
  have hs : c i ≤ ∑ i ∈ Finset.range (j + 1), c i :=
    Finset.single_le_sum (f := c) (fun i _ => c0 i) (Finset.mem_range.2 (by omega))
  simp only [abs_one, abs_zero] at a1 a2
  show iteratedFDerivNorm i (metricCoefficients hyperbolicPlaneProductMetric) z ≤ _
  linarith [q.1, q.2.1, q.2.2.1, q.2.2.2.1]

end ConformalFactorDerivBounds

theorem metricCoefficientsBounded [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] : MetricCoefficientsBounded :=
  ⟨fun s => ConformalFactorDerivBounds.exists_cylinderMetric_expBoundedOnLeftHalfPlane Fact.out Fact.out s, fun j => ConformalFactorDerivBounds.exists_iteratedFDerivBoundedOn_metricCoefficients_hyperbolic Fact.out j⟩

instance instFactMetricCoefficientsBounded [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] : Fact MetricCoefficientsBounded := ⟨metricCoefficientsBounded⟩

end MonopoleEquations
