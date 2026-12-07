import MonopoleEquations.RadialAndCylinderGauges.OscillationSecondDerivativeBound
open scoped RealInnerProductSpace ContDiff Topology Interval
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CircleOscillationL2
open PlanarFieldEquations

lemma hasDerivAt_const_mul_exp_mul (c k s : ℝ) : HasDerivAt (fun x => k * Real.exp (c * x)) (k * c * Real.exp (c * s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => c * x) c s := by simpa using (hasDerivAt_id s).const_mul c
  have := h1.exp.const_mul k
  exact this.congr_deriv (by ring)

lemma exp_mul_sq (c s : ℝ) : Real.exp (c * s) ^ 2 = Real.exp (2 * c * s) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

end CircleOscillationL2
open CircleOscillationL2 PlanarFieldEquations

theorem circleMeanDeviationL2Decay_of_secondOrderComparison [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact SecondOrderComparison] : CircleMeanDeviationL2Decay := by
  intro E _ _ _ J hJ f a β s₀ s₁ C C' ha hβ0 hβ1 hs01 hf hper hCf hCdb
  have hW : PeriodicMeanZeroL2DerivBoundAndSupBound := Fact.out
  have hODE : SecondOrderComparison := Fact.out
  have hf' : ContDiffOn ℝ ∞ f (leftHalfPlane s₁) := hf
  obtain ⟨M, hM⟩ : ∃ M, M = max (4 * max a 0 ^ 2) (4 * β ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ max a 0 := le_max_right _ _
  have ha1 : max a 0 < 1 := max_lt ha one_pos
  have hMa : 4 * max a 0 ^ 2 ≤ M := hM ▸ le_max_left _ _
  have hM_ge : 4 * β ^ 2 ≤ M := hM ▸ le_max_right _ _
  have hM_lt : M < 4 := by
    rw [hM]; exact max_lt (by nlinarith) (by nlinarith)
  have hM0 : 0 ≤ M := le_trans (by positivity) hM_ge
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = (4 - M) / 8 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hδ2 : δ ≤ 1 := by rw [hδd]; linarith
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = 4 - 4 * δ := ⟨_, rfl⟩
  have hPM : M < P := by rw [hPd, hδd]; linarith
  have hP0 : 0 ≤ P := by linarith
  have hPb : 0 < P - 4 * β ^ 2 := by linarith
  obtain ⟨γ, hγd⟩ : ∃ γ : ℝ, γ = 2 * max a 0 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγd]; linarith
  have hγa : 0 ≤ γ - 2 * a := by rw [hγd]; linarith [le_max_left a 0]
  have hγP : γ < Real.sqrt P := by
    rw [Real.lt_sqrt hγ0, hγd]; nlinarith
  have c1 : 0 < 9 / (4 * δ) := by positivity
  have c2 : 0 < 1 / (4 * δ) := by positivity
  obtain ⟨Dc, hDd⟩ : ∃ Dc : ℝ, Dc = 16 * Real.pi * (9 / (4 * δ) * C' 0 ^ 2 + 1 / (4 * δ) * C' 1 ^ 2) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ Dc := by
    rw [hDd]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg c1.le (sq_nonneg _))
      (mul_nonneg c2.le (sq_nonneg _)))
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max (Dc / (P - 4 * β ^ 2)) (oscillationL2Sq f s₀ * Real.exp (-(2 * β * s₀))) :=
    ⟨_, rfl⟩
  have hK1 : Dc / (P - 4 * β ^ 2) ≤ K := hKd ▸ le_max_left _ _
  have hK2 : oscillationL2Sq f s₀ * Real.exp (-(2 * β * s₀)) ≤ K := hKd ▸ le_max_right _ _
  have hK0 : 0 ≤ K := le_trans (div_nonneg hD0 hPb.le) hK1
  have hKD : Dc ≤ (P - 4 * β ^ 2) * K := by
    have := mul_le_mul_of_nonneg_left hK1 hPb.le
    rwa [mul_div_cancel₀ _ hPb.ne'] at this
  obtain ⟨Cn, hCnd⟩ : ∃ Cn : ℝ, Cn = 2 * Real.pi * C 0 ^ 2 * Real.exp ((γ - 2 * a) * s₀) := ⟨_, rfl⟩
  have hb0 : ∀ s, s ≤ s₀ → ∀ θ, ‖dbar J f (ofReIm s θ)‖ ≤ C' 0 * Real.exp (β * s) := by
    intro s hs θ
    have := hCdb 0 (ofReIm s θ) (by rw [ofReIm_re]; exact hs)
    simpa only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, ofReIm_re] using this
  have hb1 : ∀ s, s ≤ s₀ → ∀ θ, ‖derivAlongReal (dbar J f) (ofReIm s θ)‖ ≤ C' 1 * Real.exp (β * s) := by
    intro s hs θ
    have := hCdb 1 (ofReIm s θ) (by rw [ofReIm_re]; exact hs)
    simp only [iteratedFDerivNorm, ofReIm_re] at this
    refine le_trans ?_ this
    have e : ‖iteratedFDeriv ℝ 1 (dbar J f) (ofReIm s θ)‖ = ‖fderiv ℝ (dbar J f) (ofReIm s θ)‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
    rw [e]
    calc ‖derivAlongReal (dbar J f) (ofReIm s θ)‖ ≤ ‖fderiv ℝ (dbar J f) (ofReIm s θ)‖ * ‖(1 : ℂ)‖ :=
          (fderiv ℝ (dbar J f) (ofReIm s θ)).le_opNorm 1
      _ = ‖fderiv ℝ (dbar J f) (ofReIm s θ)‖ := by rw [norm_one, mul_one]
  have hbf : ∀ s, s ≤ s₀ → ∀ θ, ‖f (ofReIm s θ)‖ ≤ C 0 * Real.exp (-a * s) := by
    intro s hs θ
    have := hCf 0 (ofReIm s θ) (by rw [ofReIm_re]; exact hs)
    simpa only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, ofReIm_re] using this
  have hkey : ∀ s < s₀, P * oscillationL2Sq f s - Dc * Real.exp (2 * β * s) ≤ deriv (deriv (oscillationL2Sq f)) s := by
    intro s hs
    rw [deriv_deriv_oscillationL2Sq hf' (hs.trans hs01)]
    have := oscillationL2Sq_sub_le_secondDerivOscillationL2Sq hW hJ hf' hper (hs.trans hs01) hδ hδ2 (hb0 s hs.le) (hb1 s hs.le)
    rw [mul_pow, mul_pow, exp_mul_sq] at this
    have e : 16 * Real.pi * (9 / (4 * δ) * (C' 0 ^ 2 * Real.exp (2 * β * s)) +
        1 / (4 * δ) * (C' 1 ^ 2 * Real.exp (2 * β * s))) = Dc * Real.exp (2 * β * s) := by
      rw [hDd]; ring
    rw [hPd]; linarith
  have hNb : ∀ s < s₀, oscillationL2Sq f s ≤ Cn * Real.exp (-γ * s) := by
    intro s hs
    have h1 := oscillationL2Sq_le_of_norm_le hf' (hs.trans hs01) (hbf s hs.le)
    rw [mul_pow, exp_mul_sq] at h1
    have h2 : Real.exp (2 * -a * s) ≤ Real.exp ((γ - 2 * a) * s₀) * Real.exp (-γ * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hγa (sub_nonneg.2 hs.le)])
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * C 0 ^ 2)
    rw [hCnd]; nlinarith
  have hv : ∀ s, HasDerivAt (fun x => K * Real.exp (2 * β * x)) (K * (2 * β) * Real.exp (2 * β * s)) s :=
    fun s => by simpa [mul_assoc] using hasDerivAt_const_mul_exp_mul (2 * β) K s
  have hv' : ∀ s, deriv (deriv fun x => K * Real.exp (2 * β * x)) s =
      K * (2 * β) * (2 * β) * Real.exp (2 * β * s) := by
    intro s
    have : deriv (fun x => K * Real.exp (2 * β * x)) = fun x => K * (2 * β) * Real.exp (2 * β * x) :=
      funext fun x => (hv x).deriv
    rw [this]
    simpa [mul_assoc] using (hasDerivAt_const_mul_exp_mul (2 * β) (K * (2 * β)) s).deriv
  have hcv : ContDiffOn ℝ 2 (fun x => K * Real.exp (2 * β * x)) (Set.Iic s₀) := by
    apply ContDiff.contDiffOn; fun_prop
  have hcN : ContDiffOn ℝ 2 (oscillationL2Sq f) (Set.Iic s₀) :=
    (contDiffOn_oscillationL2Sq hf').mono fun x hx => lt_of_le_of_lt (Set.mem_Iic.1 hx) hs01
  have hX : oscillationL2Sq f s₀ ≤ K * Real.exp (2 * β * s₀) := by
    have := mul_le_mul_of_nonneg_right hK2 (Real.exp_pos (2 * β * s₀)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have main := hODE (oscillationL2Sq f) (fun x => K * Real.exp (2 * β * x)) (fun _ => P)
    (fun s => Dc * Real.exp (2 * β * s)) s₀ (Real.sqrt P) γ Cn hcN hcv hγ0 hγP
    (fun s hs => ⟨(Real.sq_sqrt hP0).le, hkey s hs, by
      rw [hv' s]
      have he := Real.exp_pos (2 * β * s)
      nlinarith [mul_le_mul_of_nonneg_right hKD he.le],
      by positivity, hNb s hs⟩) hX
  exact ⟨K, fun s hs => main s hs⟩

instance instFactModeDecompositionL2 [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact SecondOrderComparison] : Fact CircleMeanDeviationL2Decay := ⟨circleMeanDeviationL2Decay_of_secondOrderComparison⟩

end MonopoleEquations
