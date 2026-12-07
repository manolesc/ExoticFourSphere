import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace VerticalSliceDecay

lemma isOpen_leftHalfPlane (s : ℝ) : IsOpen (leftHalfPlane s) := isOpen_lt Complex.continuous_re continuous_const

lemma ofReal_add_mul_I_mem_leftHalfPlane {s s₁ : ℝ} (θ : ℝ) (hs : s < s₁) : ((s : ℂ) + θ * Complex.I) ∈ leftHalfPlane s₁ := by
  simp [leftHalfPlane, hs]

lemma continuous_apply_ofReal_add_mul_I {E : Type} [NormedAddCommGroup E] {a : ℂ → E} (ha : ContinuousOn a (leftHalfPlane 0))
    {s : ℝ} (hs : s < 0) : Continuous fun θ : ℝ => a (s + θ * Complex.I) := by
  have h : Continuous fun θ : ℝ => ((s : ℂ) + θ * Complex.I) := by fun_prop
  exact ha.comp_continuous h (fun θ => ofReal_add_mul_I_mem_leftHalfPlane θ hs)

lemma sliceSqNormIntegral_nonneg {E : Type} [NormedAddCommGroup E] (a : ℂ → E) (s : ℝ) : 0 ≤ sliceSqNormIntegral a s :=
  intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => by positivity)

lemma intervalIntegrable_sq_norm_vertical_slice {E : Type} [NormedAddCommGroup E] {a : ℂ → E} (ha : ContinuousOn a (leftHalfPlane 0))
    {s : ℝ} (hs : s < 0) : IntervalIntegrable (fun θ : ℝ => ‖a (s + θ * Complex.I)‖ ^ 2)
      MeasureTheory.volume 0 Real.pi :=
  ((continuous_apply_ofReal_add_mul_I ha hs).norm.pow 2).intervalIntegrable _ _

lemma sliceSqNormIntegral_le_add_of_forall_sq_norm_le {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup E₃] {a : ℂ → E₁} {b : ℂ → E₂} {c : ℂ → E₃}
    (ha : ContinuousOn a (leftHalfPlane 0)) (hb : ContinuousOn b (leftHalfPlane 0)) (hc : ContinuousOn c (leftHalfPlane 0))
    {s : ℝ} (hs : s < 0) (P Q : ℝ)
    (H : ∀ θ : ℝ, ‖a (s + θ * Complex.I)‖ ^ 2 ≤
      P * ‖b (s + θ * Complex.I)‖ ^ 2 + Q * ‖c (s + θ * Complex.I)‖ ^ 2) :
    sliceSqNormIntegral a s ≤ P * sliceSqNormIntegral b s + Q * sliceSqNormIntegral c s := by
  have ib := (intervalIntegrable_sq_norm_vertical_slice hb hs).const_mul P
  have ic := (intervalIntegrable_sq_norm_vertical_slice hc hs).const_mul Q
  unfold sliceSqNormIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ib ic]
  exact intervalIntegral.integral_mono_on Real.pi_pos.le (intervalIntegrable_sq_norm_vertical_slice ha hs) (ib.add ic) (fun θ _ => H θ)

lemma sliceSqNormIntegral_le_pi_mul_sq_of_norm_le {E : Type} [NormedAddCommGroup E] {a : ℂ → E} (ha : ContinuousOn a (leftHalfPlane 0))
    {s c : ℝ} (hs : s < 0) (H : ∀ θ : ℝ, ‖a (s + θ * Complex.I)‖ ≤ c) :
    sliceSqNormIntegral a s ≤ Real.pi * c ^ 2 := by
  have h : sliceSqNormIntegral a s ≤ ∫ _θ in (0 : ℝ)..Real.pi, c ^ 2 := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (intervalIntegrable_sq_norm_vertical_slice ha hs)
      (intervalIntegrable_const) (fun θ _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (H θ) 2
  simpa using h

lemma continuousOn_fderiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℂ → E}
    (ha : ContDiffOn ℝ ∞ a (leftHalfPlane 0)) (v : ℂ) : ContinuousOn (fun w => fderiv ℝ a w v) (leftHalfPlane 0) :=
  (ha.continuousOn_fderiv_of_isOpen (isOpen_leftHalfPlane 0) (by simp)).clm_apply continuousOn_const

lemma norm_apply_of_isOrthogonalComplexStructure {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →L[ℝ] E}
    (hJ : IsOrthogonalComplexStructure J) (v : E) : ‖J v‖ = ‖v‖ := by
  have h : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.2, hJ.1, inner_neg_right,
      neg_neg]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma sub_mul_le_of_sqrt_estimates {N A R D L g h : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 1000)
    (g1 : 1 / 3 ≤ g) (g2 : g ≤ 1) (hgap : g ^ 2 * N ≤ A) (hR : R ≤ h ^ 2 * N)
    (hD : D ≤ 2 * (h * (1 + h)) ^ 2 * N + 2 * h ^ 2 * A)
    (hL : 4 * A - 6 * √A * √R - 2 * √N * √D ≤ L) : (4 * g ^ 2 - 72 * h) * N ≤ L := by
  have hg : 1 / 9 ≤ g ^ 2 := by nlinarith
  have hg1 : g ^ 2 ≤ 1 := by nlinarith
  have hNA : N ≤ 9 * A := by nlinarith
  set a := √A with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a ^ 2 = A := Real.sq_sqrt hA
  have s1 : √N ≤ 3 * a := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have s2 : √R ≤ 3 * h * a := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : h ^ 2 * N ≤ h ^ 2 * (9 * A) := mul_le_mul_of_nonneg_left hNA (by positivity)
    nlinarith
  have s3 : √D ≤ 9 * h * a := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : (1 + h) ^ 2 ≤ 2 := by nlinarith
    have e2 : 2 * (h * (1 + h)) ^ 2 * N ≤ 2 * (h ^ 2 * 2) * (9 * A) := by
      have : (h * (1 + h)) ^ 2 ≤ h ^ 2 * 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
      exact mul_le_mul (by linarith) hNA hN (by positivity)
    have e3 : 0 ≤ h ^ 2 * A := by positivity
    nlinarith
  have t1 : a * √R ≤ a * (3 * h * a) := mul_le_mul_of_nonneg_left s2 ha0
  have t2 : √N * √D ≤ (3 * a) * (9 * h * a) :=
    mul_le_mul s1 s3 (Real.sqrt_nonneg _) (by positivity)
  have t3 : (4 - 72 * h) * A ≤ L := by nlinarith
  have hmul : (4 - 72 * h) * (g ^ 2 * N) ≤ (4 - 72 * h) * A :=
    mul_le_mul_of_nonneg_left hgap (by linarith)
  have t5 : 0 ≤ h * (1 - g ^ 2) * N := by
    have : 0 ≤ 1 - g ^ 2 := by linarith
    positivity
  nlinarith

lemma derivAlongReal_clm_apply_eq_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {Z : ℂ → E →L[ℝ] E} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane 0)) (hZ : ContDiffOn ℝ ∞ Z (leftHalfPlane 0))
    {w : ℂ} (hw : w ∈ leftHalfPlane 0) : derivAlongReal (fun w => Z w (f w)) w = derivAlongReal Z w (f w) + Z w (derivAlongReal f w) := by
  have hn := (isOpen_leftHalfPlane 0).mem_nhds hw
  have h1 : HasFDerivAt f (fderiv ℝ f w) w :=
    ((hf.differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
  have h2 : HasFDerivAt Z (fderiv ℝ Z w) w :=
    ((hZ.differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
  unfold derivAlongReal
  rw [(h2.clm_apply h1).fderiv]
  simp [add_comm]

lemma sq_norm_derivAlongReal_clm_apply_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J Y : E →L[ℝ] E}
    {f : ℂ → E} {Z : ℂ → E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (hf : ContDiffOn ℝ ∞ f (leftHalfPlane 0))
    (hZ : ContDiffOn ℝ ∞ Z (leftHalfPlane 0)) (heq : ∀ w ∈ leftHalfPlane 0, derivAlongReal f w = J (twistedDerivAlongImag Y f w) + Z w (f w))
    {w : ℂ} {h : ℝ} (hw : w ∈ leftHalfPlane 0) (hZw : ‖Z w‖ ≤ h) (hdZ : ‖derivAlongReal Z w‖ ≤ h) :
    ‖derivAlongReal (fun w => Z w (f w)) w‖ ^ 2 ≤
      2 * (h * (1 + h)) ^ 2 * ‖f w‖ ^ 2 + 2 * h ^ 2 * ‖twistedDerivAlongImag Y f w‖ ^ 2 := by
  have h0 : 0 ≤ h := (norm_nonneg _).trans hZw
  have a1 : ‖Z w (f w)‖ ≤ h * ‖f w‖ :=
    ((Z w).le_opNorm _).trans (mul_le_mul_of_nonneg_right hZw (norm_nonneg _))
  have a2 : ‖derivAlongReal Z w (f w)‖ ≤ h * ‖f w‖ :=
    ((derivAlongReal Z w).le_opNorm _).trans (mul_le_mul_of_nonneg_right hdZ (norm_nonneg _))
  have a3 : ‖derivAlongReal f w‖ ≤ ‖twistedDerivAlongImag Y f w‖ + h * ‖f w‖ := by
    rw [heq w hw]
    exact (norm_add_le _ _).trans (by rw [norm_apply_of_isOrthogonalComplexStructure hJ]; linarith)
  have a4 : ‖Z w (derivAlongReal f w)‖ ≤ h * (‖twistedDerivAlongImag Y f w‖ + h * ‖f w‖) :=
    ((Z w).le_opNorm _).trans (mul_le_mul hZw a3 (norm_nonneg _) h0)
  have a5 : ‖derivAlongReal (fun w => Z w (f w)) w‖ ≤ h * (1 + h) * ‖f w‖ + h * ‖twistedDerivAlongImag Y f w‖ := by
    rw [derivAlongReal_clm_apply_eq_add hf hZ hw]
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have a6 := pow_le_pow_left₀ (norm_nonneg _) a5 2
  nlinarith [sq_nonneg (h * (1 + h) * ‖f w‖ - h * ‖twistedDerivAlongImag Y f w‖)]

lemma hasDerivAt_exp_mul (a s : ℝ) : HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * s)) s := by
  have h : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
  exact h.exp.congr_deriv (mul_comm _ _)

lemma deriv_deriv_exp_sub_mul_exp (K M a b s : ℝ) :
    deriv (deriv fun s => K * (Real.exp (a * s) - M * Real.exp (b * s))) s =
      K * (a ^ 2 * Real.exp (a * s) - M * b ^ 2 * Real.exp (b * s)) := by
  have h1 : deriv (fun s => K * (Real.exp (a * s) - M * Real.exp (b * s))) =
      fun s => K * (a * Real.exp (a * s) - M * (b * Real.exp (b * s))) :=
    funext fun s => (((hasDerivAt_exp_mul a s).sub ((hasDerivAt_exp_mul b s).const_mul M)).const_mul K).deriv
  rw [h1]
  have h2 := (((hasDerivAt_exp_mul a s).const_mul a).sub (((hasDerivAt_exp_mul b s).const_mul b).const_mul M)).const_mul K
  exact h2.deriv.trans (by ring)

end VerticalSliceDecay
open VerticalSliceDecay

theorem sharpDecayOnHalfCylinder_of_comparison [Fact CircleNormSqSecondDerivBound] [Fact SecondOrderComparison] : SharpDecayOnHalfCylinder := by
  intro E _ _ _ J Y n g c f Z hTw hnJ g1 g2 hf hZ hPer heq hb hgap
  have hJ := hTw.isOrthogonalComplexStructure
  have hm2 : (-2 : ℂ) ∈ leftHalfPlane (-1) := by simp [leftHalfPlane]
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb (-2) hm2).2.2
  have hρ : ContDiffOn ℝ ∞ (fun w => Z w (f w)) (leftHalfPlane 0) := hZ.clm_apply hf
  obtain ⟨hN2, hdd⟩ := (Fact.out : CircleNormSqSecondDerivBound) E J Y n 0 f (fun w => Z w (f w)) hTw hnJ hf hρ hPer heq
  have cf := hf.continuousOn
  have cρ := hρ.continuousOn
  have cdρ : ContinuousOn (derivAlongReal fun w => Z w (f w)) (leftHalfPlane 0) := continuousOn_fderiv_apply hρ 1
  have cY : ContinuousOn (twistedDerivAlongImag Y f) (leftHalfPlane 0) :=
    (continuousOn_fderiv_apply hf Complex.I).sub (Y.continuous.comp_continuousOn cf)
  have hbl : ∀ {s : ℝ}, s < -1 → ∀ θ : ℝ, ‖Z (s + θ * Complex.I)‖ ≤ c * Real.exp (s / 2) ∧
      ‖derivAlongReal Z (s + θ * Complex.I)‖ ≤ c * Real.exp (s / 2) ∧ ‖f (s + θ * Complex.I)‖ ≤ c := by
    intro s hs θ
    simpa using hb _ (ofReal_add_mul_I_mem_leftHalfPlane θ hs)
  have hNb : ∀ {s : ℝ}, s < -1 → sliceSqNormIntegral f s ≤ Real.pi * c ^ 2 := fun hs =>
    sliceSqNormIntegral_le_pi_mul_sq_of_norm_le cf (by linarith) fun θ => (hbl hs θ).2.2
  have hkey : ∀ {s : ℝ}, s < -1 → c * Real.exp (s / 2) ≤ 1 / 1000 →
      (4 * g ^ 2 - 72 * (c * Real.exp (s / 2))) * sliceSqNormIntegral f s ≤ deriv (deriv (sliceSqNormIntegral f)) s := by
    intro s hs hh
    have hs0 : s < 0 := by linarith
    have hR : sliceSqNormIntegral (fun w => Z w (f w)) s ≤ (c * Real.exp (s / 2)) ^ 2 * sliceSqNormIntegral f s := by
      have := sliceSqNormIntegral_le_add_of_forall_sq_norm_le cρ cf cf hs0 ((c * Real.exp (s / 2)) ^ 2) 0 fun θ => by
        have h1 : ‖Z (s + θ * Complex.I) (f (s + θ * Complex.I))‖ ≤
            c * Real.exp (s / 2) * ‖f (s + θ * Complex.I)‖ :=
          ((Z _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbl hs θ).1 (norm_nonneg _))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h2
        simpa using h2
      simpa using this
    have hD := sliceSqNormIntegral_le_add_of_forall_sq_norm_le cdρ cf cY hs0 (2 * (c * Real.exp (s / 2) * (1 + c * Real.exp (s / 2))) ^ 2)
      (2 * (c * Real.exp (s / 2)) ^ 2) fun θ =>
        sq_norm_derivAlongReal_clm_apply_le hJ hf hZ heq (ofReal_add_mul_I_mem_leftHalfPlane θ hs0) (hbl hs θ).1 (hbl hs θ).2.1
    exact sub_mul_le_of_sqrt_estimates (sliceSqNormIntegral_nonneg _ _) (sliceSqNormIntegral_nonneg _ _) (by positivity) hh g1 g2 (hgap s hs0) hR hD
      (hdd s hs0).2
  set B : ℝ := 1000 * (c + 1) with hB
  have hB0 : 0 < B := by positivity
  set X : ℝ := -2 * Real.log B with hX
  set M : ℝ := 100 * (c + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  set W : ℝ := Real.pi * c ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set K : ℝ := 2 * W * Real.exp (-(2 * g) * X) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlog : 1 ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le hB0]
    have := Real.exp_one_lt_d9
    nlinarith
  have hX1 : X < -1 := by rw [hX]; linarith
  have huX : Real.exp (X / 2) = 1 / B := by
    have : X / 2 = -Real.log B := by rw [hX]; ring
    rw [this, Real.exp_neg, Real.exp_log hB0, one_div]
  have hexp : ∀ s : ℝ, Real.exp ((2 * g + 1 / 2) * s) = Real.exp (2 * g * s) * Real.exp (s / 2) := by
    intro s
    rw [← Real.exp_add]; congr 1; ring
  have hu : ∀ {s : ℝ}, s ≤ X → 0 < Real.exp (s / 2) ∧ Real.exp (s / 2) * B ≤ 1 := by
    intro s hs
    refine ⟨Real.exp_pos _, ?_⟩
    have h1 : Real.exp (s / 2) ≤ 1 / B := by
      rw [← huX]; exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (s / 2) * B ≤ 1 / B * B := mul_le_mul_of_nonneg_right h1 hB0.le
      _ = 1 := by field_simp
  have hMu : ∀ {s : ℝ}, s ≤ X → M * Real.exp (s / 2) ≤ 1 / 10 ∧ c * Real.exp (s / 2) ≤ 1 / 1000 := by
    intro s hs
    obtain ⟨h0, h1⟩ := hu hs
    rw [hB] at h1
    rw [hM]
    constructor <;> nlinarith
  have hvd := fun s => deriv_deriv_exp_sub_mul_exp K M (2 * g) (2 * g + 1 / 2) s
  have hvc : ContDiff ℝ 2 fun s : ℝ => K * (Real.exp (2 * g * s) - M * Real.exp ((2 * g + 1 / 2) * s)) := by
    fun_prop
  have hNc : ContDiffOn ℝ 2 (sliceSqNormIntegral f) (Set.Iic X) :=
    hN2.mono fun s hs => lt_of_le_of_lt (Set.mem_Iic.1 hs) (by linarith)
  have hcomp := (Fact.out : SecondOrderComparison) (sliceSqNormIntegral f)
    (fun s => K * (Real.exp (2 * g * s) - M * Real.exp ((2 * g + 1 / 2) * s)))
    (fun s => 4 * g ^ 2 - 72 * (c * Real.exp (s / 2))) (fun _ => 0) X g 0 W hNc hvc.contDiffOn
    le_rfl (by linarith) ?_ ?_
  · refine ⟨K, fun s hs => ?_⟩
    by_cases hsX : s ≤ X
    · have h1 : sliceSqNormIntegral f s ≤ K * (Real.exp (2 * g * s) - M * Real.exp ((2 * g + 1 / 2) * s)) :=
        hcomp s hsX
      have h2 : 0 ≤ K * (M * Real.exp ((2 * g + 1 / 2) * s)) := by positivity
      nlinarith
    · have hs1 : s < -1 := by linarith
      have h1 := hNb hs1
      have h2 : 1 ≤ Real.exp (-(2 * g) * X) * Real.exp (2 * g * s) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        push Not at hsX
        nlinarith
      have h3 : K * Real.exp (2 * g * s) = 2 * W * (Real.exp (-(2 * g) * X) * Real.exp (2 * g * s)) := by
        rw [hK]; ring
      rw [h3]
      nlinarith
  · intro s hs
    have hsX := hs.le
    have hs1 : s < -1 := by linarith
    obtain ⟨h0, h1⟩ := hu hsX
    obtain ⟨h2, h3⟩ := hMu hsX
    have hE := Real.exp_pos (2 * g * s)
    have hg9 : 1 / 9 ≤ g ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show g ^ 2 ≤ 4 * g ^ 2 - 72 * (c * Real.exp (s / 2))
      nlinarith
    · simpa using hkey hs1 h3
    · rw [hvd s, hexp s]
      have e : (4 * g ^ 2 - 72 * (c * Real.exp (s / 2))) * (K * (Real.exp (2 * g * s) -
          M * (Real.exp (2 * g * s) * Real.exp (s / 2)))) - 0 -
          K * ((2 * g) ^ 2 * Real.exp (2 * g * s) - M * (2 * g + 1 / 2) ^ 2 *
            (Real.exp (2 * g * s) * Real.exp (s / 2))) =
          K * Real.exp (2 * g * s) * Real.exp (s / 2) *
            (M * (2 * g + 1 / 4) - 72 * c * (1 - M * Real.exp (s / 2))) := by ring
      have e2 : 0 ≤ M * (2 * g + 1 / 4) - 72 * c * (1 - M * Real.exp (s / 2)) := by
        have : 0 ≤ M * Real.exp (s / 2) := by positivity
        have e3 : 72 * c * (1 - M * Real.exp (s / 2)) ≤ 72 * c := by nlinarith
        have e4 : M * (11 / 12) ≤ M * (2 * g + 1 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0
        rw [hM] at e4 ⊢
        nlinarith
      have e5 := mul_nonneg (mul_nonneg (mul_nonneg hK0 hE.le) h0.le) e2
      linarith
    · simp only [hexp]
      have : 0 ≤ K * Real.exp (2 * g * s) * (1 - M * Real.exp (s / 2)) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    · simpa using hNb hs1
  · have hs := hMu (le_refl X)
    have h1 := hNb hX1
    have h2 : K * Real.exp (2 * g * X) = 2 * W := by
      rw [hK, mul_assoc, ← Real.exp_add]
      simp
    simp only [hexp]
    have h3 : K * (Real.exp (2 * g * X) - M * (Real.exp (2 * g * X) * Real.exp (X / 2))) =
        K * Real.exp (2 * g * X) * (1 - M * Real.exp (X / 2)) := by ring
    rw [h3, h2]
    have := hs.1
    nlinarith

instance instFactSharpDecayOnHalfCylinder [Fact CircleNormSqSecondDerivBound] [Fact SecondOrderComparison] : Fact SharpDecayOnHalfCylinder :=
  ⟨sharpDecayOnHalfCylinder_of_comparison⟩

end MonopoleEquations
