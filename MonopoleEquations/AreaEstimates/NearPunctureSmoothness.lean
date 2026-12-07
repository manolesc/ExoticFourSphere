import MonopoleEquations.AreaEstimates.NearPunctureTwistedCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NearPunctureCoordinates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem contDiff_of_isSmoothDiffeoFamily {W : Set (ℝ × ℝ)} (hW : IsOpen W) {f : ℝ × ℝ → ℂ → ℂ} (h : IsSmoothDiffeoFamily W f) {p : ℝ × ℝ}
    (hp : p ∈ W) : ContDiff ℝ ∞ (f p) := by
  obtain ⟨g, hd⟩ := h
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 := hd.contDiffOn_map.contDiffAt ((hW.prod isOpen_univ).mem_nhds (x := (p, x)) ⟨hp, trivial⟩)
  exact h1.comp x ((contDiffAt_const).prodMk contDiffAt_id)

theorem contDiff_complexCoordinate {P : LengthIndependentData} (hP : P.StandardHypotheses) {τ B : ℝ} (hB : P.baseBound - 1 < B) : ContDiff ℝ ∞ (P.complexCoordinate τ B) :=
  contDiff_of_isSmoothDiffeoFamily (W := P.admissibleParams) (isOpen_lt continuous_const continuous_snd) hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2 (p := (τ, B)) hB

theorem contDiff_twistedCoordinate {P : LengthIndependentData} (hP : P.StandardHypotheses) {l a : ℝ} (hl : 10 < l) : ContDiff ℝ ∞ (P.twistedCoordinate l a) :=
  contDiff_of_isSmoothDiffeoFamily (W := {p : ℝ × ℝ | 10 < p.1}) (isOpen_lt continuous_const continuous_fst) hP.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
    (p := (l, a)) hl

def punctureDepthThreshold (P : LengthIndependentData) (b2 : ℝ) : ℝ := 100 + P.constants.initialDepth + |b2|

theorem eventually_mem_densityDomain_near_puncture [Fact PunctureEstimatesHold] {P : LengthIndependentData} (hP : P.StandardHypotheses) {b2 t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B)
    {x0 : ℂ} {j k : ℤ} (hG : x0 ∈ P.densityDomain t) (h1 : ‖x0 - rectangularLatticePoint P.baseModulus j k‖ < 1)
    (hT : punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k))|) :
    ∀ᶠ x in 𝓝 x0, x ∈ P.densityDomain t ∧ ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 ∧ punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| ∧
      (logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) < 0 ↔ logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k)) < 0) ∧
      (0 < (x - rectangularLatticePoint P.baseModulus j k).re ↔ 0 < (x0 - rectangularLatticePoint P.baseModulus j k).re) := by
  have hl := le_baseModulus hP
  have hTb : 0 < punctureDepthThreshold P b2 := by unfold punctureDepthThreshold; linarith [abs_nonneg b2, hP.isAdmissible.twenty_le_initialDepth]
  have H : LengthIndependentData.PunctureCoordSpec P.baseModulus := (Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)
  have hT100 : 100 ≤ |logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k))| := by
    unfold punctureDepthThreshold at hT; linarith [abs_nonneg b2, hP.isAdmissible.twenty_le_initialDepth]
  have hp := ne_punctures_and_norm_small_of_deep_cusp hP h1 hT100
  have hGo : ∀ᶠ x in 𝓝 x0, x ∈ P.densityDomain t := by
    have ho := hP.densityProperties.isOpen_density_domain
    have hc : Continuous fun x : ℂ => (((t, τ, B) : ℝ × ℝ × ℝ), x) := continuous_const.prodMk continuous_id
    have hm := (ho.preimage hc).mem_nhds (x := x0) (by
      refine ⟨by linarith [hD.1], ?_, hG⟩
      have htl : 0 < scaleOfModulus P.constants P.baseModulus := by unfold scaleOfModulus; have := hP.isAdmissible.one_le_lengthOffset; positivity
      rw [abs_of_nonneg ht.1]; linarith [ht.2])
    filter_upwards [hm] with x hx using hx.2.2
  have hva : AnalyticAt ℂ (twistCoordOfLog P.baseModulus) (x0 - rectangularLatticePoint P.baseModulus j k) := (H.analyticAt_twistCoordOfLog _ (by linarith) hp.2.2.1).1
  have hcv : ContinuousAt (fun x => logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))) x0 := by
    have h2 : ContinuousAt (fun x => twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) x0 :=
      ContinuousAt.comp_of_eq (g := twistCoordOfLog P.baseModulus) (f := fun x : ℂ => x - rectangularLatticePoint P.baseModulus j k) hva.continuousAt
        (continuousAt_id.sub continuousAt_const) rfl
    exact ContinuousAt.comp_of_eq (g := Real.log) (Real.continuousAt_log (norm_ne_zero_iff.mpr hp.1)) h2.norm rfl
  set r0 := logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k))
  have hε : 0 < |r0| - punctureDepthThreshold P b2 := by linarith
  have hL := hcv.eventually (Metric.ball_mem_nhds r0 hε)
  have hre : 0 < |(x0 - rectangularLatticePoint P.baseModulus j k).re| := abs_pos.mpr hp.2.2.2.1
  have hb := Metric.ball_mem_nhds x0 (lt_min hre (by linarith : (0:ℝ) < 1 - ‖x0 - rectangularLatticePoint P.baseModulus j k‖))
  filter_upwards [hGo, hL, hb] with x hx hxL hxb
  rw [Metric.mem_ball, dist_eq_norm] at hxb
  rw [Real.dist_eq] at hxL
  have hd : x - rectangularLatticePoint P.baseModulus j k = (x - x0) + (x0 - rectangularLatticePoint P.baseModulus j k) := by ring
  have hx1 : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 := by
    rw [hd]; have := norm_add_le (x - x0) (x0 - rectangularLatticePoint P.baseModulus j k); have := min_le_right |(x0 - rectangularLatticePoint P.baseModulus j k).re| (1 - ‖x0 - rectangularLatticePoint P.baseModulus j k‖); linarith
  have hxr : |(x - rectangularLatticePoint P.baseModulus j k).re - (x0 - rectangularLatticePoint P.baseModulus j k).re| < |(x0 - rectangularLatticePoint P.baseModulus j k).re| := by
    have e : (x - rectangularLatticePoint P.baseModulus j k).re - (x0 - rectangularLatticePoint P.baseModulus j k).re = (x - x0).re := by simp
    rw [e]; have := Complex.abs_re_le_norm (x - x0); have := min_le_left |(x0 - rectangularLatticePoint P.baseModulus j k).re| (1 - ‖x0 - rectangularLatticePoint P.baseModulus j k‖); linarith
  refine ⟨hx, hx1, ?_, ?_, ?_⟩
  · rcases le_or_gt 0 r0 with h | h
    · rw [abs_of_nonneg h] at hε hxL
      rw [abs_lt] at hxL
      have : 0 < logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) := by linarith
      rw [abs_of_pos this]; linarith
    · rw [abs_of_neg h] at hε hxL
      rw [abs_lt] at hxL
      have : logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) < 0 := by linarith
      rw [abs_of_neg this]; linarith
  · rw [abs_lt] at hxL
    rcases le_or_gt 0 r0 with h | h
    · rw [abs_of_nonneg h] at hε hxL; constructor <;> intro h' <;> linarith
    · rw [abs_of_neg h] at hε hxL; constructor <;> intro h' <;> linarith
  · rw [abs_lt] at hxr
    rcases le_or_gt 0 (x0 - rectangularLatticePoint P.baseModulus j k).re with h | h
    · rw [abs_of_nonneg h] at hxr
      constructor <;> intro h' <;> linarith
    · rw [abs_of_neg h] at hxr
      constructor <;> intro h' <;> linarith

theorem ite_eq_ite_of_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : α) :
    (if p then a else b) = if q then a else b := by
  by_cases hq : q
  · rw [if_pos (h.mpr hq), if_pos hq]
  · rw [if_neg (mt h.mp hq), if_neg hq]

theorem logNorm_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (w : ℂ) : logNorm ((s : ℂ) * w) = logNorm w := by
  rcases hs with rfl | rfl <;> simp [logNorm]

theorem exists_analyticAt_cusp_coordinate [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] {P : LengthIndependentData} (hP : P.StandardHypotheses) {b2 : ℝ}
    (hb2 : ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, b2 ≤ P.cuspDepthOfData x →
      P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)))
    {t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B) {x0 : ℂ} {j k : ℤ} (hG : x0 ∈ P.densityDomain t)
    (h1 : ‖x0 - rectangularLatticePoint P.baseModulus j k‖ < 1) (hT : punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k))|) :
    ∃ (G : ℂ → ℂ) (s : ℝ), (s = 1 ∨ s = -1) ∧ AnalyticAt ℂ G (P.complexCoordinate τ B x0) ∧ deriv G (P.complexCoordinate τ B x0) ≠ 0 ∧
      ∀ᶠ x in 𝓝 x0, exp ((s : ℂ) * G (P.complexCoordinate τ B x)) = P.radialTwistMap 1 (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) ∧
        P.cuspDepthOfData x = -2 * (G (P.complexCoordinate τ B x)).re ∧
        selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData x) + 2 * logNorm (deriv G (P.complexCoordinate τ B x)) = P.density t τ B x := by
  have h0 := le_baseModulus hP
  have hTb : 100 ≤ punctureDepthThreshold P b2 := by unfold punctureDepthThreshold; linarith [abs_nonneg b2, hP.isAdmissible.twenty_le_initialDepth]
  set l := P.rampedModulus τ with hldef
  set a := 1 - smoothStep (τ - 2) with hadef
  set w₀ := twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k) with hv0def
  have hl : P.baseModulus ≤ l := (hP.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have hp := ne_punctures_and_norm_small_of_deep_cusp hP h1 (by linarith)
  have hB : P.baseBound - 1 < B := by linarith [hD.1]
  set K : ℂ := P.periodLatticePoint τ B j k + if 0 < (x0 - rectangularLatticePoint P.baseModulus j k).re then (((smoothStep (τ - 4) * B / 2 : ℝ)) : ℂ)
        else -(((smoothStep (τ - 4) * B / 2 : ℝ)) : ℂ) + ((LengthIndependentData.rotationAngle τ : ℝ) : ℂ) * I with hK
  have hZ0 : P.complexCoordinate τ B x0 = P.twistedCoordinate l a (x0 - rectangularLatticePoint P.baseModulus j k) + K := complexCoordinate_eq_near_puncture hP hB h1 (by linarith)
  set W0' := P.twistedCoordinate l a (x0 - rectangularLatticePoint P.baseModulus j k) with hW0'
  have Hl : LengthIndependentData.PunctureCoordSpec l := (Fact.out : PunctureEstimatesHold) l (by linarith)
  have hfW : twistCoordOfLog l W0' = P.radialTwistMap a w₀ := twistCoordOfLog_twistedCoordinate hP h1 (by linarith) hl a
  have hfW0 : twistCoordOfLog l W0' ≠ 0 := by
    rw [hfW, LengthIndependentData.radialTwistMap]; exact mul_ne_zero hp.1 (Complex.exp_ne_zero _)
  have hW0n : W0' ≠ -puncturePos l := by intro e; rw [e, twistCoordOfLog_neg_puncturePos Hl] at hfW0; exact hfW0 rfl
  have hW0s : ‖W0'‖ < 1 := norm_twistedCoordinate_lt_one hP hl h1
  have hana := Hl.analyticAt_twistCoordOfLog W0' (by linarith) hW0n
  set f : ℂ → ℂ := fun Zv => twistCoordOfLog l (Zv - K) with hf
  set p := P.complexCoordinate τ B x0 with hpdef
  have hpK : p - K = W0' := by rw [hZ0]; ring
  have hfa : AnalyticAt ℂ f p :=
    AnalyticAt.comp_of_eq (g := twistCoordOfLog l) (f := fun Zv => Zv - K) hana.1 (analyticAt_id.sub analyticAt_const) hpK
  have hfp : f p = twistCoordOfLog l W0' := by simp only [hf, hpK]
  have hfp0 : f p ≠ 0 := by rw [hfp]; exact hfW0
  set s : ℝ := if logNorm w₀ < 0 then 1 else -1 with hsdef
  have hs : s = 1 ∨ s = -1 := by rw [hsdef]; split_ifs <;> simp
  have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  set c : ℂ := exp (((1 * punctureTwistAngle w₀ : ℝ) : ℂ) * I) / exp (((a * punctureTwistAngle w₀ : ℝ) : ℂ) * I) with hc
  have hc0 : c ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hcn : ‖c‖ = 1 := by rw [hc, norm_div, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num
  set G : ℂ → ℂ := fun Zv => (s : ℂ) * (localLog f p Zv + Complex.log c) with hGdef
  have hev := eventually_exp_localLog_eq_and_hasDerivAt hfa hfp0
  have hGd : ∀ q, HasDerivAt (localLog f p) (deriv f q / f q) q → HasDerivAt G ((s : ℂ) * (deriv f q / f q)) q :=
    fun q hq => (hq.add_const _).const_mul _
  have hfd : ∀ q, deriv f q = deriv (twistCoordOfLog l) (q - K) := fun q => deriv_comp_sub_const (f := twistCoordOfLog l) K q
  refine ⟨G, s, hs, ?_, ?_, ?_⟩
  · exact analyticAt_const.mul ((hev.self_of_nhds).2.2.1.add analyticAt_const)
  · rw [(hGd p (hev.self_of_nhds).2.2.2).deriv, hfd, hpK]
    refine mul_ne_zero (by rcases hs with h | h <;> rw [h] <;> norm_num) (div_ne_zero hana.2.1 ?_)
    exact hfp0
  · have hevZ := ((contDiff_complexCoordinate hP hB).continuous.continuousAt (x := x0)).eventually hev
    filter_upwards [eventually_mem_densityDomain_near_puncture hP ht hD hG h1 hT, hevZ] with x hx hq
    obtain ⟨hxG, hx1, hxT, hsg, hre⟩ := hx
    obtain ⟨hq0, hqe, hqa, hqd⟩ := hq
    have hpx := ne_punctures_and_norm_small_of_deep_cusp hP hx1 (by linarith)
    have hZx : P.complexCoordinate τ B x = P.twistedCoordinate l a (x - rectangularLatticePoint P.baseModulus j k) + K := by
      rw [complexCoordinate_eq_near_puncture hP hB hx1 (by linarith), hK, ite_eq_ite_of_iff hre]
    have hZK : P.complexCoordinate τ B x - K = P.twistedCoordinate l a (x - rectangularLatticePoint P.baseModulus j k) := by rw [hZx]; ring
    have hbc : punctureTwistAngle (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) = punctureTwistAngle w₀ := by unfold punctureTwistAngle; rw [ite_eq_ite_of_iff hsg]
    have hfZ : f (P.complexCoordinate τ B x) = twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k) * exp (((a * punctureTwistAngle w₀ : ℝ) : ℂ) * I) := by
      simp only [hf, hZK]
      rw [twistCoordOfLog_twistedCoordinate hP hx1 (by linarith) hl a, radialTwistMap_eq_mul_exp P a (by linarith), hbc]
    have hxT' : 100 + P.constants.initialDepth + |b2| < |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| := hxT
    have hUe := cuspDepth_eq_and_density_eq_near_puncture hP hb2 ht hD hxG hx1 hxT' |>.2
    have hUe' := cuspDepth_eq_and_density_eq_near_puncture hP hb2 ht hD hxG hx1 hxT' |>.1
    refine ⟨?_, ?_, ?_⟩
    · simp only [hGdef]
      rw [← mul_assoc, hss, one_mul, Complex.exp_add, hqe, Complex.exp_log hc0, hfZ, hc,
        radialTwistMap_eq_mul_exp P 1 (by linarith), hbc]
      field_simp
    · have hre1 := re_eq_logNorm_of_exp_eq hqe
      simp only [hGdef]
      have : ((s : ℂ) * (localLog f p (P.complexCoordinate τ B x) + Complex.log c)).re = s * (localLog f p (P.complexCoordinate τ B x)).re + s * (Complex.log c).re := by
        simp [Complex.mul_re]; ring
      rw [this, hre1, Complex.log_re, hcn, Real.log_one, hfZ]
      have hlg : logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k) * exp (((a * punctureTwistAngle w₀ : ℝ) : ℂ) * I)) = logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) := by
        simp only [logNorm, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      rw [hlg, hUe']
      rw [hsdef]
      by_cases h : logNorm w₀ < 0
      · rw [if_pos h, abs_of_neg (hsg.mpr h)]; ring
      · rw [if_neg h, abs_of_nonneg (not_lt.mp (mt hsg.mp h))]; ring
    · rw [hUe, (hGd _ hqd).deriv, hfd, hZK, logNorm_sign_mul hs]
      congr 3
      simp only [hf, hZK]
      rfl

end MonopoleEquations.NearPunctureCoordinates
