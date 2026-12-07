import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem complexDerivDet_eq_of_hasDerivAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (hΦ : DifferentiableAt ℂ Φ z) {a b c d : ℂ}
    (ha : HasDerivAt (fun t => (Φ (t, z.2)).1) a z.1) (hb : HasDerivAt (fun t => (Φ (z.1, t)).1) b z.2)
    (hc : HasDerivAt (fun t => (Φ (t, z.2)).2) c z.1) (hd : HasDerivAt (fun t => (Φ (z.1, t)).2) d z.2) :
    complexDerivDet Φ z = a * d - b * c := by
  have hΦ' : HasFDerivAt Φ (fderiv ℂ Φ z) (z.1, z.2) := by simpa using hΦ.hasFDerivAt
  have e1 : HasDerivAt (fun t => Φ (t, z.2)) (fderiv ℂ Φ z (1, 0)) z.1 :=
    hΦ'.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have e2 : HasDerivAt (fun t => Φ (z.1, t)) (fderiv ℂ Φ z (0, 1)) z.2 :=
    hΦ'.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have f1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.1 e1
  have f2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.1 e1
  have f3 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.2 e2
  have f4 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.2 e2
  have u1 := ha.unique f1
  have u2 := hc.unique f2
  have u3 := hb.unique f3
  have u4 := hd.unique f4
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at u1 u2 u3 u4
  simp only [complexDerivDet, u1, u2, u3, u4]

theorem hasDerivAt_linearFractional (a b c d t : ℂ) (h : c * t + d ≠ 0) :
    HasDerivAt (fun t => (a * t + b) / (c * t + d)) ((a * d - b * c) / (c * t + d) ^ 2) t := by
  have h1 : HasDerivAt (fun t => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have h2 : HasDerivAt (fun t => c * t + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  exact (h1.div h2 h).congr_deriv (by ring)

theorem logAbsDetFDeriv_congr_of_eventuallyEq {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : Φ =ᶠ[𝓝 p] Ψ) : logAbsDetFDeriv Φ p = logAbsDetFDeriv Ψ p := by
  simp only [logAbsDetFDeriv, h.fderiv_eq]

theorem complexDerivDet_congr_of_eventuallyEq {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : Φ =ᶠ[𝓝 p] Ψ) : complexDerivDet Φ p = complexDerivDet Ψ p := by
  simp only [complexDerivDet, h.fderiv_eq]

theorem isHolomorphicWithSignAt_one_of_analyticAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h1 : AnalyticAt ℂ Φ p) (h2 : complexDerivDet Φ p ≠ 0) : IsHolomorphicWithSignAt Φ 1 p :=
  Or.inl ⟨rfl, h1, h2⟩

theorem isHolomorphicWithSignAt_one_congr {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Ψ 1 p) (he : Φ =ᶠ[𝓝 p] Ψ) : IsHolomorphicWithSignAt Φ 1 p := by
  rcases h with ⟨-, h1, h2⟩ | ⟨h, -⟩
  · exact isHolomorphicWithSignAt_one_of_analyticAt (h1.congr he.symm) (by rwa [complexDerivDet_congr_of_eventuallyEq he])
  · norm_num at h

theorem isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq [Fact LogAbsDetFDerivPullbackProperties] {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ 1 p) :
    IsSmoothLocalDiffeomorphAt Φ p ∧ logAbsDetFDeriv Φ p = 2 * logNorm (complexDerivDet Φ p) := by
  obtain ⟨h1, -, -, h4⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ 1 p h
  exact ⟨h1, (h4 rfl).1⟩

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  simp only [logNorm, norm_div]
  exact Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem log_sum_norm_sq_of_eq_mul (h F : Fin 5 → ℂ) (m : ℂ) (hm : m ≠ 0) (hF : ∀ i, F i = h i * m)
    (hpos : ∑ i, ‖F i‖ ^ 2 ≠ 0) :
    Real.log (∑ i, ‖F i‖ ^ 2) = Real.log (∑ i, ‖h i‖ ^ 2) + 2 * logNorm m := by
  have e : ∑ i, ‖F i‖ ^ 2 = (∑ i, ‖h i‖ ^ 2) * ‖m‖ ^ 2 := by
    simp only [hF, norm_mul, mul_pow, Finset.sum_mul]
  have hm' : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hm)
  have hh : (∑ i, ‖h i‖ ^ 2) ≠ 0 := by
    intro h0; rw [e, h0, zero_mul] at hpos; exact hpos rfl
  rw [e, Real.log_mul hh hm', Real.log_pow]
  simp [logNorm]

theorem eqOn_ball_of_eq_off_axes {f g : ComplexTwoSpace → ℝ} {r : ℝ} (hf : ∀ y ∈ ball (0 : ComplexTwoSpace) r, ContinuousAt f y)
    (hg : ∀ y ∈ ball (0 : ComplexTwoSpace) r, ContinuousAt g y)
    (h : ∀ z ∈ ball (0 : ComplexTwoSpace) r, z.1 ≠ 0 → z.2 ≠ 0 → f z = g z) : ∀ z ∈ ball (0 : ComplexTwoSpace) r, f z = g z := by
  intro z hz
  let γ : ℂ → ComplexTwoSpace := fun t => (z.1 + t, z.2 + t)
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = z := by simp [γ]
  have hc : Tendsto γ (𝓝[≠] 0) (𝓝 z) := by
    rw [← hγ0]; exact (hγ.tendsto 0).mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), γ t ∈ ball (0 : ComplexTwoSpace) r :=
    hc.eventually (isOpen_ball.mem_nhds hz)
  have hne1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), z.1 + t ≠ 0 := by
    by_cases h1 : z.1 = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [h1] using ht
    · have : ContinuousAt (fun t : ℂ => z.1 + t) 0 := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually_ne (by simpa using h1))
  have hne2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), z.2 + t ≠ 0 := by
    by_cases h1 : z.2 = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [h1] using ht
    · have : ContinuousAt (fun t : ℂ => z.2 + t) 0 := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually_ne (by simpa using h1))
  have heq : (f ∘ γ) =ᶠ[𝓝[≠] (0 : ℂ)] (g ∘ γ) := by
    filter_upwards [hball, hne1, hne2] with t h1 h2 h3
    exact h _ h1 h2 h3
  have t1 : Tendsto (f ∘ γ) (𝓝[≠] 0) (𝓝 (f z)) := (hf z hz).tendsto.comp hc
  have t2 : Tendsto (g ∘ γ) (𝓝[≠] 0) (𝓝 (g z)) := (hg z hz).tendsto.comp hc
  exact tendsto_nhds_unique t1 (t2.congr' heq.symm)

theorem complexDerivDet_eq_mul_of_upperRight_zero {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (hΦ : DifferentiableAt ℂ Φ z) {a d : ℂ}
    (ha : HasDerivAt (fun t => (Φ (t, z.2)).1) a z.1) (hb : HasDerivAt (fun t => (Φ (z.1, t)).1) 0 z.2)
    (hd : HasDerivAt (fun t => (Φ (z.1, t)).2) d z.2) : complexDerivDet Φ z = a * d := by
  have hc : HasDerivAt (fun t => (Φ (t, z.2)).2) (deriv (fun t => (Φ (t, z.2)).2) z.1) z.1 := by
    have : DifferentiableAt ℂ (fun t => Φ (t, z.2)) z.1 := by
      have hΦ' : DifferentiableAt ℂ Φ (z.1, z.2) := by simpa using hΦ
      exact hΦ'.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
    exact this.snd.hasDerivAt
  rw [complexDerivDet_eq_of_hasDerivAt hΦ ha hb hc hd]; ring

theorem complexDerivDet_eq_mul_of_lowerLeft_zero {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (hΦ : DifferentiableAt ℂ Φ z) {a d : ℂ}
    (ha : HasDerivAt (fun t => (Φ (t, z.2)).1) a z.1) (hc : HasDerivAt (fun t => (Φ (t, z.2)).2) 0 z.1)
    (hd : HasDerivAt (fun t => (Φ (z.1, t)).2) d z.2) : complexDerivDet Φ z = a * d := by
  have hb : HasDerivAt (fun t => (Φ (z.1, t)).1) (deriv (fun t => (Φ (z.1, t)).1) z.2) z.2 := by
    have : DifferentiableAt ℂ (fun t => Φ (z.1, t)) z.2 := by
      have hΦ' : DifferentiableAt ℂ Φ (z.1, z.2) := by simpa using hΦ
      exact hΦ'.comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
    exact this.fst.hasDerivAt
  rw [complexDerivDet_eq_of_hasDerivAt hΦ ha hb hc hd]; ring

def potentialDenominator (u : ComplexTwoSpace) : ℂ := 4 * u.1 * (u.2 - 1) * (u.1 * u.2 - 1) * ((1 + u.1) * u.2 - 1)

theorem logVolumeDensity_eq (u : ComplexTwoSpace) : logVolumeDensity u = Real.log (∑ i, ‖logTwoFormCoefficients u i‖ ^ 2) - 2 * logNorm (potentialDenominator u) := rfl

theorem pullbackPotential_comp_eq_log_sum_sub [Fact LogAbsDetFDerivPullbackProperties] (tb T cmap : ComplexTwoSpace → ComplexTwoSpace) (z : ComplexTwoSpace) (F : Fin 5 → ℂ) (Jt Jc : ℂ)
    (hT : tb =ᶠ[𝓝 (cmap z)] T) (hTh : IsHolomorphicWithSignAt T 1 (cmap z)) (hTJ : complexDerivDet T (cmap z) = Jt)
    (hch : IsHolomorphicWithSignAt cmap 1 z) (hcJ : complexDerivDet cmap z = Jc)
    (hF : ∀ i, F i = logTwoFormCoefficients (T (cmap z)) i * (Jt * Jc * (z.1 * z.2) / potentialDenominator (T (cmap z))))
    (hden : potentialDenominator (T (cmap z)) ≠ 0) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) (hpos : ∑ i, ‖F i‖ ^ 2 ≠ 0) :
    IsHolomorphicWithSignAt (tb ∘ cmap) 1 z ∧ logAbsDetFDeriv tb (cmap z) = 2 * logNorm Jt ∧ logAbsDetFDeriv cmap z = 2 * logNorm Jc ∧
    volumeFormPullback logVolumeDensity (tb ∘ cmap) z = Real.log (∑ i, ‖F i‖ ^ 2) - 2 * logNorm z.1 - 2 * logNorm z.2 := by
  have htb : IsHolomorphicWithSignAt tb 1 (cmap z) := isHolomorphicWithSignAt_one_congr hTh hT
  have hJt : Jt ≠ 0 := by
    rcases hTh with ⟨-, -, h⟩ | ⟨h, -⟩
    · rwa [hTJ] at h
    · norm_num at h
  have hJc : Jc ≠ 0 := by
    rcases hch with ⟨-, -, h⟩ | ⟨h, -⟩
    · rwa [hcJ] at h
    · norm_num at h
  obtain ⟨l1, l2⟩ := isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq htb
  obtain ⟨l3, l4⟩ := isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq hch
  have hcomp : IsHolomorphicWithSignAt (tb ∘ cmap) 1 z := by
    have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp tb cmap 1 1 z hch htb
    simpa using this
  refine ⟨hcomp, ?_, by rw [l4, hcJ], ?_⟩
  · rw [l2, complexDerivDet_congr_of_eventuallyEq hT, hTJ]
  have hlj := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp tb cmap z l3 l1).1
  have e1 : tb (cmap z) = T (cmap z) := hT.eq_of_nhds
  simp only [volumeFormPullback, Function.comp_apply, hlj, l2, l4, complexDerivDet_congr_of_eventuallyEq hT, hTJ, hcJ, e1, logVolumeDensity_eq]
  have hm : Jt * Jc * (z.1 * z.2) / potentialDenominator (T (cmap z)) ≠ 0 := by
    apply div_ne_zero _ hden; exact mul_ne_zero (mul_ne_zero hJt hJc) (mul_ne_zero hz1 hz2)
  rw [log_sum_norm_sq_of_eq_mul _ F _ hm hF hpos, logNorm_div (mul_ne_zero (mul_ne_zero hJt hJc) (mul_ne_zero hz1 hz2)) hden,
    logNorm_mul (mul_ne_zero hJt hJc) (mul_ne_zero hz1 hz2), logNorm_mul hJt hJc, logNorm_mul hz1 hz2]
  ring

theorem isSmoothNear_log_sum_norm_sq_div (N : ComplexTwoSpace → Fin 5 → ℂ) (Dn : ComplexTwoSpace → ℂ) (κ : ℝ) (hN : ∀ i, ContDiff ℂ ∞ (fun z => N z i))
    (hD : ContDiff ℂ ∞ Dn) (hD0 : Dn 0 ≠ 0) (hS0 : ∑ i, ‖N 0 i / Dn 0‖ ^ 2 ≠ 0) :
    IsSmoothNear (fun z => Real.log (∑ i, ‖N z i / Dn z‖ ^ 2) - κ) 0 := by
  have hq : ∀ y, Dn y ≠ 0 → ∀ i, ContDiffAt ℝ ∞ (fun z => ‖N z i / Dn z‖ ^ 2) y := by
    intro y hy i
    have h1 : ContDiffAt ℂ ∞ (fun z => N z i / Dn z) y :=
      ((hN i).contDiffAt).div hD.contDiffAt hy
    exact (contDiff_norm_sq ℝ).contDiffAt.comp y (h1.restrict_scalars ℝ)
  have hS : ∀ y, Dn y ≠ 0 → ContDiffAt ℝ ∞ (fun z => ∑ i, ‖N z i / Dn z‖ ^ 2) y := by
    intro y hy
    exact ContDiffAt.sum (fun i _ => hq y hy i)
  have e1 : ∀ᶠ y in 𝓝 (0 : ComplexTwoSpace), Dn y ≠ 0 := hD.continuous.continuousAt.eventually_ne hD0
  have e2 : ∀ᶠ y in 𝓝 (0 : ComplexTwoSpace), ∑ i, ‖N y i / Dn y‖ ^ 2 ≠ 0 :=
    (hS 0 hD0).continuousAt.eventually_ne hS0
  filter_upwards [e1, e2] with y h1 h2
  exact ((Real.contDiffAt_log.mpr h2).comp y (hS y h1)).sub contDiffAt_const

theorem cutoffNearOne_eq_zero (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (w : ℂ) (h : 1 / 2 < ‖w - 1‖) : k.cutoffNearOne w = 0 := by
  simp only [Parameters.cutoffNearOne, smoothCutoff]
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : (1 / 2 : ℝ) ^ 2 < ‖w - 1‖ ^ 2 := by gcongr
  rw [Complex.normSq_eq_norm_sq]
  have h2 : k.cutoffRadius ^ 2 < 1 / 16 := by nlinarith
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith

theorem cutoffNearOne_eq_one (k : Parameters) (hc : 0 < k.cutoffRadius) (w : ℂ) (h : ‖w - 1‖ < k.cutoffRadius) : k.cutoffNearOne w = 1 := by
  simp only [Parameters.cutoffNearOne, smoothCutoff]
  apply Real.smoothTransition.one_of_one_le
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖w - 1‖ ^ 2 ≤ k.cutoffRadius ^ 2 := by gcongr
  have : ‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  linarith

theorem tubeLogDensityRatio_cornerCoordinates_eq [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (B : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (Rz κ : ℝ)
    (h1 : IsHolomorphicWithSignAt (tubeChart k B) 1 (cornerCoordinates B j z)) (h2 : IsHolomorphicWithSignAt (cornerCoordinates B j) 1 z)
    (hpb : volumeFormPullback logVolumeDensity (cornerChart k B j) z = Rz + κ - 2 * logNorm z.1 - 2 * logNorm z.2)
    (hbz : 2 * logNorm (deriv (endCoordinate B j) (cornerCoordinates B j z).2 / endCoordinate B j (cornerCoordinates B j z).2) =
      κ - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates B j) z + 2 * logNorm (cornerCoordinates B j z).1) :
    tubeLogDensityRatio k B (cornerCoordinates B j z) = Rz - pantsEndLogDensity B j (cornerCoordinates B j z).2 := by
  have l1 := (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq h1).1
  have l2 := (isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq h2).1
  have hlj := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp (tubeChart k B) (cornerCoordinates B j) z l2 l1).1
  simp only [volumeFormPullback, cornerChart, Function.comp_apply] at hpb hlj
  simp only [tubeLogDensityRatio, pantsEndLogDensity]
  rw [hlj] at hpb
  linarith

theorem two_mul_logNorm_eq_of_eq_mul_div {X x1 z1 z2 Jc c : ℂ} (hX : X = c * (x1 / (z1 * z2 * Jc))) (hc : c ≠ 0) (hx : x1 ≠ 0)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hJ : Jc ≠ 0) :
    2 * logNorm X = 2 * logNorm c - 2 * logNorm z1 - 2 * logNorm z2 - 2 * logNorm Jc + 2 * logNorm x1 := by
  rw [hX, logNorm_mul hc (div_ne_zero hx (mul_ne_zero (mul_ne_zero h1 h2) hJ)),
    logNorm_div hx (mul_ne_zero (mul_ne_zero h1 h2) hJ), logNorm_mul (mul_ne_zero h1 h2) hJ, logNorm_mul h1 h2]
  ring

theorem eventually_sum_norm_sq_div_ne_zero (N : ComplexTwoSpace → Fin 5 → ℂ) (Dn : ComplexTwoSpace → ℂ) (hN : ∀ i, ContDiff ℂ ∞ (fun z => N z i))
    (hD : ContDiff ℂ ∞ Dn) (hD0 : Dn 0 ≠ 0) (hS0 : ∑ i, ‖N 0 i / Dn 0‖ ^ 2 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), ∑ i, ‖N z i / Dn z‖ ^ 2 ≠ 0 := by
  have hq : ∀ i, ContinuousAt (fun z => ‖N z i / Dn z‖ ^ 2) 0 := by
    intro i
    have h1 : ContinuousAt (fun z => N z i / Dn z) 0 :=
      ((hN i).continuous.continuousAt).div hD.continuous.continuousAt hD0
    exact (continuous_norm.continuousAt.comp h1).pow 2
  have : ContinuousAt (fun z => ∑ i, ‖N z i / Dn z‖ ^ 2) 0 := by
    simp only [Fin.sum_univ_five]
    exact ((((hq 0).add (hq 1)).add (hq 2)).add (hq 3)).add (hq 4)
  exact this.eventually_ne hS0

theorem eventually_ne_zero_of_continuous {f : ComplexTwoSpace → ℂ} (hf : Continuous f) (h0 : f 0 ≠ 0) : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), f z ≠ 0 :=
  hf.continuousAt.eventually_ne h0

theorem eventually_lt_norm_sub_one {f : ComplexTwoSpace → ℂ} (hf : ContinuousAt f 0) {a : ℝ} (h0 : a < ‖f 0 - 1‖) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), a < ‖f z - 1‖ := by
  have : ContinuousAt (fun z => ‖f z - 1‖) 0 := (hf.sub continuousAt_const).norm
  exact this.eventually (lt_mem_nhds h0)

theorem eventually_norm_sub_one_lt {f : ComplexTwoSpace → ℂ} (hf : ContinuousAt f 0) {a : ℝ} (h0 : ‖f 0 - 1‖ < a) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), ‖f z - 1‖ < a := by
  have : ContinuousAt (fun z => ‖f z - 1‖) 0 := (hf.sub continuousAt_const).norm
  exact this.eventually (gt_mem_nhds h0)

end MonopoleEquations.CornerCoordinateChanges
