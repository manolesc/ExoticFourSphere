import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeNeckDensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma exists_pos_le_traceSecondDeriv_logPoleBump_of_annulus (UA : LatticeBumpSumProperties) (L : TraceSecondDerivRules) {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R a b : ℝ} (hR : 0 < R)
    (ha : 0 < a) (hbR : b < R) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → c0 ≤ traceSecondDeriv (logPoleBump ψ R) z := by
  obtain ⟨-, -, hb, -⟩ := UA ψ R hψ hR
  set K : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} with hKdef
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0:ℂ) b).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro z hz; simpa [mem_closedBall, dist_zero_right] using hz.2
  have hcont : ContinuousOn (traceSecondDeriv (logPoleBump ψ R)) K := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h; have := hz.1; rw [h, norm_zero] at this; linarith
    have hs : IsSmoothNear (fun q : ℝ × ℂ => logPoleBump ψ R q.2) ((0:ℝ), z) := by
      have h1 := (hb z hz0).1
      have : Tendsto (fun q : ℝ × ℂ => q.2) (𝓝 ((0:ℝ), z)) (𝓝 z) := continuous_snd.tendsto _
      filter_upwards [this.eventually h1] with q hq
      exact hq.comp q contDiffAt_snd
    have h2 := L.isSmoothNear_traceSecondDeriv hs
    have h3 : ContinuousAt (fun q : ℝ × ℂ => traceSecondDeriv (fun y => logPoleBump ψ R (q.1, y).2) q.2) ((0:ℝ), z) :=
      h2.self_of_nhds.continuousAt
    have h4 : ContinuousAt (fun y : ℂ => ((0:ℝ), y)) z := by fun_prop
    exact (h3.comp h4).continuousWithinAt
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun z h1 h2 => ?_⟩
    have : z ∈ K := ⟨h1, h2⟩
    rw [hE] at this; exact this.elim
  obtain ⟨z0, hz0K, hmin⟩ := hK.exists_isMinOn hne hcont
  have hz00 : z0 ≠ 0 := by
    intro h; have := hz0K.1; rw [h, norm_zero] at this; linarith
  exact ⟨traceSecondDeriv (logPoleBump ψ R) z0, (hb z0 hz00).2.2.1 (by linarith [hz0K.2]), fun z h1 h2 => hmin ⟨h1, h2⟩⟩

lemma twoArtanhHalf_re_nonneg_and_le_one (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : 0 ≤ (twoArtanhHalf (ε : ℂ)).re ∧ (twoArtanhHalf (ε : ℂ)).re ≤ 1 := by
  unfold twoArtanhHalf
  have hw : ((2 + (ε:ℂ)) / (2 - ε)) = (((2 + ε) / (2 - ε) : ℝ) : ℂ) := by push_cast; ring
  have hd : 0 < 2 - ε := by linarith
  have hw1 : 1 ≤ (2 + ε) / (2 - ε) := by rw [le_div_iff₀ hd]; linarith
  rw [hw, Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  constructor
  · exact Real.log_nonneg hw1
  · have := Real.log_le_sub_one_of_pos (by linarith : 0 < (2 + ε) / (2 - ε))
    have h2 : (2 + ε) / (2 - ε) ≤ 2 := by rw [div_le_iff₀ hd]; linarith
    linarith

lemma puncturePos_nonneg_and_le_one (l : ℝ) (hl : 0 ≤ l) : 0 ≤ puncturePos l ∧ puncturePos l ≤ 1 := by
  unfold puncturePos
  apply twoArtanhHalf_re_nonneg_and_le_one
  · positivity
  · have := Real.exp_le_one_iff.2 (by linarith : -(2 * l) ≤ 0); linarith

lemma deriv_deriv_add_period {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, f (x + a) = f x) (x : ℝ) :
    deriv (deriv f) (x + a) = deriv (deriv f) x := by
  have h1 : ∀ x, deriv f (x + a) = deriv f x := by
    intro x
    rw [← deriv_comp_add_const f a x]; congr 1; funext y; exact h y
  rw [← deriv_comp_add_const (deriv f) a x]; congr 1; funext y; exact h1 y

lemma traceSecondDeriv_comp_re (L : TraceSecondDerivRules) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (z : ℂ) :
    traceSecondDeriv (fun y : ℂ => F y.re) z = deriv (deriv F) z.re := by
  have hre : IsSmoothNear (fun y : ℂ => y.re) z := Eventually.of_forall fun y => reCLM.contDiff.contDiffAt
  have hFs : IsSmoothNear F z.re := Eventually.of_forall fun y => hF.contDiffAt
  rw [(L.traceSecondDeriv_comp hre hFs).1, (L.traceSecondDeriv_re z).1, (L.traceSecondDeriv_re z).2]; ring

lemma isSmoothNear_latticeBumpSum (UA : LatticeBumpSumProperties) {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R : ℝ} (hR : 0 < R) {e1 e2 p X : ℂ}
    (hX : (e1, e2, p, X) ∈ latticeBumpSumDomain) : IsSmoothNear (latticeBumpSum ψ R e1 e2 p) X := by
  obtain ⟨ho, hs, -⟩ := UA ψ R hψ hR
  have hc : Continuous (fun y : ℂ => (e1, e2, p, y)) := by fun_prop
  have hn : ∀ᶠ y in 𝓝 X, (e1, e2, p, y) ∈ latticeBumpSumDomain := hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hX)
  filter_upwards [hn] with y hy
  have h1 := hs.contDiffAt (ho.mem_nhds hy)
  have h2 : ContDiffAt ℝ ∞ ((fun q : ℂ × ℂ × ℂ × ℂ => latticeBumpSum ψ R q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
      (fun y : ℂ => (e1, e2, p, y))) y :=
    h1.comp y (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℂ => (e1, e2, p, y)) y)
  exact h2

lemma contDiff_periodicCosecantProfile_of_contDiffOn {sm : ℝ → ℝ} {s : ℝ} (h : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => periodicCosecantProfile sm s q.1 q.2) {q | 4 < q.1})
    {P : ℝ} (hP : 4 < P) : ContDiff ℝ ∞ (periodicCosecantProfile sm s P) := by
  rw [contDiff_iff_contDiffAt]; intro x
  have ho : IsOpen {q : ℝ × ℝ | 4 < q.1} := isOpen_lt continuous_const continuous_fst
  have := h.contDiffAt (ho.mem_nhds (show (P, x) ∈ {q : ℝ × ℝ | 4 < q.1} from hP))
  exact this.comp x (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ => (P, y)) x)

end MonopoleEquations.LatticeNeckDensityPositivity
