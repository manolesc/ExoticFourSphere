import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimate
open PlanarFieldEquations

def smoothTransitionDeriv : ℝ → ℝ := deriv Real.smoothTransition
theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
theorem contDiff_smoothTransitionDeriv : ContDiff ℝ ∞ smoothTransitionDeriv := (contDiff_infty_iff_deriv.mp contDiff_smoothTransition).2
theorem hasDerivAt_smoothTransition (x : ℝ) : HasDerivAt Real.smoothTransition (smoothTransitionDeriv x) x :=
  ((contDiff_smoothTransition.differentiable (by simp)) x).hasDerivAt

theorem smoothTransitionDeriv_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : smoothTransitionDeriv x = 0 := by
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    simp [smoothTransitionDeriv, this.deriv_eq]
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    simp [smoothTransitionDeriv, this.deriv_eq]

theorem exists_abs_smoothTransitionDeriv_le : ∃ B, 0 ≤ B ∧ ∀ x, |smoothTransitionDeriv x| ≤ B := by
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_smoothTransitionDeriv.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max B1 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have h1 := hB1 x hx
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · have : x < 0 ∨ 1 < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx; tauto
    rw [smoothTransitionDeriv_eq_zero this]; simp

def annularBump (R L r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 4 * R - 1) * Real.smoothTransition (4 * L + 3 - 4 * r)
def annularBumpDeriv (R L r : ℝ) : ℝ :=
  4 * smoothTransitionDeriv (4 * r - 4 * R - 1) * Real.smoothTransition (4 * L + 3 - 4 * r) -
    4 * Real.smoothTransition (4 * r - 4 * R - 1) * smoothTransitionDeriv (4 * L + 3 - 4 * r)

theorem hasDerivAt_annularBump (R L r : ℝ) : HasDerivAt (annularBump R L) (annularBumpDeriv R L r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * x - 4 * R - 1) 4 r := by
    simpa using (((hasDerivAt_id r).const_mul 4).sub_const (4 * R)).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => 4 * L + 3 - 4 * x) (-4) r := by
    simpa using ((hasDerivAt_id r).const_mul 4).const_sub (4 * L + 3)
  have h : HasDerivAt (fun x => Real.smoothTransition (4 * x - 4 * R - 1) *
      Real.smoothTransition (4 * L + 3 - 4 * x)) (smoothTransitionDeriv (4 * r - 4 * R - 1) * 4 *
      Real.smoothTransition (4 * L + 3 - 4 * r) + Real.smoothTransition (4 * r - 4 * R - 1) *
      (smoothTransitionDeriv (4 * L + 3 - 4 * r) * -4)) r :=
    ((hasDerivAt_smoothTransition _).comp r h1).mul ((hasDerivAt_smoothTransition _).comp r h2)
  show HasDerivAt (fun x => Real.smoothTransition (4 * x - 4 * R - 1) *
      Real.smoothTransition (4 * L + 3 - 4 * x)) (annularBumpDeriv R L r) r
  exact h.congr_deriv (by simp only [annularBumpDeriv]; ring)

theorem contDiff_annularBump (R L : ℝ) : ContDiff ℝ ∞ (annularBump R L) :=
  (contDiff_smoothTransition.comp (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 4 * R - 1)).mul
    (contDiff_smoothTransition.comp (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => 4 * L + 3 - 4 * r))

theorem annularBump_mem_Icc (R L r : ℝ) : 0 ≤ annularBump R L r ∧ annularBump R L r ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem annularBump_eq_zero_of_le {R L r : ℝ} (h : r ≤ R + 1 / 4) : annularBump R L r = 0 := by
  simp only [annularBump]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem annularBump_eq_zero_of_ge {R L r : ℝ} (h : L + 3 / 4 ≤ r) : annularBump R L r = 0 := by
  simp only [annularBump]; rw [Real.smoothTransition.zero_of_nonpos (x := 4 * L + 3 - 4 * r) (by linarith),
    mul_zero]

theorem annularBump_eq_one {R L r : ℝ} (h1 : R + 1 / 2 ≤ r) (h2 : r ≤ L + 1 / 2) : annularBump R L r = 1 := by
  simp only [annularBump]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (x := 4 * L + 3 - 4 * r) (by linarith), mul_one]

theorem abs_annularBumpDeriv_le {B : ℝ} (hB : ∀ x, |smoothTransitionDeriv x| ≤ B) (R L r : ℝ) : |annularBumpDeriv R L r| ≤ 8 * B := by
  have a1 := hB (4 * r - 4 * R - 1); have a2 := hB (4 * L + 3 - 4 * r)
  have b1 := Real.smoothTransition.nonneg (4 * r - 4 * R - 1)
  have b2 := Real.smoothTransition.le_one (4 * r - 4 * R - 1)
  have b3 := Real.smoothTransition.nonneg (4 * L + 3 - 4 * r)
  have b4 := Real.smoothTransition.le_one (4 * L + 3 - 4 * r)
  simp only [annularBumpDeriv]
  have e1 : |smoothTransitionDeriv (4 * r - 4 * R - 1) * Real.smoothTransition (4 * L + 3 - 4 * r)| ≤ B := by
    rw [abs_mul, abs_of_nonneg b3]
    exact (mul_le_of_le_one_right (abs_nonneg _) b4).trans a1
  have e2 : |Real.smoothTransition (4 * r - 4 * R - 1) * smoothTransitionDeriv (4 * L + 3 - 4 * r)| ≤ B := by
    rw [abs_mul, abs_of_nonneg b1]
    exact (mul_le_of_le_one_left (abs_nonneg _) b2).trans a2
  have := abs_sub (4 * (smoothTransitionDeriv (4 * r - 4 * R - 1) * Real.smoothTransition (4 * L + 3 - 4 * r)))
    (4 * (Real.smoothTransition (4 * r - 4 * R - 1) * smoothTransitionDeriv (4 * L + 3 - 4 * r)))
  rw [abs_mul, abs_mul (4 : ℝ)] at this
  norm_num at this
  calc _ = |4 * (smoothTransitionDeriv (4 * r - 4 * R - 1) * Real.smoothTransition (4 * L + 3 - 4 * r)) -
        4 * (Real.smoothTransition (4 * r - 4 * R - 1) * smoothTransitionDeriv (4 * L + 3 - 4 * r))| := by ring_nf
    _ ≤ _ := this
    _ ≤ 8 * B := by rw [abs_mul] at e1 e2; linarith

def radialAnnularCutoff (R L : ℝ) (z : ℂ) : ℝ := annularBump R L ‖z‖

theorem radialAnnularCutoff_eventuallyEq_zero_of_lt {R L : ℝ} {z : ℂ} (hz : ‖z‖ < R + 1 / 4) : radialAnnularCutoff R L =ᶠ[𝓝 z] fun _ => 0 := by
  have : {y : ℂ | ‖y‖ < R + 1 / 4} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  filter_upwards [this] with y hy using annularBump_eq_zero_of_le (le_of_lt hy)

theorem radialAnnularCutoff_eventuallyEq_zero_of_gt {R L : ℝ} {z : ℂ} (hz : L + 3 / 4 < ‖z‖) : radialAnnularCutoff R L =ᶠ[𝓝 z] fun _ => 0 := by
  have : {y : ℂ | L + 3 / 4 < ‖y‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hz
  filter_upwards [this] with y hy using annularBump_eq_zero_of_ge (le_of_lt hy)

theorem radialAnnularCutoff_eventuallyEq_one {R L : ℝ} {z : ℂ} (h1 : R + 1 / 2 < ‖z‖) (h2 : ‖z‖ < L + 1 / 2) :
    radialAnnularCutoff R L =ᶠ[𝓝 z] fun _ => 1 := by
  have o1 : {y : ℂ | R + 1 / 2 < ‖y‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds h1
  have o2 : {y : ℂ | ‖y‖ < L + 1 / 2} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds h2
  filter_upwards [o1, o2] with y hy1 hy2 using annularBump_eq_one (le_of_lt hy1) (le_of_lt hy2)

theorem contDiff_radialAnnularCutoff {R L : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (radialAnnularCutoff R L) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z = 0
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq (radialAnnularCutoff_eventuallyEq_zero_of_lt (by simp; linarith))
  · exact (contDiff_annularBump R L).contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem norm_fderiv_radialAnnularCutoff_le {R L B : ℝ} (hR : 0 < R) (hB0 : 0 ≤ B) (hB : ∀ x, |smoothTransitionDeriv x| ≤ B) (z : ℂ) :
    ‖fderiv ℝ (radialAnnularCutoff R L) z‖ ≤ 8 * B := by
  by_cases hz : ‖z‖ < R + 1 / 4
  · rw [(radialAnnularCutoff_eventuallyEq_zero_of_lt hz).fderiv_eq]; simp; linarith
  · have hz0 : z ≠ 0 := by
      intro h; subst h; simp at hz; linarith
    have hn : HasFDerivAt (fun y : ℂ => ‖y‖) (fderiv ℝ (fun y : ℂ => ‖y‖) z) z :=
      ((contDiffAt_norm ℝ hz0 (n := 1)).differentiableAt (by simp)).hasFDerivAt
    have h := (hasDerivAt_annularBump R L ‖z‖).comp_hasFDerivAt z hn
    have hb : ‖fderiv ℝ (fun y : ℂ => ‖y‖) z‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := ℂ)) (x₀ := z)
    rw [show radialAnnularCutoff R L = annularBump R L ∘ fun y : ℂ => ‖y‖ from rfl, h.fderiv, norm_smul, Real.norm_eq_abs]
    calc _ ≤ 8 * B * 1 := mul_le_mul (abs_annularBumpDeriv_le hB R L ‖z‖) hb (norm_nonneg _) (by linarith)
      _ = 8 * B := mul_one _

theorem abs_derivAlong_radialAnnularCutoff_le {R L B : ℝ} (hR : 0 < R) (hB0 : 0 ≤ B) (hB : ∀ x, |smoothTransitionDeriv x| ≤ B) (z : ℂ) :
    |derivAlongReal (radialAnnularCutoff R L) z| + |derivAlongImag (radialAnnularCutoff R L) z| ≤ 16 * B := by
  have h := norm_fderiv_radialAnnularCutoff_le (L := L) hR hB0 hB z
  have e1 : |derivAlongReal (radialAnnularCutoff R L) z| ≤ 8 * B := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (radialAnnularCutoff R L) z).le_opNorm 1).trans (by simpa using h)
  have e2 : |derivAlongImag (radialAnnularCutoff R L) z| ≤ 8 * B := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (radialAnnularCutoff R L) z).le_opNorm Complex.I).trans (by simpa using h)
  linarith

def seedCutoffInterpolation (c : ℂ → FieldSpace) (R L : ℝ) : ℂ → FieldSpace := fun x => hyperbolicProductSeed x + radialAnnularCutoff R L x • (c x - hyperbolicProductSeed x)

theorem seedCutoffInterpolation_eventuallyEq_seed {c : ℂ → FieldSpace} {R L : ℝ} {z : ℂ} (hz : ‖z‖ < R + 1 / 4 ∨ L + 3 / 4 < ‖z‖) :
    seedCutoffInterpolation c R L =ᶠ[𝓝 z] hyperbolicProductSeed := by
  rcases hz with hz | hz
  · filter_upwards [radialAnnularCutoff_eventuallyEq_zero_of_lt (L := L) hz] with y hy; simp [seedCutoffInterpolation, hy]
  · filter_upwards [radialAnnularCutoff_eventuallyEq_zero_of_gt (R := R) hz] with y hy; simp [seedCutoffInterpolation, hy]

theorem seedCutoffInterpolation_eventuallyEq_field {c : ℂ → FieldSpace} {R L : ℝ} {z : ℂ} (h1 : R + 1 / 2 < ‖z‖) (h2 : ‖z‖ < L + 1 / 2) :
    seedCutoffInterpolation c R L =ᶠ[𝓝 z] c := by
  filter_upwards [radialAnnularCutoff_eventuallyEq_one h1 h2] with y hy; simp [seedCutoffInterpolation, hy]

theorem isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm
theorem isClosed_closedExterior (R : ℝ) : IsClosed (closedExterior R) := isClosed_le continuous_const continuous_norm
theorem measurableSet_closedExterior (R : ℝ) : MeasurableSet (closedExterior R) := (isClosed_closedExterior R).measurableSet

theorem contDiff_seedCutoffInterpolation {c : ℂ → FieldSpace} {R' R L : ℝ} (hR' : 0 ≤ R') (hRR : R' < R) (hs : ContDiff ℝ ∞ hyperbolicProductSeed)
    (hc : ContDiffOn ℝ ∞ c (openExterior R')) : ContDiff ℝ ∞ (seedCutoffInterpolation c R L) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : R' < ‖z‖
  · have hcz := hc.contDiffAt ((isOpen_openExterior R').mem_nhds hz)
    exact hs.contDiffAt.add (((contDiff_radialAnnularCutoff (by linarith)).contDiffAt).smul (hcz.sub hs.contDiffAt))
  · exact hs.contDiffAt.congr_of_eventuallyEq (seedCutoffInterpolation_eventuallyEq_seed (Or.inl (by linarith)))

theorem integrableOn_and_setIntegral_le_of_iUnion_monotone {f : ℂ → ℝ} {S : Set ℂ} (A : ℕ → Set ℂ) (T : ℕ → ℝ) (B B₀ : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) (hU : ⋃ n, A n = S)
    (hm : AEStronglyMeasurable f (volume.restrict S)) (hnn : ∀ z ∈ S, 0 ≤ f z)
    (hi : ∀ n, IntegrableOn f (A n)) (hb : ∀ n, ∫ z in A n, f z ≤ T n) (hT0 : ∀ n, T n ≤ B₀)
    (hT : Tendsto T atTop (𝓝 B)) : IntegrableOn f S ∧ ∫ z in S, f z ≤ B := by
  have hS : MeasurableSet S := hU ▸ MeasurableSet.iUnion hA
  have hsub : ∀ n, A n ⊆ S := fun n => hU ▸ Set.subset_iUnion A n
  have hfin : IntegrableOn f S := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem hS hnn)]
    rw [← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := B₀))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (ae_restrict_of_forall_mem (hA n) fun z hz => hnn z (hsub n hz))]
    exact ENNReal.ofReal_le_ofReal ((hb n).trans (hT0 n))
  refine ⟨hfin, ?_⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := f) hA hmono (hU ▸ hfin)
  rw [hU] at h
  exact le_of_tendsto_of_tendsto' h hT hb

end AnnularCutoffEstimate
end MonopoleEquations
