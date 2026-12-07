import MonopoleEquations.BubblingCompactness.PerforatedBallSets
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PiecewisePotentialGluing

theorem integrableOn_and_abs_setIntegral_sub_le {Ω Z : Set RealFourSpace} (hΩ : MeasurableSet Ω) (hZ : MeasurableSet Z) (hZΩ : Z ⊆ Ω)
    {h φ : RealFourSpace → ℝ} (hc : ContinuousOn h Ω) (hiZ : IntegrableOn h Z) (hφ : Integrable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hb : ∀ x ∈ Ω \ Z, |h x| ≤ φ x) :
    IntegrableOn h Ω ∧ |(∫ x in Z, h x) - ∫ x in Ω, h x| ≤ ∫ x, φ x := by
  have hm : MeasurableSet (Ω \ Z) := hΩ.diff hZ
  have hiD : IntegrableOn h (Ω \ Z) :=
    Integrable.mono' hφ.integrableOn ((hc.mono diff_subset).aestronglyMeasurable hm)
      (ae_restrict_of_forall_mem hm fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)
  have hiΩ : IntegrableOn h Ω := by
    have := hiZ.union hiD
    rwa [union_diff_cancel hZΩ] at this
  refine ⟨hiΩ, ?_⟩
  have hsd := setIntegral_sdiff hZ hiΩ hZΩ
  rw [abs_sub_comm, ← hsd]
  calc |∫ x in Ω \ Z, h x| ≤ ∫ x in Ω \ Z, |h x| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ω \ Z)) h
    _ ≤ ∫ x in Ω \ Z, φ x := setIntegral_mono_on hiD.abs hφ.integrableOn hm hb
    _ ≤ ∫ x, φ x := setIntegral_le_integral hφ (Filter.Eventually.of_forall hφ0)

theorem annulus_subset_ball (p : RealFourSpace) (a b : ℝ) : annulus p a b ⊆ ball p b := diff_subset

theorem volume_annulus_ne_top (p : RealFourSpace) (a b : ℝ) : volume (annulus p a b) ≠ ⊤ :=
  ((measure_mono (annulus_subset_ball p a b)).trans_lt measure_ball_lt_top).ne

theorem measureReal_annulus_le (p : RealFourSpace) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    volume.real (annulus p a b) ≤ b ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [← measureReal_ball_eq_pow_four_mul p hb]
  exact measureReal_mono (annulus_subset_ball p a b) measure_ball_lt_top.ne

theorem integrable_indicator_annulus_const (p : RealFourSpace) (a b c : ℝ) : Integrable ((annulus p a b).indicator fun _ => c) :=
  (integrable_indicator_iff (isOpen_annulus p a b).measurableSet).2 (integrableOn_const (volume_annulus_ne_top p a b))

theorem integral_indicator_annulus_const (p : RealFourSpace) (a b c : ℝ) :
    ∫ x, (annulus p a b).indicator (fun _ => c) x = volume.real (annulus p a b) * c := by
  rw [integral_indicator_const c (isOpen_annulus p a b).measurableSet, smul_eq_mul]

def annulusStepFunction {J : Type} [Fintype J] (x₀ : RealFourSpace) (a b : ℝ) (p : J → RealFourSpace) (aj bj : J → ℝ) (c0 : ℝ)
    (c : J → ℝ) (x : RealFourSpace) : ℝ :=
  (annulus x₀ a b).indicator (fun _ => c0) x + ∑ j, (annulus (p j) (aj j) (bj j)).indicator (fun _ => c j) x

section
variable {J : Type} [Fintype J] (x₀ : RealFourSpace) (a b : ℝ) (p : J → RealFourSpace) (aj bj : J → ℝ) (c0 : ℝ)
  (c : J → ℝ)

theorem integrable_annulusStepFunction : Integrable (annulusStepFunction x₀ a b p aj bj c0 c) :=
  (integrable_indicator_annulus_const x₀ a b c0).add (integrable_finset_sum _ fun j _ => integrable_indicator_annulus_const (p j) (aj j) (bj j) (c j))

theorem integral_annulusStepFunction : ∫ x, annulusStepFunction x₀ a b p aj bj c0 c x =
    volume.real (annulus x₀ a b) * c0 + ∑ j, volume.real (annulus (p j) (aj j) (bj j)) * c j := by
  unfold annulusStepFunction
  rw [integral_add (integrable_indicator_annulus_const x₀ a b c0) (integrable_finset_sum _ fun j _ => integrable_indicator_annulus_const _ _ _ _),
    integral_finset_sum _ fun j _ => integrable_indicator_annulus_const _ _ _ _, integral_indicator_annulus_const]
  simp only [integral_indicator_annulus_const]

variable {x₀ a b p aj bj c0 c} (h0 : 0 ≤ c0) (hc : ∀ j, 0 ≤ c j)
include h0 hc

theorem annulusStepFunction_nonneg (x : RealFourSpace) : 0 ≤ annulusStepFunction x₀ a b p aj bj c0 c x :=
  add_nonneg (indicator_nonneg (fun _ _ => h0) _)
    (Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hc j) _)

theorem le_annulusStepFunction_of_mem_outer {x : RealFourSpace} (hx : x ∈ annulus x₀ a b) : c0 ≤ annulusStepFunction x₀ a b p aj bj c0 c x := by
  unfold annulusStepFunction
  rw [indicator_of_mem hx]
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    indicator_nonneg (s := annulus (p j) (aj j) (bj j)) (fun _ _ => hc j) x
  linarith

theorem le_annulusStepFunction_of_mem_inner {x : RealFourSpace} {j : J} (hx : x ∈ annulus (p j) (aj j) (bj j)) :
    c j ≤ annulusStepFunction x₀ a b p aj bj c0 c x := by
  unfold annulusStepFunction
  have h1 : c j ≤ ∑ i, (annulus (p i) (aj i) (bj i)).indicator (fun _ => c i) x := by
    have := Finset.single_le_sum (f := fun i => (annulus (p i) (aj i) (bj i)).indicator (fun _ => c i) x)
      (fun i _ => indicator_nonneg (fun _ _ => hc i) x) (Finset.mem_univ j)
    simpa [indicator_of_mem hx] using this
  have h2 := indicator_nonneg (s := annulus x₀ a b) (fun _ _ => h0) x
  linarith
end

end PiecewisePotentialGluing
end MonopoleEquations
