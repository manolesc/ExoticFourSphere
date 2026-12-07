import Mathlib
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LeftRayOrderedExponential

def leftRayIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (w : ℂ) : F :=
  ∫ t in Iic (0 : ℝ), f (w + t)

def IsClosedUnderLeftTranslation (U : Set ℂ) : Prop := ∀ w ∈ U, ∀ t : ℝ, t ≤ 0 → w + t ∈ U

variable {U : Set ℂ} {κ : ℝ}

lemma integrableOn_exp_mul_add_Iic (hκ : 0 < κ) (c : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (κ * (c + t))) (Iic 0) := by
  have := (integrableOn_exp_mul_Iic hκ 0).const_mul (Real.exp (κ * c))
  refine MeasureTheory.IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Iic
  rw [← Real.exp_add]; ring_nf

lemma integral_exp_mul_add_Iic (hκ : 0 < κ) (c : ℝ) :
    ∫ t in Iic (0:ℝ), Real.exp (κ * (c + t)) = Real.exp (κ * c) / κ := by
  have h : ∀ t : ℝ, Real.exp (κ * (c + t)) = Real.exp (κ * c) * Real.exp (κ * t) := fun t => by
    rw [← Real.exp_add]; ring_nf
  simp_rw [h]; rw [integral_const_mul, integral_exp_mul_Iic hκ]; simp only [mul_zero, Real.exp_zero]; ring

lemma norm_fderiv_eq_norm_iteratedFDeriv_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (x : ℂ) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma ae_norm_comp_add_le_exp_Iic {f : ℂ → F} {M : ℝ} (hL : IsClosedUnderLeftTranslation U) (hM : ∀ x ∈ U, ‖f x‖ ≤ M * Real.exp (κ * x.re))
    {w : ℂ} (hw : w ∈ U) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Iic (0:ℝ))), ‖f (w + (t:ℂ))‖ ≤ M * Real.exp (κ * (w.re + t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have := hM _ (hL w hw t ht)
  simpa using this

lemma aestronglyMeasurable_comp_add_Iic {f : ℂ → F} (hL : IsClosedUnderLeftTranslation U) (hc : ContinuousOn f U) {w : ℂ} (hw : w ∈ U) :
    AEStronglyMeasurable (fun t : ℝ => f (w + t)) (volume.restrict (Iic (0:ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
  refine hc.comp (continuous_const.add Complex.continuous_ofReal).continuousOn ?_
  intro t ht; exact hL w hw t ht

lemma integrable_comp_add_Iic {f : ℂ → F} {M : ℝ} (hκ : 0 < κ) (hL : IsClosedUnderLeftTranslation U) (hc : ContinuousOn f U)
    (hM : ∀ x ∈ U, ‖f x‖ ≤ M * Real.exp (κ * x.re)) {w : ℂ} (hw : w ∈ U) :
    Integrable (fun t : ℝ => f (w + t)) (volume.restrict (Iic (0:ℝ))) :=
  Integrable.mono' ((integrableOn_exp_mul_add_Iic hκ w.re).const_mul M) (aestronglyMeasurable_comp_add_Iic hL hc hw) (ae_norm_comp_add_le_exp_Iic hL hM hw)

lemma norm_leftRayIntegral_le {f : ℂ → F} {M : ℝ} (hκ : 0 < κ) (hL : IsClosedUnderLeftTranslation U)
    (hM : ∀ x ∈ U, ‖f x‖ ≤ M * Real.exp (κ * x.re)) {w : ℂ} (hw : w ∈ U) :
    ‖leftRayIntegral f w‖ ≤ M * Real.exp (κ * w.re) / κ := by
  unfold leftRayIntegral
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_add_Iic hκ w.re).const_mul M) (ae_norm_comp_add_le_exp_Iic hL hM hw)).trans ?_
  rw [integral_const_mul, integral_exp_mul_add_Iic hκ, mul_div_assoc]

lemma hasFDerivAt_leftRayIntegral {f : ℂ → F} {M0 M1 : ℝ} (hU : IsOpen U) (hL : IsClosedUnderLeftTranslation U) (hκ : 0 < κ)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x ∈ U, ‖f x‖ ≤ M0 * Real.exp (κ * x.re))
    (h1 : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M1 * Real.exp (κ * x.re)) {w : ℂ} (hw : w ∈ U) :
    HasFDerivAt (leftRayIntegral f) (leftRayIntegral (fderiv ℝ f) w) w := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU w hw
  have hM1 : 0 ≤ M1 := by
    have := (norm_nonneg _).trans (h1 w hw)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hfc : ContinuousOn f U := hf.continuousOn
  have hfc' : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Iic (0:ℝ)))
    (F := fun x (t : ℝ) => f (x + t)) (F' := fun x (t : ℝ) => fderiv ℝ f (x + t))
    (bound := fun t => M1 * Real.exp (κ * ((w.re + r) + t))) (Metric.ball_mem_nhds w hr) ?_
    (integrable_comp_add_Iic hκ hL hfc h0 hw) (aestronglyMeasurable_comp_add_Iic hL hfc' hw) ?_ ((integrableOn_exp_mul_add_Iic hκ _).const_mul M1) ?_
  · filter_upwards [hU.mem_nhds hw] with x hx
    exact aestronglyMeasurable_comp_add_Iic hL hfc hx
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    intro x hx
    have hxU := hrU hx
    refine (h1 _ (hL x hxU t ht)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM1
    have : x.re ≤ w.re + r := by
      have h2 := Complex.re_le_norm (x - w)
      rw [Complex.sub_re] at h2
      have h3 : ‖x - w‖ < r := by simpa [dist_eq_norm] using hx
      linarith
    have : (x + (t:ℂ)).re = x.re + t := by simp
    rw [this]; nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    intro x hx
    have hxt : x + (t:ℂ) ∈ U := hL x (hrU hx) t ht
    have hd : DifferentiableAt ℝ f (x + t) :=
      (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxt)
    have := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (t:ℂ))
    simpa [Function.comp_def] using this

theorem contDiffOn_leftRayIntegral_and_norm_le (j : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℂ → F) (M : ℕ → ℝ), IsOpen U → IsClosedUnderLeftTranslation U → 0 < κ → ContDiffOn ℝ ∞ f U →
    (∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ M i * Real.exp (κ * x.re)) →
    ContDiffOn ℝ j (leftRayIntegral f) U ∧
      ∀ x ∈ U, ‖iteratedFDeriv ℝ j (leftRayIntegral f) x‖ ≤ M j * Real.exp (κ * x.re) / κ := by
  induction j with
  | zero =>
    intro F _ _ _ f M hU hL hκ hf hM
    have h0 : ∀ x ∈ U, ‖f x‖ ≤ M 0 * Real.exp (κ * x.re) := fun x hx => by
      simpa [norm_iteratedFDeriv_zero] using hM 0 x hx
    have h1 : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M 1 * Real.exp (κ * x.re) := fun x hx => by
      rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact hM 1 x hx
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (hasFDerivAt_leftRayIntegral hU hL hκ hf h0 h1 hx).continuousAt.continuousWithinAt
    · rw [norm_iteratedFDeriv_zero]; exact norm_leftRayIntegral_le hκ hL h0 hx
  | succ j ih =>
    intro F _ _ _ f M hU hL hκ hf hM
    have h0 : ∀ x ∈ U, ‖f x‖ ≤ M 0 * Real.exp (κ * x.re) := fun x hx => by
      simpa [norm_iteratedFDeriv_zero] using hM 0 x hx
    have h1 : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M 1 * Real.exp (κ * x.re) := fun x hx => by
      rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact hM 1 x hx
    have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have hM' : ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (fderiv ℝ f) x‖ ≤ M (i+1) * Real.exp (κ * x.re) :=
      fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hM (i+1) x hx
    obtain ⟨ihc, ihb⟩ := ih (fderiv ℝ f) (fun i => M (i+1)) hU hL hκ hf' hM'
    have hEq : EqOn (fderiv ℝ (leftRayIntegral f)) (leftRayIntegral (fderiv ℝ f)) U := fun x hx =>
      (hasFDerivAt_leftRayIntegral hU hL hκ hf h0 h1 hx).fderiv
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      exact ⟨fun x hx => (hasFDerivAt_leftRayIntegral hU hL hκ hf h0 h1 hx).differentiableAt.differentiableWithinAt,
        by simp, ihc.congr hEq⟩
    · rw [← norm_iteratedFDeriv_fderiv,
        ((hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
      exact ihb x hx

lemma fderiv_leftRayIntegral_apply_one {f : ℂ → F} {M0 M1 : ℝ} (hU : IsOpen U) (hL : IsClosedUnderLeftTranslation U) (hκ : 0 < κ)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x ∈ U, ‖f x‖ ≤ M0 * Real.exp (κ * x.re))
    (h1 : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M1 * Real.exp (κ * x.re)) {w : ℂ} (hw : w ∈ U) :
    fderiv ℝ (leftRayIntegral f) w 1 = f w := by
  rw [(hasFDerivAt_leftRayIntegral hU hL hκ hf h0 h1 hw).fderiv]
  have hfc' : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hint := integrable_comp_add_Iic hκ hL hfc' h1 hw
  unfold leftRayIntegral
  rw [ContinuousLinearMap.integral_apply hint]
  have key := integral_Iic_of_hasDerivAt_of_tendsto (f := fun t : ℝ => f (w + t))
    (f' := fun t : ℝ => fderiv ℝ f (w + t) 1) (a := 0) (m := 0) ?_ ?_
    (hint.apply_continuousLinearMap 1) ?_
  · simpa using key
  · have hc : ContinuousAt f w := hf.continuousOn.continuousAt (hU.mem_nhds hw)
    have hcont : Continuous fun s : ℝ => w + (s:ℂ) := continuous_const.add Complex.continuous_ofReal
    exact (ContinuousAt.comp_of_eq (g := f) (f := fun s : ℝ => w + (s:ℂ)) hc hcont.continuousAt
      (by simp)).continuousWithinAt
  · intro t ht
    have hwt : w + (t:ℂ) ∈ U := hL w hw t (le_of_lt ht)
    have hd : HasFDerivAt f (fderiv ℝ f (w + t)) (w + t) :=
      ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hwt)).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => w + (s:ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_add w
    simpa [Function.comp_def] using hd.comp_hasDerivAt t hl
  · have hb : ∀ t : ℝ, t ≤ 0 → ‖f (w + t)‖ ≤ M0 * Real.exp (κ * (w.re + t)) := fun t ht => by
      simpa using h0 _ (hL w hw t ht)
    have hlim : Tendsto (fun t : ℝ => M0 * Real.exp (κ * (w.re + t))) atBot (𝓝 0) := by
      have : Tendsto (fun t : ℝ => κ * (w.re + t)) atBot atBot :=
        (tendsto_atBot_add_const_left _ w.re tendsto_id).const_mul_atBot hκ
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul M0
    exact squeeze_zero_norm' (by filter_upwards [eventually_le_atBot 0] with t ht using hb t ht) hlim

lemma hasFDerivAt_tsum_of_summable_iteratedFDeriv_bound {f : ℕ → ℂ → F} {v : ℕ → ℕ → ℝ} (hU : IsOpen U) (hp : IsPreconnected U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hv : ∀ k, Summable (v k))
    (hb : ∀ k i, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) {x : ℂ} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' i, f i y) (∑' i, fderiv ℝ (f i) x) x := by
  refine hasFDerivAt_tsum_of_isPreconnected (hv 1) hU hp (fun n y hy => ?_) (fun n y hy => ?_) hx ?_ hx
  · exact (((hf n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  · rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact hb 1 n y hy
  · exact .of_norm_bounded (hv 0) fun n => by simpa [norm_iteratedFDeriv_zero] using hb 0 n x hx

theorem contDiffOn_tsum_and_iteratedFDeriv_tsum (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → ℂ → F) (v : ℕ → ℕ → ℝ), IsOpen U → IsPreconnected U → (∀ i, ContDiffOn ℝ ∞ (f i) U) →
    (∀ k, Summable (v k)) → (∀ k i, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) →
    ContDiffOn ℝ k (fun x => ∑' i, f i x) U ∧
      ∀ x ∈ U, iteratedFDeriv ℝ k (fun x => ∑' i, f i x) x = ∑' i, iteratedFDeriv ℝ k (f i) x := by
  induction k with
  | zero =>
    intro F _ _ _ f v hU hp hf hv hb
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (hasFDerivAt_tsum_of_summable_iteratedFDeriv_bound hU hp hf hv hb hx).continuousAt.continuousWithinAt
    · simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ ℂ F).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    intro F _ _ _ f v hU hp hf hv hb
    have hf' : ∀ i, ContDiffOn ℝ ∞ (fderiv ℝ (f i)) U := fun i => (hf i).fderiv_of_isOpen hU (by simp)
    have hb' : ∀ k i, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (fderiv ℝ (f i)) x‖ ≤ v (k+1) i :=
      fun k i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb (k+1) i x hx
    obtain ⟨ihc, ihe⟩ := ih (fun i => fderiv ℝ (f i)) (fun k => v (k+1)) hU hp hf'
      (fun k => hv (k+1)) hb'
    have hEq : EqOn (fderiv ℝ (fun x => ∑' i, f i x)) (fun x => ∑' i, fderiv ℝ (f i) x) U :=
      fun x hx => (hasFDerivAt_tsum_of_summable_iteratedFDeriv_bound hU hp hf hv hb hx).fderiv
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      exact ⟨fun x hx => (hasFDerivAt_tsum_of_summable_iteratedFDeriv_bound hU hp hf hv hb hx).differentiableAt.differentiableWithinAt,
        by simp, ihc.congr hEq⟩
    · rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        ((hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).iteratedFDeriv ℝ k).eq_of_nhds, ihe x hx]
      simp_rw [iteratedFDeriv_succ_eq_comp_right (f := f _), Function.comp_apply]
      exact (continuousMultilinearCurryRightEquiv' ℝ k ℂ F).symm.toContinuousLinearEquiv.map_tsum

end LeftRayOrderedExponential
end MonopoleEquations
