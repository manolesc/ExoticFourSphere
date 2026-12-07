import MonopoleEquations.ExponentialDecay.ScaledDerivativeBoundNearOrigin
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeGluing
open PlanarFieldEquations

lemma abs_iteratedDeriv_sin_cos_le_one : ∀ (n : ℕ) (t : ℝ), |iteratedDeriv n Real.sin t| ≤ 1 ∧ |iteratedDeriv n Real.cos t| ≤ 1 := by
  intro n
  induction n with
  | zero => intro t; simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  | succ n ih =>
    intro t
    rw [iteratedDeriv_succ', iteratedDeriv_succ', Real.deriv_sin, Real.deriv_cos']
    rw [show (fun x => -Real.sin x) = -Real.sin from rfl, iteratedDeriv_neg]
    simp only [Pi.neg_apply, abs_neg]
    exact ⟨(ih t).2, (ih t).1⟩

lemma abs_iteratedDeriv_exp_le_exp (n : ℕ) (t : ℝ) : |iteratedDeriv n Real.exp t| ≤ Real.exp t := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos t)]

lemma iteratedFDerivNorm_comp_clm_le (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (j : ℕ) (w : ℂ) :
    iteratedFDerivNorm j (fun w => h (L w)) w ≤ |iteratedDeriv j h (L w)| := by
  have e := L.iteratedFDeriv_comp_right hh w (natCast_le_top j)
  show ‖iteratedFDeriv ℝ j (h ∘ L) w‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have : ∏ _i : Fin j, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  exact mul_le_of_le_one_right (abs_nonneg _) this

lemma contDiffOn_norm_puncturedPlane : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) puncturedPlane := fun z hz =>
  (contDiffAt_norm ℝ (mem_puncturedPlane_iff.1 hz)).contDiffWithinAt

lemma contDiffOn_im_div_norm : ContDiffOn ℝ ∞ (fun z : ℂ => z.im / ‖z‖) puncturedPlane :=
  (Complex.imCLM.contDiff.contDiffOn).div contDiffOn_norm_puncturedPlane fun z hz => norm_ne_zero_iff.2 (mem_puncturedPlane_iff.1 hz)

lemma contDiffOn_re_div_norm : ContDiffOn ℝ ∞ (fun z : ℂ => z.re / ‖z‖) puncturedPlane :=
  (Complex.reCLM.contDiff.contDiffOn).div contDiffOn_norm_puncturedPlane fun z hz => norm_ne_zero_iff.2 (mem_puncturedPlane_iff.1 hz)

lemma exists_scaledDerivBoundNearOrigin_norm [Fact CylinderChartProperties] : ∀ j, ∃ K, ScaledDerivBoundNearOrigin 1 j K (fun z : ℂ => ‖z‖) := by
  obtain ⟨K, hK⟩ := (Fact.out : CylinderChartProperties).2.2 1
  have hc : ExpBoundedOnLeftHalfPlane 1 0 (fun _ => (1 : ℝ)) (fun w => (fun z : ℂ => ‖z‖) (Complex.exp w)) := by
    intro j w _
    have e : (fun w => (fun z : ℂ => ‖z‖) (Complex.exp w)) = fun w => Real.exp (Complex.reCLM w) := by
      funext w; simp [Complex.norm_exp]
    rw [e, one_mul, one_mul]
    exact (iteratedFDerivNorm_comp_clm_le _ Real.contDiff_exp _ (le_of_eq Complex.reCLM_norm) j w).trans (abs_iteratedDeriv_exp_le_exp j _)
  intro j
  exact ⟨_, (hK ℝ _ (fun _ => 1) contDiffOn_norm_puncturedPlane monotone_const).2 hc j⟩

lemma exists_scaledDerivBoundNearOrigin_im_div_norm [Fact CylinderChartProperties] : ∀ j, ∃ K, ScaledDerivBoundNearOrigin 0 j K (fun z : ℂ => z.im / ‖z‖) := by
  obtain ⟨K, hK⟩ := (Fact.out : CylinderChartProperties).2.2 0
  have hc : ExpBoundedOnLeftHalfPlane 0 0 (fun _ => (1 : ℝ)) (fun w => (fun z : ℂ => z.im / ‖z‖) (Complex.exp w)) := by
    intro j w _
    have e : (fun w => (fun z : ℂ => z.im / ‖z‖) (Complex.exp w)) =
        fun w => Real.sin (Complex.imCLM w) := by
      funext w
      simp only [Complex.exp_im, Complex.norm_exp, Complex.imCLM_apply]
      field_simp
    rw [e, zero_mul, Real.exp_zero, one_mul]
    exact (iteratedFDerivNorm_comp_clm_le _ Real.contDiff_sin _ (le_of_eq Complex.imCLM_norm) j w).trans (abs_iteratedDeriv_sin_cos_le_one j _).1
  intro j
  exact ⟨_, (hK ℝ _ (fun _ => 1) contDiffOn_im_div_norm monotone_const).2 hc j⟩

lemma exists_scaledDerivBoundNearOrigin_re_div_norm [Fact CylinderChartProperties] : ∀ j, ∃ K, ScaledDerivBoundNearOrigin 0 j K (fun z : ℂ => z.re / ‖z‖) := by
  obtain ⟨K, hK⟩ := (Fact.out : CylinderChartProperties).2.2 0
  have hc : ExpBoundedOnLeftHalfPlane 0 0 (fun _ => (1 : ℝ)) (fun w => (fun z : ℂ => z.re / ‖z‖) (Complex.exp w)) := by
    intro j w _
    have e : (fun w => (fun z : ℂ => z.re / ‖z‖) (Complex.exp w)) =
        fun w => Real.cos (Complex.imCLM w) := by
      funext w
      simp only [Complex.exp_re, Complex.norm_exp, Complex.imCLM_apply]
      field_simp
    rw [e, zero_mul, Real.exp_zero, one_mul]
    exact (iteratedFDerivNorm_comp_clm_le _ Real.contDiff_cos _ (le_of_eq Complex.imCLM_norm) j w).trans (abs_iteratedDeriv_sin_cos_le_one j _).2
  intro j
  exact ⟨_, (hK ℝ _ (fun _ => 1) contDiffOn_re_div_norm monotone_const).2 hc j⟩


section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma forall_exists_scaledDerivBoundNearOrigin_add {a : ℝ} {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hg : ContDiffOn ℝ ∞ g puncturedPlane)
    (h1 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) (h2 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C g) :
    ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C (fun z => f z + g z) := fun j => by
  obtain ⟨C, hC⟩ := h1 j; obtain ⟨C', hC'⟩ := h2 j; exact ⟨_, scaledDerivBoundNearOrigin_add hf hg hC hC'⟩

lemma forall_exists_scaledDerivBoundNearOrigin_clm_comp {a : ℝ} {f : ℂ → A} (L : A →L[ℝ] B) (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (h : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C (fun z => L (f z)) := fun j => by
  obtain ⟨C, hC⟩ := h j; exact ⟨_, scaledDerivBoundNearOrigin_continuousLinearMap_comp L hf hC⟩

lemma exists_scaledDerivBoundNearOrigin_smul_of_le {p q r : ℝ} {u : ℂ → ℝ} {F : ℂ → A} (hu : ContDiffOn ℝ ∞ u puncturedPlane)
    (hF : ContDiffOn ℝ ∞ F puncturedPlane) (hK : ∀ i, ∃ K, ScaledDerivBoundNearOrigin p i K u) (hC : ∀ i, ∃ C, ScaledDerivBoundNearOrigin q i C F)
    (hr : r ≤ p + q) : ∀ j, ∃ C, ScaledDerivBoundNearOrigin r j C (fun z => u z • F z) := fun j => by
  choose K hK using hK; choose C hC using hC
  exact ⟨_, scaledDerivBoundNearOrigin_mono (scaledDerivBoundNearOrigin_smul_sum_choose hu hF K C hK hC j) hr le_rfl⟩

lemma scaledDerivBoundNearOrigin_const (c0 : A) (j : ℕ) : ScaledDerivBoundNearOrigin 0 j ‖c0‖ (fun _ : ℂ => c0) := by
  intro z hz hz1
  rw [Real.rpow_zero, mul_one]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp [iteratedFDerivNorm]
  · have : iteratedFDerivNorm j (fun _ : ℂ => c0) z = 0 := by
      simp only [iteratedFDerivNorm]; rw [iteratedFDeriv_const_of_ne h.ne' c0]; simp
    rw [this, mul_zero]; exact norm_nonneg _

lemma scaledDerivBoundNearOrigin_zero_of_sub_const {a : ℝ} (ha : 0 ≤ a) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (c0 : A)
    (h : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C (fun z => f z - c0)) : ∀ j, ∃ C, ScaledDerivBoundNearOrigin 0 j C f := by
  intro j
  obtain ⟨C, hC⟩ := h j
  have hs : ContDiffOn ℝ ∞ (fun z => f z - c0) puncturedPlane := hf.sub contDiffOn_const
  have := scaledDerivBoundNearOrigin_add hs contDiffOn_const (scaledDerivBoundNearOrigin_mono hC ha le_rfl) (scaledDerivBoundNearOrigin_const c0 j)
  have e : (fun z => (f z - c0) + c0) = f := funext fun z => sub_add_cancel _ _
  rw [e] at this
  exact ⟨_, this⟩

lemma contDiffOn_fderiv_apply {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) puncturedPlane :=
  (hf.fderiv_of_isOpen isOpen_puncturedPlane (m := ∞) (by simp)).clm_apply contDiffOn_const
end

def commutatorCLM (Y : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 :=
  ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2) Y - (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip Y

lemma commutatorCLM_apply (Y a : GaugeAmbientAlgebra 2 2) : commutatorCLM Y a = Y * a - a * Y := by simp [commutatorCLM]

lemma scaledCovariantDeriv_sub_one (y : Fin 4 → ℝ) (f : ℂ → GaugeAmbientAlgebra 2 2) : scaledCovariantDeriv y f = scaledCovariantDeriv y (fun z => f z - 1) := by
  funext z
  simp only [scaledCovariantDeriv, fderiv_sub_const]
  congr 2 <;> simp [mul_sub, sub_mul]

lemma scaledCovariantDeriv_eq (y : Fin 4 → ℝ) (f : ℂ → GaugeAmbientAlgebra 2 2) : scaledCovariantDeriv y f = fun z =>
    ContinuousLinearMap.inl ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)
        (‖z‖ • fderiv ℝ f z 1 + (z.im / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (f z)) +
      ContinuousLinearMap.inr ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)
        (‖z‖ • fderiv ℝ f z Complex.I + (-(z.re / ‖z‖)) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (f z)) := by
  funext z
  simp only [scaledCovariantDeriv, commutatorCLM_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add, neg_smul, ← sub_eq_add_neg]

lemma scaledDerivBoundNearOrigin_scaledCovariantDeriv [Fact CylinderChartProperties] (y : Fin 4 → ℝ) (f : ℂ → GaugeAmbientAlgebra 2 2) (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (h : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (fun z => f z - 1)) : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (scaledCovariantDeriv y f) := by
  set g := fun z => f z - 1 with hg
  have hgs : ContDiffOn ℝ ∞ g puncturedPlane := hf.sub contDiffOn_const
  rw [scaledCovariantDeriv_sub_one, scaledCovariantDeriv_eq]
  set L := commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))
  have hLg : ContDiffOn ℝ ∞ (fun z => L (g z)) puncturedPlane := L.contDiff.comp_contDiffOn hgs
  have tdt : ∀ v : ℂ, ∀ i, ∃ C, ScaledDerivBoundNearOrigin (1 / 10 - 1) i C (fun z => fderiv ℝ g z v) := fun v i => by
    obtain ⟨C, hC⟩ := h (i + 1); exact ⟨_, scaledDerivBoundNearOrigin_fderiv_apply hgs v hC⟩
  have hm : ContDiffOn ℝ ∞ (fun z : ℂ => -(z.re / ‖z‖)) puncturedPlane := contDiffOn_re_div_norm.neg
  have tre : ∀ i, ∃ K, ScaledDerivBoundNearOrigin 0 i K (fun z : ℂ => -(z.re / ‖z‖)) := fun i => by
    obtain ⟨K, hK⟩ := exists_scaledDerivBoundNearOrigin_re_div_norm i
    have := scaledDerivBoundNearOrigin_continuousLinearMap_comp (-(ContinuousLinearMap.id ℝ ℝ)) contDiffOn_re_div_norm hK
    exact ⟨_, this⟩
  have t1 := exists_scaledDerivBoundNearOrigin_smul_of_le contDiffOn_norm_puncturedPlane (contDiffOn_fderiv_apply hgs 1) exists_scaledDerivBoundNearOrigin_norm (tdt 1) (r := 1 / 10) (by norm_num)
  have t2 := exists_scaledDerivBoundNearOrigin_smul_of_le contDiffOn_im_div_norm hLg exists_scaledDerivBoundNearOrigin_im_div_norm (forall_exists_scaledDerivBoundNearOrigin_clm_comp L hgs h) (r := 1 / 10) (by norm_num)
  have t3 := exists_scaledDerivBoundNearOrigin_smul_of_le contDiffOn_norm_puncturedPlane (contDiffOn_fderiv_apply hgs Complex.I) exists_scaledDerivBoundNearOrigin_norm (tdt Complex.I) (r := 1 / 10) (by norm_num)
  have hsmul := exists_scaledDerivBoundNearOrigin_smul_of_le hm hLg tre (forall_exists_scaledDerivBoundNearOrigin_clm_comp L hgs h) (r := 1 / 10) (by norm_num)
  have s1 := forall_exists_scaledDerivBoundNearOrigin_add (contDiffOn_norm_puncturedPlane.smul (contDiffOn_fderiv_apply hgs 1)) (contDiffOn_im_div_norm.smul hLg) t1 t2
  have s2 := forall_exists_scaledDerivBoundNearOrigin_add (contDiffOn_norm_puncturedPlane.smul (contDiffOn_fderiv_apply hgs Complex.I)) (hm.smul hLg) t3 hsmul
  exact forall_exists_scaledDerivBoundNearOrigin_add (ContinuousLinearMap.contDiff _ |>.comp_contDiffOn
      ((contDiffOn_norm_puncturedPlane.smul (contDiffOn_fderiv_apply hgs 1)).add (contDiffOn_im_div_norm.smul hLg)))
    (ContinuousLinearMap.contDiff _ |>.comp_contDiffOn
      ((contDiffOn_norm_puncturedPlane.smul (contDiffOn_fderiv_apply hgs Complex.I)).add (hm.smul hLg)))
    (forall_exists_scaledDerivBoundNearOrigin_clm_comp _ ((contDiffOn_norm_puncturedPlane.smul (contDiffOn_fderiv_apply hgs 1)).add (contDiffOn_im_div_norm.smul hLg)) s1)
    (forall_exists_scaledDerivBoundNearOrigin_clm_comp _ ((contDiffOn_norm_puncturedPlane.smul (contDiffOn_fderiv_apply hgs Complex.I)).add (hm.smul hLg)) s2)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def compactAnnulusIntegralConst (R' d B : ℝ) : ℝ :=
  Real.cosh R' ^ 2 * Real.exp (|d| * R') * B ^ 2 * volume.real {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R'}

lemma weightedL2BoundAwayFromOrigin_of_eq_outside_ball {f f' : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) {R' d d' : ℝ} {j : ℕ} {B C' : ℝ}
    (hR : 1 / 2 ≤ R') (hdd : d ≤ d')
    (hB : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ R' → iteratedFDerivNorm j f z ≤ B)
    (heq : ∀ z : ℂ, R' < ‖z‖ → f z = f' z) (hfar : ExpWeightedDerivL2BoundOutsideBall R' d' j C' f') :
    WeightedL2BoundAwayFromOrigin d j (compactAnnulusIntegralConst R' d B + C') f := by
  set S1 := {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R'}
  set S2 := {z : ℂ | R' < ‖z‖}
  set F := fun z : ℂ => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2
  set G := fun z : ℂ => coshWeight z * Real.exp (d' * ‖z‖) * iteratedFDerivNorm j f' z ^ 2
  have hset : {z : ℂ | 1 / 2 ≤ ‖z‖} = S1 ∪ S2 := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union, S1, S2]
    constructor
    · intro h; rcases le_or_gt ‖z‖ R' with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
    · rintro (h | h)
      · exact h.1
      · linarith
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]; intro z h1 h2
    simp only [Set.mem_setOf_eq, S1, S2] at h1 h2; linarith [h1.2]
  have hW : Continuous coshWeight := by
    unfold coshWeight; fun_prop
  have hFc : ContinuousOn F puncturedPlane := by
    have h1 : ContinuousOn (fun z : ℂ => coshWeight z * Real.exp (d * ‖z‖)) puncturedPlane :=
      (hW.mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).continuousOn
    exact h1.mul ((continuousOn_iteratedFDerivNorm hf j).pow 2)
  have hS1O : S1 ⊆ puncturedPlane := fun z hz => by
    rw [mem_puncturedPlane_iff]; intro h0; subst h0; simp [S1] at hz; linarith [hz.1]
  have hS2O : S2 ⊆ puncturedPlane := fun z hz => by
    rw [mem_puncturedPlane_iff]; intro h0; subst h0; simp [S2] at hz; linarith
  have hS1c : IsCompact S1 := by
    have : S1 = closedBall (0 : ℂ) R' ∩ (ball (0 : ℂ) (1 / 2))ᶜ := by
      ext z; simp [S1, and_comm]
    rw [this]; exact (isCompact_closedBall 0 R').inter_right isOpen_ball.isClosed_compl
  have hS2m : MeasurableSet S2 := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hS2c : S2 ⊆ {z : ℂ | R' ≤ ‖z‖} := fun z hz => by
    simp only [Set.mem_setOf_eq, S2] at hz ⊢; exact hz.le
  have hF1 : IntegrableOn F S1 := (hFc.mono hS1O).integrableOn_compact' hS1c hS1c.isClosed.measurableSet
  have hG2 : IntegrableOn G S2 := hfar.1.mono_set hS2c
  have hle2 : ∀ z ∈ S2, F z ≤ G z := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] f' := by
      have : ∀ᶠ x in 𝓝 z, R' < ‖x‖ := (continuous_norm.tendsto z).eventually (lt_mem_nhds hz)
      exact this.mono fun x hx => heq x hx
    simp only [F, G]; rw [iteratedFDerivNorm_congr_of_eventuallyEq hev j]
    have hW0 : 0 ≤ coshWeight z := by unfold coshWeight; positivity
    have : Real.exp (d * ‖z‖) ≤ Real.exp (d' * ‖z‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hdd (norm_nonneg _))
    have hsq : 0 ≤ iteratedFDerivNorm j f' z ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hW0) hsq
  have hF0 : ∀ z, 0 ≤ F z := fun z => by simp only [F]; unfold coshWeight; positivity
  have hF2 : IntegrableOn F S2 := by
    refine hG2.mono' ((hFc.mono hS2O).aestronglyMeasurable hS2m) ?_
    refine (ae_restrict_iff' hS2m).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z)]; exact hle2 z hz
  have hint : IntegrableOn F {z : ℂ | 1 / 2 ≤ ‖z‖} := by rw [hset]; exact hF1.union hF2
  refine ⟨hint, ?_⟩
  have hb1 : ∫ z in S1, F z ≤ compactAnnulusIntegralConst R' d B := by
    have hfin : volume S1 < ⊤ := hS1c.measure_lt_top
    have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := F)
      (C := Real.cosh R' ^ 2 * Real.exp (|d| * R') * B ^ 2) hfin ?_
    · exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact hn)
    intro z hz
    simp only [S1, Set.mem_setOf_eq] at hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z)]
    simp only [F]
    have hre : Real.cosh z.re ≤ Real.cosh R' := Real.cosh_le_cosh.2
      (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R')]; exact (Complex.abs_re_le_norm z).trans hz.2)
    have him : Real.cosh z.im ≤ Real.cosh R' := Real.cosh_le_cosh.2
      (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R')]; exact (Complex.abs_im_le_norm z).trans hz.2)
    have hW : coshWeight z ≤ Real.cosh R' ^ 2 := by
      unfold coshWeight; rw [sq]
      exact mul_le_mul hre him (Real.cosh_pos _).le (Real.cosh_pos _).le
    have he : Real.exp (d * ‖z‖) ≤ Real.exp (|d| * R') := Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (le_abs_self d) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg d)))
    have hD0 : 0 ≤ iteratedFDerivNorm j f z := norm_nonneg _
    have hD : iteratedFDerivNorm j f z ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hD0 (hB z hz.1 hz.2) 2
    have hW0 : 0 ≤ coshWeight z := by unfold coshWeight; positivity
    exact mul_le_mul (mul_le_mul hW he (Real.exp_pos _).le (by positivity)) hD (sq_nonneg _)
      (by positivity)
  have hG0 : ∀ z, (0 : ℂ → ℝ) z ≤ G z := fun z => by simp only [G, Pi.zero_apply]; unfold coshWeight; positivity
  have hb2 : ∫ z in S2, F z ≤ C' :=
    (setIntegral_mono_on hF2 hG2 hS2m hle2).trans
      ((setIntegral_mono_set hfar.1 (Eventually.of_forall hG0) hS2c.eventuallyLE).trans hfar.2)
  rw [hset, setIntegral_union hdisj hS2m hF1 hF2]
  linarith
end

end GaugeGluing
end MonopoleEquations
