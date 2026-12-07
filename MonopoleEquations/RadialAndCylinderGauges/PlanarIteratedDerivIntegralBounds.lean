import Mathlib
open MeasureTheory Set
open scoped ContDiff ENNReal NNReal
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem enorm_le_lintegral_deriv (φ φ' : ℝ → V) (hd : ∀ t, HasDerivAt φ (φ' t) t)
    (hc : Continuous φ') (hs : HasCompactSupport φ) (s : ℝ) :
    ‖φ s‖ₑ ≤ ∫⁻ t, ‖φ' t‖ₑ := by
  obtain ⟨b, hb⟩ := hs.isCompact.bddBelow
  have has : min s (b - 1) ≤ s := min_le_left _ _
  have ha0 : φ (min s (b - 1)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have h1 := hb h
    have h2 : min s (b - 1) ≤ b - 1 := min_le_right _ _
    linarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := min s (b - 1)) (b := s)
    (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [ha0, sub_zero] at hint
  rw [← hint, intervalIntegral.integral_of_le has]
  exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)

def consZeroCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin (n + 1) =>
    (Fin.cons (0 : (Fin n → ℝ) →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j) :
      Fin (n + 1) → (Fin n → ℝ) →L[ℝ] ℝ) i

theorem consZeroCLM_apply (n : ℕ) (y : Fin n → ℝ) : consZeroCLM n y = Fin.cons 0 y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consZeroCLM]

theorem norm_consZeroCLM_le (n : ℕ) : ‖consZeroCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  rw [one_mul, consZeroCLM_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using norm_le_pi_norm y j

theorem finCons_eq_cons_zero_add_consZeroCLM {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    (Fin.cons t y : Fin (n + 1) → ℝ) = Fin.cons t 0 + consZeroCLM n y := by
  rw [consZeroCLM_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem finCons_eq_cons_zero_add_smul_single {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    (Fin.cons t y : Fin (n + 1) → ℝ) = Fin.cons 0 y + t • Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem contDiff_slice {n : ℕ} {F : (Fin (n + 1) → ℝ) → V} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => F (Fin.cons t y)) := by
  have e : (fun y : Fin n → ℝ => F (Fin.cons t y)) = fun y => F (Fin.cons t 0 + consZeroCLM n y) :=
    funext fun y => by rw [finCons_eq_cons_zero_add_consZeroCLM]
  rw [e]
  exact hF.comp (contDiff_const.add (consZeroCLM n).contDiff)

theorem hasCompactSupport_slice {n : ℕ} {F : (Fin (n + 1) → ℝ) → V} (hF : HasCompactSupport F)
    (t : ℝ) : HasCompactSupport (fun y : Fin n → ℝ => F (Fin.cons t y)) := by
  refine HasCompactSupport.intro (hF.isCompact.image
    (show Continuous (fun z : Fin (n + 1) → ℝ => Fin.tail z) from
      continuous_pi fun j => continuous_apply _)) (fun y hy => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hy ⟨_, h, Fin.tail_cons _ _⟩

theorem hasCompactSupport_line {n : ℕ} {F : (Fin (n + 1) → ℝ) → V} (hF : HasCompactSupport F)
    (y : Fin n → ℝ) : HasCompactSupport (fun t : ℝ => F (Fin.cons t y)) := by
  refine HasCompactSupport.intro (hF.isCompact.image (continuous_apply 0)) (fun t ht => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact ht ⟨_, h, by simp⟩

theorem norm_iteratedFDeriv_slice_le {n : ℕ} {F : (Fin (n + 1) → ℝ) → V} (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (k : ℕ) (y : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (fun y => F (Fin.cons t y)) y‖ ≤ ‖iteratedFDeriv ℝ k F (Fin.cons t y)‖ := by
  have e1 : (fun y : Fin n → ℝ => F (Fin.cons t y)) =
      (fun z => F ((Fin.cons t 0 : Fin (n + 1) → ℝ) + z)) ∘ consZeroCLM n := by
    funext y; simp only [Function.comp_apply, ← finCons_eq_cons_zero_add_consZeroCLM]
  have hc : ContDiff ℝ ∞ (fun z => F ((Fin.cons t 0 : Fin (n + 1) → ℝ) + z)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [e1, (consZeroCLM n).iteratedFDeriv_comp_right hc y (by exact_mod_cast le_top)]
  have e2 : iteratedFDeriv ℝ k (fun z => F ((Fin.cons t 0 : Fin (n + 1) → ℝ) + z)) (consZeroCLM n y) =
      iteratedFDeriv ℝ k F (Fin.cons t y) := by
    rw [← iteratedFDerivWithin_univ, iteratedFDerivWithin_comp_add_left, Set.vadd_set_univ,
      iteratedFDerivWithin_univ, ← finCons_eq_cons_zero_add_consZeroCLM]
  rw [e2]
  refine ((iteratedFDeriv ℝ k F _).norm_compContinuousLinearMap_le _).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ k F (Fin.cons t y)‖ * ∏ _i : Fin k, (1 : ℝ) := by
        gcongr with i; exact norm_consZeroCLM_le n
    _ = _ := by simp

theorem enorm_le_lintegral_iteratedFDeriv : ∀ (n : ℕ) (F : (Fin n → ℝ) → V), ContDiff ℝ ∞ F →
    HasCompactSupport F → ∀ x, ‖F x‖ₑ ≤ ∫⁻ y, ‖iteratedFDeriv ℝ n F y‖ₑ
  | 0, F, _, _, x => by
    have h0 : ∀ y, ‖iteratedFDeriv ℝ 0 F y‖ₑ = ‖F y‖ₑ := fun y => by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.nnnorm_map]
    simp only [h0]
    rw [lintegral_unique, volume_pi, Measure.pi_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact le_of_eq (congrArg _ (congrArg F (Subsingleton.elim _ _)))
  | n + 1, F, hF, hs, x => by
    have h1 : ‖F x‖ₑ ≤ ∫⁻ y, ‖iteratedFDeriv ℝ n (fun y => F (Fin.cons (x 0) y)) y‖ₑ := by
      have := enorm_le_lintegral_iteratedFDeriv n _ (contDiff_slice hF (x 0))
        (hasCompactSupport_slice hs (x 0)) (Fin.tail x)
      rwa [Fin.cons_self_tail] at this
    refine h1.trans ?_
    have hD : Differentiable ℝ (iteratedFDeriv ℝ n F) :=
      hF.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have hD1 : Continuous (fderiv ℝ (iteratedFDeriv ℝ n F)) :=
      (hF.iteratedFDeriv_right (m := 1) (i := n) (by exact_mod_cast le_top)).continuous_fderiv
        one_ne_zero
    have hcont : Continuous (iteratedFDeriv ℝ (n + 1) F) :=
      hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have h2 : ∀ y : Fin n → ℝ, ‖iteratedFDeriv ℝ n (fun y => F (Fin.cons (x 0) y)) y‖ₑ ≤
        ∫⁻ t, ‖iteratedFDeriv ℝ (n + 1) F (Fin.cons t y)‖ₑ := by
      intro y
      have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Fin.cons t y : Fin (n + 1) → ℝ))
          (Pi.single 0 1) t := by
        intro t
        have e : (fun t : ℝ => (Fin.cons t y : Fin (n + 1) → ℝ)) =
            fun t => Fin.cons 0 y + t • Pi.single 0 1 := funext fun t => finCons_eq_cons_zero_add_smul_single t y
        rw [e]
        simpa using ((hasDerivAt_id t).smul_const (Pi.single 0 1 : Fin (n + 1) → ℝ)).const_add
          (Fin.cons 0 y : Fin (n + 1) → ℝ)
      have hlc : Continuous (fun t : ℝ => (Fin.cons t y : Fin (n + 1) → ℝ)) :=
        continuous_iff_continuousAt.2 fun t => (hline t).continuousAt
      have hφ : ∀ t, HasDerivAt (fun t => iteratedFDeriv ℝ n F (Fin.cons t y))
          (fderiv ℝ (iteratedFDeriv ℝ n F) (Fin.cons t y) (Pi.single 0 1)) t :=
        fun t => (hD _).hasFDerivAt.comp_hasDerivAt t (hline t)
      have h3 := enorm_le_lintegral_deriv _ _ hφ ((hD1.comp hlc).clm_apply continuous_const)
        (hasCompactSupport_line (hs.iteratedFDeriv n) y) (x 0)
      refine (enorm_le_iff_norm_le.2 (norm_iteratedFDeriv_slice_le hF (x 0) n y)).trans (h3.trans ?_)
      refine lintegral_mono fun t => enorm_le_iff_norm_le.2 ?_
      refine ((fderiv ℝ (iteratedFDeriv ℝ n F) _).le_opNorm _).trans ?_
      rw [norm_fderiv_iteratedFDeriv, Pi.norm_single, norm_one, mul_one]
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    have hH : Measurable fun z => ‖iteratedFDeriv ℝ (n + 1) F z‖ₑ := hcont.enorm.measurable
    have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [← mp.symm.lintegral_comp hH, Measure.volume_eq_prod,
      lintegral_prod_symm (fun p => ‖iteratedFDeriv ℝ (n + 1) F
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p)‖ₑ)
        (hH.comp (MeasurableEquiv.measurable _)).aemeasurable]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl

def finTwoArrowEquivComplex : (Fin 2 → ℝ) ≃L[ℝ] ℂ := Complex.basisOneI.equivFun.symm.toContinuousLinearEquiv

theorem finTwoArrowEquivComplex_apply (y : Fin 2 → ℝ) : finTwoArrowEquivComplex y = Complex.measurableEquivPi.symm y := rfl

theorem enorm_le_lintegral_iteratedFDeriv_two_complex (h : ℂ → V) (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (x : ℂ) :
    ‖h x‖ₑ ≤ ENNReal.ofReal (‖(finTwoArrowEquivComplex : (Fin 2 → ℝ) →L[ℝ] ℂ)‖ ^ 2) * ∫⁻ y, ‖iteratedFDeriv ℝ 2 h y‖ₑ := by
  set T : (Fin 2 → ℝ) →L[ℝ] ℂ := (finTwoArrowEquivComplex : (Fin 2 → ℝ) →L[ℝ] ℂ)
  have hF : ContDiff ℝ ∞ (h ∘ T) := hh.comp T.contDiff
  have hFs : HasCompactSupport (h ∘ T) := hs.comp_homeomorph finTwoArrowEquivComplex.toHomeomorph
  have e : h x = (h ∘ T) (finTwoArrowEquivComplex.symm x) := by simp [T]
  rw [e]
  refine (enorm_le_lintegral_iteratedFDeriv 2 _ hF hFs _).trans ?_
  have hb : ∀ y, ‖iteratedFDeriv ℝ 2 (h ∘ T) y‖ₑ ≤
      ENNReal.ofReal (‖T‖ ^ 2) * ‖iteratedFDeriv ℝ 2 h (T y)‖ₑ := by
    intro y
    rw [T.iteratedFDeriv_comp_right hh y (WithTop.coe_le_coe.2 le_top), ← ofReal_norm,
      ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (((iteratedFDeriv ℝ 2 h (T y)).norm_compContinuousLinearMap_le
      _).trans (le_of_eq ?_))
    simp [mul_comm]
  refine (lintegral_mono hb).trans (le_of_eq ?_)
  have hc : Continuous (iteratedFDeriv ℝ 2 h) := hh.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
  rw [lintegral_const_mul _ (f := fun a => ‖iteratedFDeriv ℝ 2 h (T a)‖ₑ)
    (hc.enorm.measurable.comp T.continuous.measurable)]
  congr 1
  exact Complex.volume_preserving_equiv_pi.symm.lintegral_comp hc.enorm.measurable

theorem sq_setLIntegral_le_measure_mul {α : Type} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (f : α → ℝ≥0∞) (hf : AEMeasurable f (μ.restrict S)) :
    (∫⁻ x in S, f x ∂μ) ^ 2 ≤ μ S * ∫⁻ x in S, f x ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := f) aemeasurable_const hf
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter] at H
  calc (∫⁻ x in S, f x ∂μ) ^ 2
      ≤ (μ S ^ (1 / (2 : ℝ)) * (∫⁻ x in S, f x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (zero_le) H 2
    _ = μ S * ∫⁻ x in S, f x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num [ENNReal.rpow_two]

theorem norm_iteratedFDeriv_iteratedFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ∀ k l : ℕ, ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ l f) x‖ = ‖iteratedFDeriv ℝ (k + l) f x‖
  | 0, l => by rw [norm_iteratedFDeriv_zero, Nat.zero_add]
  | k + 1, l => by
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_iteratedFDeriv f x k (l + 1),
      show k + 1 + l = k + (l + 1) by omega]

end MonopoleEquations.PlanarIteratedPartialDerivSum
