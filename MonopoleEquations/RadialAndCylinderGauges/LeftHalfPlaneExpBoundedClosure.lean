import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace LeftHalfPlaneExpBounds
open PlanarFieldEquations

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A'']

lemma natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp

lemma isOpen_re_lt (s₁ : ℝ) : IsOpen {w : ℂ | w.re < s₁} := isOpen_lt Complex.continuous_re continuous_const

lemma nonneg_of_expBounded {a s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (j : ℕ) : 0 ≤ C j := by
  have h0 := h j (s₀ : ℂ) (by simp)
  have h1 : 0 ≤ iteratedFDerivNorm j f (s₀ : ℂ) := norm_nonneg _
  have h2 : 0 < Real.exp (a * (s₀ : ℂ).re) := Real.exp_pos _
  by_contra hc
  replace hc := lt_of_not_ge hc
  nlinarith [mul_neg_of_neg_of_pos hc h2]

lemma expBounded_of_le {a s₀ : ℝ} {C C' : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (hC : ∀ j, C j ≤ C' j) :
    ExpBoundedOnLeftHalfPlane a s₀ C' f := fun j w hw =>
  (h j w hw).trans (mul_le_mul_of_nonneg_right (hC j) (Real.exp_pos _).le)

lemma expBounded_mono_exponent {a a' s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (ha : a' ≤ a) :
    ExpBoundedOnLeftHalfPlane a' s₀ (fun j => C j * Real.exp ((a - a') * s₀)) f := by
  intro j w hw
  refine (h j w hw).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (nonneg_of_expBounded h j)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hw)]

lemma expBounded_congr {a s₀ s₁ : ℝ} {C : ℕ → ℝ} {f g : ℂ → A} (hs : s₀ < s₁) (h : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (hfg : Set.EqOn f g {w : ℂ | w.re < s₁}) : ExpBoundedOnLeftHalfPlane a s₀ C g := by
  intro j w hw
  have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
  have he : f =ᶠ[𝓝 w] g := Filter.eventuallyEq_of_mem ((isOpen_re_lt s₁).mem_nhds hw') hfg
  have := (he.iteratedFDeriv ℝ j).eq_of_nhds
  have hj := h j w hw
  simp only [iteratedFDerivNorm] at hj ⊢
  rw [← this]; exact hj

lemma expBounded_comp_continuousLinearMap {a s₀ s₁ : ℝ} (hs : s₀ < s₁) {C : ℕ → ℝ} {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁}) (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (L : A →L[ℝ] A') :
    ExpBoundedOnLeftHalfPlane a s₀ (fun j => ‖L‖ * C j) (fun w => L (f w)) := by
  intro j w hw
  have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
  have hfa : ContDiffAt ℝ ∞ f w := hf.contDiffAt ((isOpen_re_lt s₁).mem_nhds hw')
  have key := L.norm_iteratedFDeriv_comp_left hfa (n := j) (natCast_le_top j)
  calc iteratedFDerivNorm j (fun w => L (f w)) w ≤ ‖L‖ * iteratedFDerivNorm j f w := key
    _ ≤ ‖L‖ * (C j * Real.exp (a * w.re)) := mul_le_mul_of_nonneg_left (h j w hw) (norm_nonneg _)
    _ = ‖L‖ * C j * Real.exp (a * w.re) := by ring

lemma expBoundedOnLeftHalfPlane_add {a s₀ s₁ : ℝ} (hs : s₀ < s₁) {C D : ℕ → ℝ} {f g : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁}) (h : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (hg : ContDiffOn ℝ ∞ g {w : ℂ | w.re < s₁}) (h' : ExpBoundedOnLeftHalfPlane a s₀ D g) :
    ExpBoundedOnLeftHalfPlane a s₀ (fun j => C j + D j) (fun w => f w + g w) := by
  intro j w hw
  have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
  have hfa : ContDiffAt ℝ ∞ f w := hf.contDiffAt ((isOpen_re_lt s₁).mem_nhds hw')
  have hga : ContDiffAt ℝ ∞ g w := hg.contDiffAt ((isOpen_re_lt s₁).mem_nhds hw')
  have he : (fun w => f w + g w) = f + g := rfl
  simp only [iteratedFDerivNorm]
  rw [he, iteratedFDeriv_add_apply (hfa.of_le (natCast_le_top j)) (hga.of_le (natCast_le_top j)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h j w hw) (h' j w hw))

lemma expBoundedOnLeftHalfPlane_fderiv {a s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) :
    ExpBoundedOnLeftHalfPlane a s₀ (fun j => C (j + 1)) (fderiv ℝ f) := by
  intro j w hw
  simp only [iteratedFDerivNorm]
  rw [norm_iteratedFDeriv_fderiv]
  exact h (j + 1) w hw

lemma expBoundedOnLeftHalfPlane_bilinear {a a' s₀ s₁ : ℝ} (hs : s₀ < s₁) {C D : ℕ → ℝ} {f : ℂ → A} {g : ℂ → A'}
    (hf : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁}) (h : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (hg : ContDiffOn ℝ ∞ g {w : ℂ | w.re < s₁}) (h' : ExpBoundedOnLeftHalfPlane a' s₀ D g) (L : A →L[ℝ] A' →L[ℝ] A'') :
    ExpBoundedOnLeftHalfPlane (a + a') s₀ (fun n => ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * D (n - i))
      (fun w => L (f w) (g w)) := by
  intro n w hw
  have hU := isOpen_re_lt s₁
  have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
  have key := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hw' (n := n) (natCast_le_top n)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hw'] at key
  simp only [iteratedFDerivNorm]
  refine key.trans ?_
  have hC := nonneg_of_expBounded h
  have hD := nonneg_of_expBounded h'
  calc ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f w‖ *
        ‖iteratedFDeriv ℝ (n - i) g w‖
      ≤ ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C i * Real.exp (a * w.re)) *
        (D (n - i) * Real.exp (a' * w.re)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine Finset.sum_le_sum fun i _ => ?_
        have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h i w hw) hch) (h' _ w hw) (norm_nonneg _)
          (mul_nonneg hch (mul_nonneg (hC i) (Real.exp_pos _).le))
    _ = (‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * D (n - i)) *
        Real.exp ((a + a') * w.re) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, Real.exp_add]; ring

lemma exists_expBoundedOnLeftHalfPlane_comp_mul {a s₀ s₁ : ℝ} (hs : s₀ < s₁) {C : ℕ → ℝ} {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁}) (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (b : ℝ) (hb : 0 < b) :
    ∃ C', ExpBoundedOnLeftHalfPlane (a * b) (s₀ / b) C' fun w => f (b * w) := by
  set g : ℂ →L[ℝ] ℂ := b • ContinuousLinearMap.id ℝ ℂ with hgdef
  have hgw : ∀ w, g w = (b : ℂ) * w := fun w => by simp [hgdef, Complex.real_smul]
  have hfun : (fun w => f (b * w)) = f ∘ g := by funext w; simp [hgw]
  refine ⟨fun j => C j * ‖g‖ ^ j, ?_⟩
  intro j w hw
  have hU := isOpen_re_lt s₁
  have hgre : (g w).re = b * w.re := by rw [hgw]; simp
  have hgs : (g w).re ≤ s₀ := by
    rw [hgre]; have := (le_div_iff₀ hb).1 hw; linarith
  have hx : g w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hgs hs
  have hU' : IsOpen (g ⁻¹' {w : ℂ | w.re < s₁}) := hU.preimage g.continuous
  have key := g.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hU'.uniqueDiffOn hx (i := j) (natCast_le_top j)
  rw [iteratedFDerivWithin_of_isOpen _ hU' hx, iteratedFDerivWithin_of_isOpen _ hU hx] at key
  simp only [iteratedFDerivNorm]
  rw [hfun, key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := h j (g w) hgs
  simp only [iteratedFDerivNorm] at this
  rw [hgre] at this
  calc ‖iteratedFDeriv ℝ j f (g w)‖ * ‖g‖ ^ j ≤ C j * Real.exp (a * (b * w.re)) * ‖g‖ ^ j :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = C j * ‖g‖ ^ j * Real.exp (a * b * w.re) := by rw [← mul_assoc a b]; ring

lemma iteratedFDerivNorm_comp_clm_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ → X}
    (hT : ContDiff ℝ ∞ T) (L : ℂ →L[ℝ] ℝ) (j : ℕ) (w : ℂ) :
    iteratedFDerivNorm j (fun w => T (L w)) w ≤ ‖iteratedFDeriv ℝ j T (L w)‖ * ‖L‖ ^ j := by
  have hfun : (fun w => T (L w)) = T ∘ L := rfl
  simp only [iteratedFDerivNorm]
  rw [hfun, L.iteratedFDeriv_comp_right hT w (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_rfl

lemma expBoundedOnLeftHalfPlane_comp_clm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ → X}
    (hT : ContDiff ℝ ∞ T) (M : ℕ → ℝ) (hM : ∀ j θ, ‖iteratedFDeriv ℝ j T θ‖ ≤ M j) (L : ℂ →L[ℝ] ℝ) (s₀ : ℝ) :
    ExpBoundedOnLeftHalfPlane 0 s₀ (fun j => M j * ‖L‖ ^ j) (fun w => T (L w)) := by
  intro j w _
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact (iteratedFDerivNorm_comp_clm_le hT L j w).trans (mul_le_mul_of_nonneg_right (hM j _) (by positivity))

lemma exists_expBoundedOnLeftHalfPlane_exp_mul_re (b s₀ : ℝ) : ∃ C, ExpBoundedOnLeftHalfPlane b s₀ C fun w : ℂ => Real.exp (b * w.re) := by
  set L : ℂ →L[ℝ] ℝ := b • Complex.reCLM with hL
  have hLw : ∀ w : ℂ, L w = b * w.re := fun w => by simp [hL]
  refine ⟨fun j => ‖L‖ ^ j, fun j w _ => ?_⟩
  have hfun : (fun w : ℂ => Real.exp (b * w.re)) = fun w => Real.exp (L w) := by funext w; rw [hLw]
  rw [hfun]
  refine (iteratedFDerivNorm_comp_clm_le Real.contDiff_exp L j w).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, hLw,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]

lemma exists_expBoundedOnLeftHalfPlane_cos_sin_mul_im (b s₀ : ℝ) : ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w : ℂ => Real.cos (b * w.im)) ∧
    ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => Real.sin (b * w.im) := by
  set L : ℂ →L[ℝ] ℝ := b • Complex.imCLM with hL
  have hLw : ∀ w : ℂ, L w = b * w.im := fun w => by simp [hL]
  have h1 : (fun w : ℂ => Real.cos (b * w.im)) = fun w => Real.cos (L w) := by funext w; rw [hLw]
  have h2 : (fun w : ℂ => Real.sin (b * w.im)) = fun w => Real.sin (L w) := by funext w; rw [hLw]
  refine ⟨fun j => 1 * ‖L‖ ^ j, ?_, ?_⟩
  · rw [h1]
    refine expBoundedOnLeftHalfPlane_comp_clm Real.contDiff_cos (fun _ => 1) (fun j θ => ?_) L s₀
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one j θ
  · rw [h2]
    refine expBoundedOnLeftHalfPlane_comp_clm Real.contDiff_sin (fun _ => 1) (fun j θ => ?_) L s₀
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one j θ

end LeftHalfPlaneExpBounds
end MonopoleEquations
