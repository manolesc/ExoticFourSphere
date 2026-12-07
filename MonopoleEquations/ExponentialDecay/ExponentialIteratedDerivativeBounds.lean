import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped ContDiff Topology Nat
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ConformalFactorDerivBounds
open PlanarFieldEquations

lemma natCast_le_top (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma contDiff_complexExp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma iteratedFDerivNorm_prodMk_le {a : ℂ → A} {b : ℂ → B} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : ℕ) (z : ℂ) :
    iteratedFDerivNorm j (fun x => (a x, b x)) z ≤ iteratedFDerivNorm j a z + iteratedFDerivNorm j b z := by
  have ha' : ContDiffAt ℝ j a z := (ha.of_le (natCast_le_top j)).contDiffAt
  have hb' : ContDiffAt ℝ j b z := (hb.of_le (natCast_le_top j)).contDiffAt
  have e : (fun x => (a x, b x)) =
      fun x => (ContinuousLinearMap.inl ℝ A B) (a x) + (ContinuousLinearMap.inr ℝ A B) (b x) := by
    funext x; simp
  have h1 := (ContinuousLinearMap.inl ℝ A B).norm_iteratedFDeriv_comp_left ha' le_rfl
  have h2 := (ContinuousLinearMap.inr ℝ A B).norm_iteratedFDeriv_comp_left hb' le_rfl
  have n1 : ‖ContinuousLinearMap.inl ℝ A B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by simp)
  have n2 : ‖ContinuousLinearMap.inr ℝ A B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by simp)
  have c1 : ContDiffAt ℝ j (fun x => (ContinuousLinearMap.inl ℝ A B) (a x)) z :=
    (ContinuousLinearMap.inl ℝ A B).contDiff.contDiffAt.comp z ha'
  have c2 : ContDiffAt ℝ j (fun x => (ContinuousLinearMap.inr ℝ A B) (b x)) z :=
    (ContinuousLinearMap.inr ℝ A B).contDiff.contDiffAt.comp z hb'
  show ‖iteratedFDeriv ℝ j _ z‖ ≤ _
  rw [e, fun_iteratedFDeriv_add_apply c1 c2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (h1.trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) n1
  · refine (h2.trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) n2

lemma iteratedFDerivNorm_const_le (c : ℝ) (j : ℕ) (z : ℂ) : iteratedFDerivNorm j (fun _ : ℂ => c) z ≤ |c| := by
  cases j with
  | zero => simp
  | succ n =>
    have : iteratedFDeriv ℝ (n + 1) (fun _ : ℂ => c) = 0 :=
      iteratedFDeriv_const_of_ne (by omega) c
    show ‖iteratedFDeriv ℝ (n + 1) (fun _ : ℂ => c) z‖ ≤ _
    rw [this]; simp

lemma iteratedFDerivNorm_succ_continuousLinearMap_le (T : ℂ →L[ℝ] ℝ) (n : ℕ) (z : ℂ) : iteratedFDerivNorm (n + 1) (fun x => T x) z ≤ ‖T‖ := by
  show ‖iteratedFDeriv ℝ (n + 1) (fun x => T x) z‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (fun x => T x) = fun _ => T := by funext x; exact T.fderiv
  rw [e]
  cases n with
  | zero => simp
  | succ k =>
    have : iteratedFDeriv ℝ (k + 1) (fun _ : ℂ => T) = 0 :=
      iteratedFDeriv_const_of_ne (by omega) T
    rw [this]; simp
end

lemma iteratedFDerivNorm_fderiv_apply_le (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ) (w : ℂ) :
    iteratedFDerivNorm j (fun z => fderiv ℝ G z v) w ≤ iteratedFDerivNorm (j + 1) G w := by
  set L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have e : (fun z => fderiv ℝ G z v) = L ∘ fderiv ℝ G := rfl
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by
    simp only [L, ContinuousLinearMap.apply_apply]
    exact (u.le_opNorm v).trans (by rw [hv, mul_one, one_mul]))
  have hd : ContDiff ℝ j (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast natCast_le_top (j + 1))
  show ‖iteratedFDeriv ℝ j _ w‖ ≤ ‖iteratedFDeriv ℝ (j + 1) G w‖
  rw [e, ← norm_iteratedFDeriv_fderiv]
  refine (L.norm_iteratedFDeriv_comp_left hd.contDiffAt le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hL

lemma iteratedFDerivNorm_derivAlongReal_le (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) (j : ℕ) (w : ℂ) : iteratedFDerivNorm j (derivAlongReal G) w ≤ iteratedFDerivNorm (j + 1) G w :=
  iteratedFDerivNorm_fderiv_apply_le G hG 1 (by simp) j w

lemma iteratedFDerivNorm_derivAlongImag_le (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) (j : ℕ) (w : ℂ) : iteratedFDerivNorm j (derivAlongImag G) w ≤ iteratedFDerivNorm (j + 1) G w :=
  iteratedFDerivNorm_fderiv_apply_le G hG Complex.I (by simp) j w

lemma contDiff_derivAlongReal {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (derivAlongReal G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma contDiff_derivAlongImag {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (derivAlongImag G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma iteratedFDerivNorm_succ_le_add (L : ℂ → ℝ) (hL : ContDiff ℝ ∞ L) (i : ℕ) (z : ℂ) :
    iteratedFDerivNorm (i + 1) L z ≤ iteratedFDerivNorm i (derivAlongReal L) z + iteratedFDerivNorm i (derivAlongImag L) z := by
  set T₁ : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingleton ℝ Complex.reCLM
  set T₂ : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingleton ℝ Complex.imCLM
  have n1 : ‖T₁‖ ≤ 1 := by simp [T₁, ContinuousLinearMap.norm_toSpanSingleton]
  have n2 : ‖T₂‖ ≤ 1 := by simp [T₂, ContinuousLinearMap.norm_toSpanSingleton]
  have e : fderiv ℝ L = fun x => T₁ (derivAlongReal L x) + T₂ (derivAlongImag L x) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    have h1 : fderiv ℝ L x v = v.re * derivAlongReal L x + v.im * derivAlongImag L x := by
      have := congrArg (fderiv ℝ L x) hv
      rw [map_add, map_smul, map_smul] at this
      simpa [derivAlongReal, derivAlongImag] using this
    rw [h1]
    simp [T₁, T₂, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  have a1 : ContDiffAt ℝ i (derivAlongReal L) z := ((contDiff_derivAlongReal hL).of_le (natCast_le_top i)).contDiffAt
  have a2 : ContDiffAt ℝ i (derivAlongImag L) z := ((contDiff_derivAlongImag hL).of_le (natCast_le_top i)).contDiffAt
  have c1 : ContDiffAt ℝ i (fun x => T₁ (derivAlongReal L x)) z := T₁.contDiff.contDiffAt.comp z a1
  have c2 : ContDiffAt ℝ i (fun x => T₂ (derivAlongImag L x)) z := T₂.contDiff.contDiffAt.comp z a2
  show ‖iteratedFDeriv ℝ (i + 1) L z‖ ≤ ‖iteratedFDeriv ℝ i (derivAlongReal L) z‖ + ‖iteratedFDeriv ℝ i (derivAlongImag L) z‖
  rw [← norm_iteratedFDeriv_fderiv, e, fun_iteratedFDeriv_add_apply c1 c2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (T₁.norm_iteratedFDeriv_comp_left a1 le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) n1)
  · exact (T₂.norm_iteratedFDeriv_comp_left a2 le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) n2)

lemma iteratedFDerivNorm_cexp_le (i : ℕ) (w : ℂ) : iteratedFDerivNorm i Complex.exp w ≤ Real.exp w.re * iteratedFDerivNorm i Complex.exp 0 := by
  set T : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w)
  have nT : ‖T‖ ≤ Real.exp w.re := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun u => ?_
    simp [T, Complex.norm_exp]
  have sm : ContDiff ℝ ∞ Complex.exp := contDiff_complexExp
  have e : Complex.exp = fun z => T (Complex.exp (z - w)) := by
    funext z
    simp [T, ← Complex.exp_add]
  have sm' : ContDiff ℝ ∞ (fun z => Complex.exp (z - w)) :=
    sm.comp (contDiff_id.sub contDiff_const)
  have h := T.norm_iteratedFDeriv_comp_left (x := w) (sm'.of_le (natCast_le_top i)).contDiffAt le_rfl
  have h2 : iteratedFDeriv ℝ i (fun z => Complex.exp (z - w)) w = iteratedFDeriv ℝ i Complex.exp 0 := by
    rw [iteratedFDeriv_comp_sub]; simp
  show ‖iteratedFDeriv ℝ i Complex.exp w‖ ≤ _
  conv_lhs => rw [e]
  refine h.trans ?_
  rw [h2]
  exact mul_le_mul_of_nonneg_right nT (norm_nonneg _)

def expCompConst (n : ℕ) (s : ℝ) : ℝ := 1 + Real.exp s * ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm i Complex.exp 0

lemma one_le_expCompConst (n : ℕ) (s : ℝ) : 1 ≤ expCompConst n s := by
  have : 0 ≤ ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm i Complex.exp 0 :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have := mul_nonneg (Real.exp_pos s).le this
  simp only [expCompConst]; linarith

lemma iteratedFDerivNorm_comp_cexp_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ℂ → A}
    (hg : ContDiffOn ℝ ∞ g puncturedPlane) (n : ℕ) {w : ℂ} {s : ℝ} (hw : w.re ≤ s) {C : ℝ}
    (hC : ∀ i ≤ n, iteratedFDerivNorm i g (Complex.exp w) ≤ C) :
    iteratedFDerivNorm n (fun v => g (Complex.exp v)) w ≤ n ! * C * expCompConst n s ^ n := by
  have hOm : IsOpen puncturedPlane := isOpen_compl_singleton
  have sm : ContDiff ℝ ∞ Complex.exp := contDiff_complexExp
  have hm : Complex.exp w ∈ puncturedPlane := by simp [puncturedPlane, Complex.exp_ne_zero]
  refine norm_iteratedFDeriv_comp_le' (t := puncturedPlane) (N := ∞) ?_ hOm.uniqueDiffOn hg sm (natCast_le_top n) w ?_ ?_
  · rintro _ ⟨x, rfl⟩; simp [puncturedPlane, Complex.exp_ne_zero]
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hOm hm]
    exact hC i hi
  · intro i h1 hi
    have a : iteratedFDerivNorm i Complex.exp w ≤ expCompConst n s := by
      refine (iteratedFDerivNorm_cexp_le i w).trans ?_
      have hs : iteratedFDerivNorm i Complex.exp 0 ≤ ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm i Complex.exp 0 :=
        Finset.single_le_sum (f := fun i => iteratedFDerivNorm i Complex.exp 0) (fun i _ => norm_nonneg _)
          (Finset.mem_range.2 (by omega))
      have : Real.exp w.re * iteratedFDerivNorm i Complex.exp 0 ≤
          Real.exp s * ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm i Complex.exp 0 :=
        mul_le_mul (Real.exp_le_exp.2 hw) hs (norm_nonneg _) (Real.exp_pos _).le
      simp only [expCompConst]; linarith
    exact a.trans (le_self_pow₀ (one_le_expCompConst n s) (by omega))

lemma norm_iteratedFDeriv_real_exp (i : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ i Real.exp x‖ = Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  simp

lemma iteratedFDerivNorm_real_exp_comp_le {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (w : ℂ) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ i, 1 ≤ i → i ≤ n → iteratedFDerivNorm i f w ≤ D) :
    iteratedFDerivNorm n (fun v => Real.exp (f v)) w ≤ n ! * Real.exp (f w) * D ^ n :=
  norm_iteratedFDeriv_comp_le (g := Real.exp) (f := f) (N := ∞) Real.contDiff_exp hf (natCast_le_top n) w
    (fun i _ => (norm_iteratedFDeriv_real_exp i (f w)).le)
    (fun i h1 hi => (hD i h1 hi).trans (le_self_pow₀ hD1 (by omega)))

end ConformalFactorDerivBounds
end MonopoleEquations
