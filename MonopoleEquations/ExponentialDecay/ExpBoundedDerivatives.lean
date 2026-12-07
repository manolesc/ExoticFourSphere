import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

def HasExpBoundedDerivs (U : Set ℂ) (a : ℝ) (f : ℂ → A) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∃ K : ℕ → ℝ, ∀ j, ∀ w ∈ U, iteratedFDerivNorm j f w ≤ K j * Real.exp (a * w.re)

lemma natCast_le_infty (j : ℕ) : ((j : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

lemma iteratedFDerivNorm_eq_norm_iteratedFDerivWithin {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ∈ U) (j : ℕ) (f : ℂ → A) :
    iteratedFDerivNorm j f w = ‖iteratedFDerivWithin ℝ j f U w‖ := by
  rw [iteratedFDerivWithin_of_isOpen j hU hw]

lemma HasExpBoundedDerivs.add {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f g : ℂ → A} (hf : HasExpBoundedDerivs U a f) (hg : HasExpBoundedDerivs U a g) :
    HasExpBoundedDerivs U a (fun w => f w + g w) := by
  obtain ⟨hf, K, hK⟩ := hf
  obtain ⟨hg, L, hL⟩ := hg
  refine ⟨hf.add hg, fun j => K j + L j, fun j w hw => ?_⟩
  have e := iteratedFDerivWithin_add_apply ((hf w hw).of_le (natCast_le_infty j)) ((hg w hw).of_le (natCast_le_infty j))
    hU.uniqueDiffOn hw
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]
  change ‖iteratedFDerivWithin ℝ j (f + g) U w‖ ≤ _
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]; exact hK j w hw
  · rw [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]; exact hL j w hw

lemma HasExpBoundedDerivs.clm_apply {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f : ℂ → A} (L : A →L[ℝ] B) (hf : HasExpBoundedDerivs U a f) :
    HasExpBoundedDerivs U a (fun w => L (f w)) := by
  obtain ⟨hf, K, hK⟩ := hf
  refine ⟨L.contDiff.comp_contDiffOn hf, fun j => ‖L‖ * K j, fun j w hw => ?_⟩
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]
  have := L.norm_iteratedFDerivWithin_comp_left (hf w hw) hU.uniqueDiffOn hw (n := j) (natCast_le_infty j)
  refine this.trans ?_
  rw [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK j w hw) (norm_nonneg _)

lemma HasExpBoundedDerivs.neg {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f : ℂ → A} (hf : HasExpBoundedDerivs U a f) :
    HasExpBoundedDerivs U a (fun w => -f w) := by
  simpa using hf.clm_apply hU (-ContinuousLinearMap.id ℝ A)

lemma HasExpBoundedDerivs.sub {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f g : ℂ → A} (hf : HasExpBoundedDerivs U a f) (hg : HasExpBoundedDerivs U a g) :
    HasExpBoundedDerivs U a (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add hU (hg.neg hU)

lemma HasExpBoundedDerivs.bilinear_apply {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} {f : ℂ → A} {g : ℂ → B} (M : A →L[ℝ] B →L[ℝ] C)
    (hf : HasExpBoundedDerivs U a f) (hg : HasExpBoundedDerivs U b g) : HasExpBoundedDerivs U (a + b) (fun w => M (f w) (g w)) := by
  obtain ⟨hf, K, hK⟩ := hf
  obtain ⟨hg, L, hL⟩ := hg
  refine ⟨M.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg),
    fun n => ‖M‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i * L (n - i), fun n w hw => ?_⟩
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]
  refine (M.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hw (natCast_le_infty n)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw, ← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]
  have h1 := hK i w hw
  have h2 := hL (n - i) w hw
  have e : (n.choose i : ℝ) * K i * L (n - i) * Real.exp ((a + b) * w.re) =
      (n.choose i : ℝ) * ((K i * Real.exp (a * w.re)) * (L (n - i) * Real.exp (b * w.re))) := by
    rw [add_mul, Real.exp_add]; ring
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
    (Nat.cast_nonneg _)

lemma HasExpBoundedDerivs.smul {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} {f : ℂ → ℝ} {g : ℂ → A}
    (hf : HasExpBoundedDerivs U a f) (hg : HasExpBoundedDerivs U b g) : HasExpBoundedDerivs U (a + b) (fun w => f w • g w) :=
  hf.bilinear_apply hU (ContinuousLinearMap.lsmul ℝ ℝ)  hg

lemma HasExpBoundedDerivs.mono {U : Set ℂ} {a a' : ℝ} {f : ℂ → A} (ha : a' ≤ a) (hU : ∀ w ∈ U, w.re ≤ 0)
    (hf : HasExpBoundedDerivs U a f) : HasExpBoundedDerivs U a' f := by
  obtain ⟨hf, K, hK⟩ := hf
  refine ⟨hf, fun j => max (K j) 0, fun j w hw => (hK j w hw).trans ?_⟩
  show K j * _ ≤ max (K j) 0 * _
  refine (mul_le_mul_of_nonneg_right (le_max_left (K j) 0) (Real.exp_pos _).le).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)
  nlinarith [hU w hw]

lemma HasExpBoundedDerivs.congr_of_eqOn {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f g : ℂ → A} (hf : HasExpBoundedDerivs U a f) (h : Set.EqOn f g U) :
    HasExpBoundedDerivs U a g := by
  obtain ⟨hf, K, hK⟩ := hf
  refine ⟨hf.congr fun x hx => (h hx).symm, K, fun j w hw => ?_⟩
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw, iteratedFDerivWithin_congr (fun x hx => (h hx).symm) hw, ← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw]
  exact hK j w hw

lemma HasExpBoundedDerivs.of_expBoundedOnLeftHalfPlane {U : Set ℂ} {a s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (hc : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (hs : ContDiffOn ℝ ∞ f U) (hU : ∀ w ∈ U, w.re ≤ s₀) : HasExpBoundedDerivs U a f :=
  ⟨hs, C, fun j w hw => hc j w (hU w hw)⟩

lemma iteratedFDerivNorm_add_le {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {w : ℂ} (hw : w ∈ U) (j : ℕ) : iteratedFDerivNorm j (fun x => f x + g x) w ≤ iteratedFDerivNorm j f w + iteratedFDerivNorm j g w := by
  have e := iteratedFDerivWithin_add_apply ((hf w hw).of_le (natCast_le_infty j)) ((hg w hw).of_le (natCast_le_infty j))
    hU.uniqueDiffOn hw
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw j f, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw j g]
  change ‖iteratedFDerivWithin ℝ j (f + g) U w‖ ≤ _
  rw [e]; exact norm_add_le _ _

lemma iteratedFDerivNorm_clm_apply_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U)
    (L : A →L[ℝ] B) (j : ℕ) : iteratedFDerivNorm j (fun x => L (f x)) w ≤ ‖L‖ * iteratedFDerivNorm j f w := by
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw j f]
  exact L.norm_iteratedFDerivWithin_comp_left (hf w hw) hU.uniqueDiffOn hw (n := j) (natCast_le_infty j)

lemma contDiffOn_fderiv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by simp)

lemma contDiffOn_fderiv_apply {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U :=
  (ContinuousLinearMap.apply ℝ A v).contDiff.comp_contDiffOn (contDiffOn_fderiv hU hf)

lemma iteratedFDerivNorm_fderiv_apply_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U)
    (v : ℂ) (j : ℕ) : iteratedFDerivNorm j (fun x => fderiv ℝ f x v) w ≤ ‖v‖ * iteratedFDerivNorm (j + 1) f w := by
  have h := iteratedFDerivNorm_clm_apply_le hU (contDiffOn_fderiv hU hf) hw (ContinuousLinearMap.apply ℝ A v) j
  have hn : ‖ContinuousLinearMap.apply ℝ A v‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun φ => by
      simpa [mul_comm] using φ.le_opNorm v
  refine h.trans ?_
  simp only [iteratedFDerivNorm] at *
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

lemma HasExpBoundedDerivs.fderiv_apply_const {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f : ℂ → A} (hf : HasExpBoundedDerivs U a f) (v : ℂ) :
    HasExpBoundedDerivs U a (fun x => fderiv ℝ f x v) := by
  obtain ⟨hf, K, hK⟩ := hf
  refine ⟨contDiffOn_fderiv_apply hU hf v, fun j => ‖v‖ * K (j + 1), fun j w hw => (iteratedFDerivNorm_fderiv_apply_le hU hf hw v j).trans ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK (j + 1) w hw) (norm_nonneg _)

lemma HasExpBoundedDerivs.derivAlongReal_of_isOpen {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f : ℂ → A} (hf : HasExpBoundedDerivs U a f) : HasExpBoundedDerivs U a (derivAlongReal f) :=
  hf.fderiv_apply_const hU 1

lemma HasExpBoundedDerivs.derivAlongImag_of_isOpen {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f : ℂ → A} (hf : HasExpBoundedDerivs U a f) : HasExpBoundedDerivs U a (derivAlongImag f) :=
  hf.fderiv_apply_const hU Complex.I

lemma HasExpBoundedDerivs.hasExpBoundedDerivs_twistedDerivAlongImag {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {f : ℂ → A} (hf : HasExpBoundedDerivs U a f) (Y : A →L[ℝ] A) :
    HasExpBoundedDerivs U a (twistedDerivAlongImag Y f) :=
  (hf.derivAlongImag_of_isOpen hU).sub hU (hf.clm_apply hU Y)

lemma HasExpBoundedDerivs.exp_mul_re {U : Set ℂ} (κ : ℝ) : HasExpBoundedDerivs U κ (fun w => Real.exp (κ * w.re)) := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (κ * s)) := by fun_prop
  refine ⟨(hc.comp Complex.reCLM.contDiff).contDiffOn, fun j => |κ| ^ j, fun j w _ => ?_⟩
  have e : (fun w : ℂ => Real.exp (κ * w.re)) = (fun s : ℝ => Real.exp (κ * s)) ∘ Complex.reCLM := rfl
  simp only [iteratedFDerivNorm]
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc _ (natCast_le_infty j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Complex.reCLM_norm, Finset.prod_const_one, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_exp_const_mul]
  simp [abs_pow, Complex.reCLM_apply]

def reSmulRight (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : A →L[ℝ] ℂ →L[ℝ] A :=
  ContinuousLinearMap.smulRightL ℝ ℂ A Complex.reCLM
def imSmulRight (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : A →L[ℝ] ℂ →L[ℝ] A :=
  ContinuousLinearMap.smulRightL ℝ ℂ A Complex.imCLM

lemma fderiv_eq_reSmulRight_add_imSmulRight (f : ℂ → A) (x : ℂ) : fderiv ℝ f x = reSmulRight A (derivAlongReal f x) + imSmulRight A (derivAlongImag f x) := by
  ext1 z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : fderiv ℝ f x z = z.re • fderiv ℝ f x 1 + z.im • fderiv ℝ f x Complex.I := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rw [h2]
  simp [reSmulRight, imSmulRight, derivAlongReal, derivAlongImag]

lemma iteratedFDerivNorm_succ_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U)
    (j : ℕ) : iteratedFDerivNorm (j + 1) f w ≤ ‖reSmulRight A‖ * iteratedFDerivNorm j (derivAlongReal f) w + ‖imSmulRight A‖ * iteratedFDerivNorm j (derivAlongImag f) w := by
  have e : fderiv ℝ f = fun x => reSmulRight A (derivAlongReal f x) + imSmulRight A (derivAlongImag f x) := funext (fderiv_eq_reSmulRight_add_imSmulRight f)
  have h1 : iteratedFDerivNorm (j + 1) f w = iteratedFDerivNorm j (fderiv ℝ f) w := by simp only [iteratedFDerivNorm]; rw [norm_iteratedFDeriv_fderiv]
  rw [h1, e]
  have hdt : ContDiffOn ℝ ∞ (derivAlongReal f) U := contDiffOn_fderiv_apply hU hf 1
  have hdh : ContDiffOn ℝ ∞ (derivAlongImag f) U := contDiffOn_fderiv_apply hU hf Complex.I
  refine (iteratedFDerivNorm_add_le hU ((reSmulRight A).contDiff.comp_contDiffOn hdt) ((imSmulRight A).contDiff.comp_contDiffOn hdh) hw j).trans
    (add_le_add (iteratedFDerivNorm_clm_apply_le hU hdt hw _ j) (iteratedFDerivNorm_clm_apply_le hU hdh hw _ j))

end
end CylinderHigherDerivBounds
end MonopoleEquations
