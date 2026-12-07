import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

lemma natCast_le_infty (j : ℕ) : ((j : ℕ∞ω)) ≤ ∞ := by exact_mod_cast le_top

lemma isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

lemma mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := Set.mem_compl_singleton_iff

lemma mem_puncturedPlane_of_le_norm {z : ℂ} {R : ℝ} (hR : 0 < R) (hz : R ≤ ‖z‖) : z ∈ puncturedPlane := by
  rw [mem_puncturedPlane]; rintro rfl; simp at hz; linarith

lemma contDiffAt_of_contDiffOn_of_isOpen {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)

lemma iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (k : ℕ) (f : ℂ → A) :
    iteratedFDerivWithin ℝ k f U z = iteratedFDeriv ℝ k f z := iteratedFDerivWithin_of_isOpen k hU hz

lemma iteratedFDerivNorm_nonneg (j : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ iteratedFDerivNorm j f z := norm_nonneg _

lemma iteratedFDerivNorm_zero (f : ℂ → A) (z : ℂ) : iteratedFDerivNorm 0 f z = ‖f z‖ := norm_iteratedFDeriv_zero

lemma continuousOn_iteratedFDerivNorm {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (iteratedFDerivNorm j f) U := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (natCast_le_infty j) hU.uniqueDiffOn
  exact (h.congr (fun z hz => (iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hz j f).symm)).norm

lemma iteratedFDerivNorm_congr_of_eqOn {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → A} (h : EqOn f g U) {z : ℂ} (hz : z ∈ U) (j : ℕ) :
    iteratedFDerivNorm j f z = iteratedFDerivNorm j g z := by
  have : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h
  simp only [iteratedFDerivNorm, (this.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]

lemma iteratedFDerivNorm_clm_comp_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (L : A →L[ℝ] B)
    {z : ℂ} (hz : z ∈ U) (j : ℕ) : iteratedFDerivNorm j (fun x => L (f x)) z ≤ ‖L‖ * iteratedFDerivNorm j f z :=
  L.norm_iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_of_isOpen hU hf hz) (natCast_le_infty j)

lemma iteratedFDerivNorm_add_le {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U) (j : ℕ) :
    iteratedFDerivNorm j (fun x => f x + g x) z ≤ iteratedFDerivNorm j f z + iteratedFDerivNorm j g z := by
  have h := iteratedFDeriv_add_apply (i := j) ((contDiffAt_of_contDiffOn_of_isOpen hU hf hz).of_le (natCast_le_infty j))
    ((contDiffAt_of_contDiffOn_of_isOpen hU hg hz).of_le (natCast_le_infty j))
  show ‖iteratedFDeriv ℝ j (f + g) z‖ ≤ _
  rw [h]; exact norm_add_le _ _

lemma iteratedFDerivNorm_bilinear_le {U : Set ℂ} (hU : IsOpen U) (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    iteratedFDerivNorm n (fun x => L (f x) (g x)) z ≤
      ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedFDerivNorm i f z * iteratedFDerivNorm (n - i) g z := by
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hz (n := n) (natCast_le_infty n)
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hz] at h
  exact h

lemma contDiffOn_clm_comp {U : Set ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (L : A →L[ℝ] B) :
    ContDiffOn ℝ ∞ (fun x => L (f x)) U := L.contDiff.comp_contDiffOn hf

lemma contDiffOn_bilinear {U : Set ℂ} (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun x => L (f x) (g x)) U :=
  (L.contDiff.comp_contDiffOn hf).clm_apply hg

lemma contDiffOn_fderiv_of_isOpen {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)

lemma contDiffOn_derivAlongReal {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongReal f) U := (contDiffOn_fderiv_of_isOpen hU hf).clm_apply contDiffOn_const

lemma contDiffOn_derivAlongImag {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongImag f) U := (contDiffOn_fderiv_of_isOpen hU hf).clm_apply contDiffOn_const

lemma iteratedFDerivNorm_derivAlongReal_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U)
    (j : ℕ) : iteratedFDerivNorm j (derivAlongReal f) z ≤ iteratedFDerivNorm (j + 1) f z := by
  have h := norm_iteratedFDeriv_clm_apply_const (c := (1 : ℂ)) (contDiffAt_of_contDiffOn_of_isOpen hU (contDiffOn_fderiv_of_isOpen hU hf) hz) (natCast_le_infty j)
  rw [norm_iteratedFDeriv_fderiv] at h
  show ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y 1) z‖ ≤ _
  simpa using h

lemma iteratedFDerivNorm_derivAlongImag_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U)
    (j : ℕ) : iteratedFDerivNorm j (derivAlongImag f) z ≤ iteratedFDerivNorm (j + 1) f z := by
  have h := norm_iteratedFDeriv_clm_apply_const (c := Complex.I) (contDiffAt_of_contDiffOn_of_isOpen hU (contDiffOn_fderiv_of_isOpen hU hf) hz) (natCast_le_infty j)
  rw [norm_iteratedFDeriv_fderiv] at h
  show ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y Complex.I) z‖ ≤ _
  simpa using h

def smulRightRe : A →L[ℝ] ℂ →L[ℝ] A := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.reCLM
def imSmulRightCLM : A →L[ℝ] ℂ →L[ℝ] A := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.imCLM

lemma smulRightL_apply_apply (c : ℂ →L[ℝ] ℝ) (a : A) (v : ℂ) :
    ContinuousLinearMap.smulRightL ℝ ℂ A c a v = c v • a := rfl

lemma fderiv_eq_smulRightRe_add_imSmulRightCLM (f : ℂ → A) : fderiv ℝ f = fun z => smulRightRe (derivAlongReal f z) + imSmulRightCLM (derivAlongImag f z) := by
  funext z
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  simp only [smulRightRe, imSmulRightCLM, ContinuousLinearMap.add_apply, smulRightL_apply_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, derivAlongReal, derivAlongImag]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

def fderivNormBoundConst (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : ℝ := ‖(smulRightRe : A →L[ℝ] ℂ →L[ℝ] A)‖ + ‖(imSmulRightCLM : A →L[ℝ] ℂ →L[ℝ] A)‖

lemma fderivNormBoundConst_nonneg : 0 ≤ fderivNormBoundConst A := by unfold fderivNormBoundConst; positivity

lemma iteratedFDerivNorm_succ_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U)
    (j : ℕ) : iteratedFDerivNorm (j + 1) f z ≤ fderivNormBoundConst A * (iteratedFDerivNorm j (derivAlongReal f) z + iteratedFDerivNorm j (derivAlongImag f) z) := by
  have e : iteratedFDerivNorm (j + 1) f z = iteratedFDerivNorm j (fderiv ℝ f) z := norm_iteratedFDeriv_fderiv.symm
  rw [e, fderiv_eq_smulRightRe_add_imSmulRightCLM f]
  have h1 := iteratedFDerivNorm_add_le hU (contDiffOn_clm_comp (contDiffOn_derivAlongReal hU hf) smulRightRe) (contDiffOn_clm_comp (contDiffOn_derivAlongImag hU hf) imSmulRightCLM) hz j
  have h2 := iteratedFDerivNorm_clm_comp_le hU (contDiffOn_derivAlongReal hU hf) (smulRightRe : A →L[ℝ] ℂ →L[ℝ] A) hz j
  have h3 := iteratedFDerivNorm_clm_comp_le hU (contDiffOn_derivAlongImag hU hf) (imSmulRightCLM : A →L[ℝ] ℂ →L[ℝ] A) hz j
  have n1 := iteratedFDerivNorm_nonneg j (derivAlongReal f) z
  have n2 := iteratedFDerivNorm_nonneg j (derivAlongImag f) z
  have q1 : 0 ≤ ‖(smulRightRe : A →L[ℝ] ℂ →L[ℝ] A)‖ := norm_nonneg _
  have q2 : 0 ≤ ‖(imSmulRightCLM : A →L[ℝ] ℂ →L[ℝ] A)‖ := norm_nonneg _
  unfold fderivNormBoundConst
  nlinarith

end ExteriorWeightedDerivBounds
end MonopoleEquations
