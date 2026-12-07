import MonopoleEquations.RadialAndCylinderGauges.ExteriorDecayAndSemicircleIntegrals
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

lemma coshWeight_nonneg (z : ℂ) : 0 ≤ coshWeight z := by linarith [one_le_coshWeight z]

lemma norm_coshWeight_mul_sq_le {z : ℂ} {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : ‖coshWeight z * a ^ 2‖ ≤ coshWeight z * b ^ 2 := by
  rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_nonneg z) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) (coshWeight_nonneg z)

lemma mem_puncturedPlane_of_mem_halfNormExterior {z : ℂ} (hz : z ∈ halfNormExterior) : z ∈ puncturedPlane := mem_puncturedPlane_of_le_norm (by norm_num : (0 : ℝ) < 1 / 2) hz

lemma allDerivsWeightedL2AwayFromOrigin_derivAlongReal {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsWeightedL2AwayFromOrigin (derivAlongReal f) :=
  allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => integrableOn_halfNormExterior_of_le (continuousOn_coshWeight_mul_iteratedFDerivNorm_sq (contDiffOn_derivAlongReal isOpen_puncturedPlane hf) j) (allDerivsWeightedL2AwayFromOrigin_iff.1 hF (j + 1))
    fun _ hz => norm_coshWeight_mul_sq_le (iteratedFDerivNorm_nonneg _ _ _) (iteratedFDerivNorm_derivAlongReal_le isOpen_puncturedPlane hf (mem_puncturedPlane_of_mem_halfNormExterior hz) j)

lemma allDerivsWeightedL2AwayFromOrigin_derivAlongImag {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsWeightedL2AwayFromOrigin (derivAlongImag f) :=
  allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => integrableOn_halfNormExterior_of_le (continuousOn_coshWeight_mul_iteratedFDerivNorm_sq (contDiffOn_derivAlongImag isOpen_puncturedPlane hf) j) (allDerivsWeightedL2AwayFromOrigin_iff.1 hF (j + 1))
    fun _ hz => norm_coshWeight_mul_sq_le (iteratedFDerivNorm_nonneg _ _ _) (iteratedFDerivNorm_derivAlongImag_le isOpen_puncturedPlane hf (mem_puncturedPlane_of_mem_halfNormExterior hz) j)

lemma allDerivsWeightedL2AwayFromOrigin_congr {f g : ℂ → A} (hF : AllDerivsWeightedL2AwayFromOrigin f) (h : EqOn f g puncturedPlane) : AllDerivsWeightedL2AwayFromOrigin g :=
  allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => (allDerivsWeightedL2AwayFromOrigin_iff.1 hF j).congr_fun
    (fun z hz => by simp only [iteratedFDerivNorm_congr_of_eqOn isOpen_puncturedPlane h (mem_puncturedPlane_of_mem_halfNormExterior hz) j]) (measurableSet_le_norm _)

lemma allDerivsWeightedL2AwayFromOrigin_add {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hg : ContDiffOn ℝ ∞ g puncturedPlane)
    (hF : AllDerivsWeightedL2AwayFromOrigin f) (hG : AllDerivsWeightedL2AwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => f z + g z := by
  refine allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => integrableOn_halfNormExterior_of_le (continuousOn_coshWeight_mul_iteratedFDerivNorm_sq (hf.add hg) j)
    (((allDerivsWeightedL2AwayFromOrigin_iff.1 hF j).const_mul 2).add ((allDerivsWeightedL2AwayFromOrigin_iff.1 hG j).const_mul 2)) fun z hz => ?_
  have h := iteratedFDerivNorm_add_le isOpen_puncturedPlane hf hg (mem_puncturedPlane_of_mem_halfNormExterior hz) j
  have a := iteratedFDerivNorm_nonneg j f z
  have b := iteratedFDerivNorm_nonneg j g z
  have c := iteratedFDerivNorm_nonneg j (fun z => f z + g z) z
  have h2 : iteratedFDerivNorm j (fun z => f z + g z) z ^ 2 ≤ 2 * iteratedFDerivNorm j f z ^ 2 + 2 * iteratedFDerivNorm j g z ^ 2 := by
    have h1 := pow_le_pow_left₀ c h 2
    nlinarith [sq_nonneg (iteratedFDerivNorm j f z - iteratedFDerivNorm j g z)]
  rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_nonneg z) (sq_nonneg _))]
  have := mul_le_mul_of_nonneg_left h2 (coshWeight_nonneg z)
  simp only [Pi.add_apply]
  linarith

lemma allDerivsWeightedL2AwayFromOrigin_clm_apply {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f) (L : A →L[ℝ] B) :
    AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) := by
  refine allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => integrableOn_halfNormExterior_of_le (continuousOn_coshWeight_mul_iteratedFDerivNorm_sq (contDiffOn_clm_comp hf L) j) ((allDerivsWeightedL2AwayFromOrigin_iff.1 hF j).const_mul (‖L‖ ^ 2))
    fun z hz => ?_
  have h := norm_coshWeight_mul_sq_le (z := z) (iteratedFDerivNorm_nonneg _ _ _) (iteratedFDerivNorm_clm_comp_le isOpen_puncturedPlane hf L (mem_puncturedPlane_of_mem_halfNormExterior hz) j)
  rw [mul_pow] at h
  linarith

lemma integrableOn_coshWeight_mul_sq_of_le_sum {u : ℂ → ℝ} (hu : ContinuousOn u puncturedPlane) (n : ℕ) (a : ℕ → ℝ) (F : ℕ → ℂ → ℝ)
    (hF : ∀ i, IntegrableOn (fun z => coshWeight z * F i z ^ 2) halfNormExterior)
    (h : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → 0 ≤ u z ∧ u z ≤ ∑ i ∈ Finset.range (n + 1), a i * F i z) :
    IntegrableOn (fun z => coshWeight z * u z ^ 2) halfNormExterior := by
  refine integrableOn_halfNormExterior_of_le (continuous_coshWeight.continuousOn.mul (hu.pow 2))
    (v := fun z => ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), a i ^ 2 * (coshWeight z * F i z ^ 2))
    ((integrable_finsetSum _ fun i _ => (hF i).const_mul _).const_mul _) fun z hz => ?_
  obtain ⟨h0, h1⟩ := h z hz
  have cs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := fun i => a i * F i z)
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at cs
  have h2 : u z ^ 2 ≤ ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), (a i * F i z) ^ 2 :=
    (pow_le_pow_left₀ h0 h1 2).trans cs
  rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_nonneg z) (sq_nonneg _))]
  have h3 := mul_le_mul_of_nonneg_left h2 (coshWeight_nonneg z)
  have e : coshWeight z * (((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), (a i * F i z) ^ 2) =
      ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), a i ^ 2 * (coshWeight z * F i z ^ 2) := by
    rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma allDerivsWeightedL2AwayFromOrigin_bilinear {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f) (L : A →L[ℝ] B →L[ℝ] C)
    {g : ℂ → B} (hg : ContDiffOn ℝ ∞ g puncturedPlane) (hG : AllDerivsBoundedAwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) (g z) := by
  choose c hc using hG
  refine allDerivsWeightedL2AwayFromOrigin_iff.2 fun n => integrableOn_coshWeight_mul_sq_of_le_sum (continuousOn_iteratedFDerivNorm isOpen_puncturedPlane (contDiffOn_bilinear L hf hg) n) n
    (fun i => ‖L‖ * (n.choose i : ℝ) * max (c (n - i)) 0) (fun i => iteratedFDerivNorm i f) (allDerivsWeightedL2AwayFromOrigin_iff.1 hF)
    fun z hz => ⟨iteratedFDerivNorm_nonneg _ _ _, ?_⟩
  refine (iteratedFDerivNorm_bilinear_le isOpen_puncturedPlane L hf hg (mem_puncturedPlane_of_mem_halfNormExterior hz) n).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a := iteratedFDerivNorm_nonneg i f z
  have b : iteratedFDerivNorm (n - i) g z ≤ max (c (n - i)) 0 := (hc (n - i) z hz).trans (le_max_left _ _)
  have hb0 := iteratedFDerivNorm_nonneg (n - i) g z
  have hL := norm_nonneg L
  have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg hL hch) a)
  linarith [this]

lemma allDerivsWeightedL2AwayFromOrigin_of_eq_outside_ball {f g : ℂ → A} {R d : ℝ} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hd : 0 ≤ d)
    (he : ∀ z : ℂ, R < ‖z‖ → f z = g z) (hg : ∀ j, ∃ R' C, ExpWeightedDerivL2BoundOutsideBall R' d j C g) : AllDerivsWeightedL2AwayFromOrigin f := by
  refine allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => ?_
  obtain ⟨R', C', hi, -⟩ := hg j
  have hM : 0 < max (max R R') 0 + 1 := by positivity
  refine integrableOn_halfNormExterior_of_le_of_integrableOn_tail (continuousOn_coshWeight_mul_iteratedFDerivNorm_sq hf j) hM (hi.mono_set fun z hz => ?_) fun z hz => ?_
  · have : R' ≤ max (max R R') 0 + 1 := by
      have := le_max_right R R'; have := le_max_left (max R R') 0; linarith
    exact this.trans hz
  · have hzR : R < ‖z‖ := by
      have := le_max_left R R'; have := le_max_left (max R R') 0
      have : R < max (max R R') 0 + 1 := by linarith
      exact this.trans_le hz
    have eq : iteratedFDerivNorm j f z = iteratedFDerivNorm j g z :=
      iteratedFDerivNorm_congr_of_eqOn (U := {z : ℂ | R < ‖z‖}) (isOpen_lt continuous_const continuous_norm)
        (fun x hx => he x hx) hzR j
    rw [eq, Real.norm_of_nonneg (mul_nonneg (coshWeight_nonneg z) (sq_nonneg _))]
    have e1 : 1 ≤ Real.exp (d * ‖z‖) := Real.one_le_exp (mul_nonneg hd (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left e1 (coshWeight_nonneg z)
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (iteratedFDerivNorm j g z))
    simpa using this

lemma exists_weightedL2BoundAwayFromOrigin_of_norm_le {f : ℂ → A} {g : ℂ → B} {K R : ℝ} (hf : ContinuousOn f puncturedPlane) (hg : ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C g)
    (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ K * ‖g z‖) : ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C f := by
  obtain ⟨C, hC⟩ := hg
  have hi := (weightedL2BoundAwayFromOrigin_zero_iff.1 hC).1
  apply exists_weightedL2BoundAwayFromOrigin_zero_of_integrableOn
  have e : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (u : ℂ → X),
      (fun z => coshWeight z * iteratedFDerivNorm 0 u z ^ 2) = fun z => coshWeight z * ‖u z‖ ^ 2 := fun X _ _ u => by
    funext z; rw [iteratedFDerivNorm_zero]
  rw [e] at hi ⊢
  have hM : 0 < max R (1 / 2) := lt_max_of_lt_right (by norm_num)
  refine integrableOn_halfNormExterior_of_le_of_integrableOn_tail (continuous_coshWeight.continuousOn.mul (hf.norm.pow 2)) hM
    (((hi.mono_set fun z hz => ?_)).const_mul (K ^ 2)) fun z hz => ?_
  · exact (le_max_right R (1 / 2)).trans hz
  · have h1 := h z ((le_max_left R (1 / 2)).trans hz)
    have h2 := norm_coshWeight_mul_sq_le (z := z) (norm_nonneg _) h1
    rw [mul_pow] at h2
    linarith

end ExteriorWeightedDerivBounds
end MonopoleEquations
