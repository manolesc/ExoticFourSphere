import MonopoleEquations.ExponentialDecay.ExpWeightedDerivBounds
open scoped ContDiff Topology Nat
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def complexMulCLM (c : ℂ) : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ

lemma complexMulCLM_apply (c y : ℂ) : complexMulCLM c y = c * y := by simp [complexMulCLM]

lemma norm_complexMulCLM_le (c : ℂ) : ‖complexMulCLM c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) (fun y => by rw [complexMulCLM_apply, norm_mul])

lemma norm_iteratedFDeriv_comp_mul_le (f : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (c y : ℂ)
    (hy : c * y ∈ U) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x => f (c * x)) y‖ ≤ ‖c‖ ^ i * ‖iteratedFDeriv ℝ i f (c * y)‖ := by
  have hU' : IsOpen (complexMulCLM c ⁻¹' U) := hU.preimage (complexMulCLM c).continuous
  have hy' : y ∈ complexMulCLM c ⁻¹' U := by rw [mem_preimage, complexMulCLM_apply]; exact hy
  have h1 := (complexMulCLM c).iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hU'.uniqueDiffOn
    (x := y) (by rw [complexMulCLM_apply]; exact hy) (i := i) (natCast_le_top i)
  have e1 : (f ∘ complexMulCLM c) = fun x => f (c * x) := by funext x; simp [complexMulCLM_apply]
  rw [iteratedFDerivWithin_of_isOpen i hU' hy', e1, complexMulCLM_apply,
    iteratedFDerivWithin_of_isOpen i hU hy] at h1
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  calc ∏ _j : Fin i, ‖complexMulCLM c‖ ≤ ∏ _j : Fin i, ‖c‖ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_complexMulCLM_le c)
    _ = ‖c‖ ^ i := by simp

def powBoundConst (a : ℕ → ℝ) (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), |a k|

lemma one_le_powBoundConst (a : ℕ → ℝ) (n : ℕ) : 1 ≤ powBoundConst a n := by
  unfold powBoundConst; have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (n + 1)) => abs_nonneg (a k)); linarith

lemma le_powBoundConst_pow (a : ℕ → ℝ) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) : a i ≤ powBoundConst a n ^ i := by
  refine le_trans ?_ (le_self_pow₀ (one_le_powBoundConst a n) (by omega))
  have : |a i| ≤ ∑ k ∈ Finset.range (n + 1), |a k| :=
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg (a k)) (Finset.mem_range.2 (by omega))
  unfold powBoundConst; linarith [le_abs_self (a i)]

def expIteratedFDerivBound (n : ℕ) : ℝ := powBoundConst (fun i => ‖iteratedFDeriv ℝ i Complex.exp 0‖) n
def logIteratedFDerivBound (n : ℕ) : ℝ := powBoundConst (fun i => ‖iteratedFDeriv ℝ i Complex.log 1‖) n

lemma contDiff_complex_exp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp

lemma contDiffOn_complex_log_slitPlane : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane := fun _ hx =>
  ((Complex.contDiffAt_log hx).restrict_scalars ℝ).contDiffWithinAt

lemma norm_iteratedFDeriv_comp_exp_le (f : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) (B : ℝ) (w : ℂ)
    (hw : Complex.exp w ∈ U)
    (hB : ∀ i ≤ j, ‖Complex.exp w‖ ^ i * ‖iteratedFDeriv ℝ i f (Complex.exp w)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f (Complex.exp x)) w‖ ≤ j ! * B * expIteratedFDerivBound j ^ j := by
  set c := Complex.exp w with hc
  have e1 : iteratedFDeriv ℝ j (fun x => f (Complex.exp x)) w =
      iteratedFDeriv ℝ j ((fun y => f (c * y)) ∘ Complex.exp) 0 := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x => f (Complex.exp x)) j w 0
    rw [zero_add] at this
    rw [← this]
    congr 1; funext z; simp [hc, Complex.exp_add, mul_comm]
  set t : Set ℂ := complexMulCLM c ⁻¹' U with ht
  have htO : IsOpen t := hU.preimage (complexMulCLM c).continuous
  have h1t : (1 : ℂ) ∈ t := by rw [ht, mem_preimage, complexMulCLM_apply, mul_one]; exact hw
  set s : Set ℂ := Complex.exp ⁻¹' t with hs
  have hsO : IsOpen s := htO.preimage Complex.continuous_exp
  have h0 : (0 : ℂ) ∈ s := by rw [hs, mem_preimage, Complex.exp_zero]; exact h1t
  rw [e1, ← iteratedFDerivWithin_of_isOpen j hsO h0]
  have hg : ContDiffOn ℝ ∞ (fun y => f (c * y)) t := by
    have := hf.comp_continuousLinearMap (complexMulCLM c)
    convert this using 1; funext y; simp [complexMulCLM_apply]
  refine norm_iteratedFDerivWithin_comp_le hg contDiff_complex_exp.contDiffOn (natCast_le_top j) htO.uniqueDiffOn
    hsO.uniqueDiffOn (fun x hx => hx) h0 ?_ ?_
  · intro i hi
    rw [Complex.exp_zero, iteratedFDerivWithin_of_isOpen i htO h1t]
    refine (norm_iteratedFDeriv_comp_mul_le f U hU hf c 1 (by rw [mul_one]; exact hw) i).trans ?_
    rw [mul_one]; exact hB i hi
  · intro i h1 h2
    rw [iteratedFDerivWithin_of_isOpen i hsO h0]
    exact le_powBoundConst_pow (fun i => ‖iteratedFDeriv ℝ i Complex.exp 0‖) j i h1 h2

lemma norm_pow_mul_norm_iteratedFDeriv_le_of_comp_exp (f : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) (B : ℝ) (z : ℂ)
    (hz : z ≠ 0) (hzU : z ∈ U)
    (hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun x => f (Complex.exp x)) (Complex.log z)‖ ≤ B) :
    ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ j ! * B * logIteratedFDerivBound j ^ j := by
  set fr : ℂ → A := fun y => f (z * y) with hfr
  set t : Set ℂ := complexMulCLM z ⁻¹' U with ht
  have htO : IsOpen t := hU.preimage (complexMulCLM z).continuous
  have hfr' : ContDiffOn ℝ ∞ fr t := by
    have := hf.comp_continuousLinearMap (complexMulCLM z)
    convert this using 1; funext y; simp [hfr, complexMulCLM_apply]
  have hzz : z⁻¹ * z ∈ t := by rw [ht, mem_preimage, complexMulCLM_apply, inv_mul_cancel₀ hz, mul_one]; exact hzU
  have s1 := norm_iteratedFDeriv_comp_mul_le fr t htO hfr' z⁻¹ z hzz j
  have e1 : (fun x => fr (z⁻¹ * x)) = f := by funext x; simp [hfr, ← mul_assoc, mul_inv_cancel₀ hz]
  rw [e1, inv_mul_cancel₀ hz, norm_inv, inv_pow] at s1
  have hzpos : 0 < ‖z‖ ^ j := pow_pos (norm_pos_iff.2 hz) j
  have s2 : ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ ‖iteratedFDeriv ℝ j fr 1‖ := by
    calc ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ ‖z‖ ^ j * ((‖z‖ ^ j)⁻¹ * ‖iteratedFDeriv ℝ j fr 1‖) := by gcongr
      _ = _ := by field_simp
  refine s2.trans ?_
  set h : ℂ → A := fun x => f (Complex.exp (x + Complex.log z)) with hh
  set T : Set ℂ := (fun x => Complex.exp (x + Complex.log z)) ⁻¹' U with hT
  have hTO : IsOpen T := hU.preimage (Complex.continuous_exp.comp (continuous_id.add continuous_const))
  set s : Set ℂ := Complex.slitPlane ∩ t with hs
  have hsO : IsOpen s := Complex.isOpen_slitPlane.inter htO
  have h1s : (1 : ℂ) ∈ s := ⟨Complex.one_mem_slitPlane, by rw [ht, mem_preimage, complexMulCLM_apply, mul_one]; exact hzU⟩
  have eq1 : EqOn fr (h ∘ Complex.log) s := by
    intro y hy
    have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hy.1
    simp [hfr, hh, Complex.exp_add, Complex.exp_log hy0, Complex.exp_log hz, mul_comm]
  rw [← iteratedFDerivWithin_of_isOpen j hsO h1s, iteratedFDerivWithin_congr eq1 h1s j]
  have hhs : ContDiffOn ℝ ∞ h T :=
    hf.comp ((Complex.contDiff_exp.comp (contDiff_id.add contDiff_const)).contDiffOn) (fun x hx => hx)
  have hmaps : MapsTo Complex.log s T := by
    intro y hy
    have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hy.1
    have h2 := hy.2
    rw [ht, mem_preimage, complexMulCLM_apply] at h2
    show Complex.exp (Complex.log y + Complex.log z) ∈ U
    rw [Complex.exp_add, Complex.exp_log hy0, Complex.exp_log hz, mul_comm]; exact h2
  refine norm_iteratedFDerivWithin_comp_le hhs (contDiffOn_complex_log_slitPlane.mono inter_subset_left) (natCast_le_top j) hTO.uniqueDiffOn
    hsO.uniqueDiffOn hmaps h1s ?_ ?_
  · intro i hi
    have h0T : (0 : ℂ) ∈ T := by rw [hT, mem_preimage, zero_add, Complex.exp_log hz]; exact hzU
    rw [Complex.log_one, iteratedFDerivWithin_of_isOpen i hTO h0T]
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x => f (Complex.exp x)) i (Complex.log z) 0
    rw [zero_add] at this
    rw [hh, this]; exact hB i hi
  · intro i h1 h2
    rw [iteratedFDerivWithin_of_isOpen i hsO h1s]
    exact le_powBoundConst_pow (fun i => ‖iteratedFDeriv ℝ i Complex.log 1‖) j i h1 h2

end LogStripDerivativeBounds
end MonopoleEquations
