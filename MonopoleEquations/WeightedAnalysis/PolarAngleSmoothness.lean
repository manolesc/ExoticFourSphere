import MonopoleEquations.WeightedAnalysis.TorusPathConjugation
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

open Complex in
section
variable [Fact ScaleFunctionsProperties]
theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
theorem lengthScale_le_two_mul_norm {z : ℂ} (hz : z ≠ 0) : lengthScale z ≤ 2 * ‖z‖ := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).1
theorem continuousOn_iteratedFDeriv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {s : Set E} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j g) s :=
  (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs.uniqueDiffOn).congr
    (fun _ hx => (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hs hx).symm)

theorem exists_norm_iteratedFDeriv_le_of_homogeneous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (a : ℤ) (hg : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ x : E, x ≠ 0 → g (c • x) = (c ^ a) • g x) (j : ℕ) :
    ∃ C, ∀ x : E, x ≠ 0 → ‖iteratedFDeriv ℝ j g x‖ ≤ C * ‖x‖ ^ (a - j) := by
  have hO : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hcont := continuousOn_iteratedFDeriv_of_contDiffOn hO hg j
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hcont.mono (fun x hx => by
      rintro (rfl : x = 0); simp at hx))
  refine ⟨max C 0, fun x hx => ?_⟩
  have hc : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hu0 : ‖x‖⁻¹ • x ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  set L : E →L[ℝ] E := ‖x‖⁻¹ • ContinuousLinearMap.id ℝ E with hL
  have hLx : L x = ‖x‖⁻¹ • x := by simp [L]
  have hpre : IsOpen (L ⁻¹' {0}ᶜ) := hO.preimage L.continuous
  have hLx0 : L x ∈ ({0}ᶜ : Set E) := by rw [hLx]; exact hu0
  have hxpre : x ∈ L ⁻¹' {0}ᶜ := hLx0
  have key := L.iteratedFDerivWithin_comp_right hg hO.uniqueDiffOn hpre.uniqueDiffOn hLx0
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hpre hxpre, iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hO hLx0,
    hLx] at key
  have heq : (g ∘ L) =ᶠ[𝓝 x] fun y => (‖x‖⁻¹ ^ a) • g y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    simp only [Function.comp_apply, L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    exact hh _ (inv_pos.2 hc) y hy
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' ((hg.contDiffAt (hO.mem_nhds hx)).of_le (by exact_mod_cast le_top))] at key
  have hLn : ‖L‖ ≤ ‖x‖⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, norm_norm]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have h2 : ‖(iteratedFDeriv ℝ j g (‖x‖⁻¹ • x)).compContinuousLinearMap (fun _ => L)‖ ≤
      max C 0 * ‖x‖⁻¹ ^ j := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul ((hC _ (by rw [mem_sphere_zero_iff_norm]; exact hu)).trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) hLn j) (by positivity) (le_max_right _ _)
  rw [← key, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (inv_pos.2 hc) a)] at h2
  have e : ‖x‖ ^ (a - (j : ℤ)) = (‖x‖⁻¹ ^ a)⁻¹ * ‖x‖⁻¹ ^ j := by
    rw [inv_zpow, inv_inv, inv_pow, zpow_sub₀ hc.ne', zpow_natCast, div_eq_mul_inv]
  rw [e]
  have hp : 0 < ‖x‖⁻¹ ^ a := zpow_pos (inv_pos.2 hc) a
  calc ‖iteratedFDeriv ℝ j g x‖ = (‖x‖⁻¹ ^ a)⁻¹ * (‖x‖⁻¹ ^ a * ‖iteratedFDeriv ℝ j g x‖) := by
        field_simp
    _ ≤ (‖x‖⁻¹ ^ a)⁻¹ * (max C 0 * ‖x‖⁻¹ ^ j) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = max C 0 * ((‖x‖⁻¹ ^ a)⁻¹ * ‖x‖⁻¹ ^ j) := by ring


theorem scaledJetNormSq_le_of_forall_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (k : ℕ) (z : ℂ)
    (Bd : ℝ) (h : ∀ j ≤ k, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ Bd) : scaledJetNormSq k f z ≤ (k + 1) * Bd ^ 2 := by
  unfold scaledJetNormSq
  calc ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), Bd ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (by have := lengthScale_pos z; positivity)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = (k + 1) * Bd ^ 2 := by simp

theorem exists_scaledJetNormSq_le_of_forall_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (τ : ℂ → ℝ)
    (hτ : ∀ z ∈ originComplement, 0 ≤ τ z)
    (h : ∀ j, ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * τ z) (k : ℕ) :
    ∃ C, ∀ z ∈ originComplement, scaledJetNormSq k f z ≤ C * τ z ^ 2 := by
  choose Cf hCf using h
  refine ⟨(k + 1) * (∑ j ∈ Finset.range (k + 1), |Cf j|) ^ 2, fun z hz => ?_⟩
  have := scaledJetNormSq_le_of_forall_le f k z ((∑ j ∈ Finset.range (k + 1), |Cf j|) * τ z) (fun j hj =>
    (hCf j z hz).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Cf j|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))) (hτ z hz)))
  rw [mul_pow, ← mul_assoc] at this; exact this

theorem exists_scaled_iteratedFDeriv_le_of_homogeneous_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F)
    (hg : ContDiffOn ℝ ∞ g originComplement) (hh : ∀ c : ℝ, 0 < c → ∀ x : ℂ, x ≠ 0 → g (c • x) = (c ^ (0 : ℤ)) • g x)
    (j : ℕ) : ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ C * 1 := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous g 0 hg hh j
  refine ⟨|C| * 2 ^ j, fun z hz => ?_⟩
  have hz' : z ≠ 0 := hz
  have hr := norm_pos_iff.2 hz'
  have h1 := hC z hz'
  have h2 : lengthScale z ^ j ≤ (2 * ‖z‖) ^ j := pow_le_pow_left₀ (lengthScale_pos z).le (lengthScale_le_two_mul_norm hz') j
  have e : (2 * ‖z‖) ^ j * ‖z‖ ^ ((0 : ℤ) - j) = 2 ^ j := by
    rw [mul_pow, zero_sub, zpow_neg, zpow_natCast]; field_simp
  calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ (2 * ‖z‖) ^ j * (|C| * ‖z‖ ^ ((0 : ℤ) - j)) :=
        mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = |C| * 2 ^ j * 1 := by rw [mul_left_comm, e]; ring

theorem isScaledDerivBounded_zero_of_forall_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : ContDiffOn ℝ ∞ f originComplement)
    (h : ∀ j, ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * 1) : IsScaledDerivBounded 0 f :=
  ⟨hf, fun k => by
    obtain ⟨C, hC⟩ := exists_scaledJetNormSq_le_of_forall_le f (fun _ => 1) (fun _ _ => zero_le_one) h k
    exact ⟨C, fun z hz => by simpa using hC z hz⟩⟩

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_of_hasDerivAt_clm_apply {F : ℝ → E} (A : E →L[ℝ] E) (h : ∀ θ, HasDerivAt F (A (F θ)) θ) : ContDiff ℝ ∞ F := by
  have hd : deriv F = fun θ => A (F θ) := funext fun θ => (h θ).deriv
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun θ => (h θ).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun θ => (h θ).differentiableAt, fun h' => absurd h' (by simp), ?_⟩
    rw [hd]; exact A.contDiff.comp ih

theorem periodic_apply_eq_of_coe_angle_eq {F : ℝ → E} (hF : Function.Periodic F (2 * Real.pi)) {a b : ℝ} (h : (a : Real.Angle) = b) :
    F a = F b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have e : a = b + k * (2 * Real.pi) := by linarith
  rw [e]; exact (hF.int_mul k) b

theorem coe_arg_mul_exp_mul_I {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    (Complex.arg (z * Complex.exp (t * Complex.I)) : Real.Angle) = (Complex.arg z : Real.Angle) + t := by
  rw [Complex.arg_mul_coe_angle hz (Complex.exp_ne_zero _), Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

theorem coe_arg_ofReal_mul_exp_mul_I {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (Complex.arg (r * Complex.exp (θ * Complex.I)) : Real.Angle) = θ := by
  rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

theorem contDiffAt_arg_of_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg w := by
  have h := ((Complex.contDiffAt_log hw (n := ∞)).restrict_scalars ℝ)
  have h2 := Complex.imCLM.contDiff.contDiffAt.comp w h
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  simp [Complex.log_im]

variable {F : ℝ → E} (hF : Function.Periodic F (2 * Real.pi)) (hs : ContDiff ℝ ∞ F)
include hF

theorem comp_arg_ofReal_mul_exp_mul_I {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    F (Complex.arg (r * Complex.exp (θ * Complex.I))) = F θ := periodic_apply_eq_of_coe_angle_eq hF (coe_arg_ofReal_mul_exp_mul_I hr θ)

theorem comp_arg_neg {z : ℂ} (hz : z ≠ 0) : F (Complex.arg (-z)) = F (Complex.arg z + Real.pi) := by
  refine periodic_apply_eq_of_coe_angle_eq hF ?_
  rw [Complex.arg_neg_coe_angle hz, Real.Angle.coe_add]

theorem comp_arg_mul_exp_mul_I {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    F (Complex.arg (z * Complex.exp (t * Complex.I))) = F (Complex.arg z + t) := by
  refine periodic_apply_eq_of_coe_angle_eq hF ?_
  rw [coe_arg_mul_exp_mul_I hz, Real.Angle.coe_add]

theorem comp_arg_smul (c : ℝ) (hc : 0 < c) (x : ℂ) (_ : x ≠ 0) :
    F (Complex.arg (c • x)) = (c ^ (0 : ℤ)) • F (Complex.arg x) := by
  rw [zpow_zero, one_smul, Complex.real_smul, Complex.arg_real_mul _ hc]

include hs
theorem contDiffAt_comp_arg {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z => F (Complex.arg z)) z := by
  set θ0 := Complex.arg z
  have hu : z * Complex.exp (-θ0 * Complex.I) = (‖z‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add]
    simp [θ0]
  have hsl : z * Complex.exp (-θ0 * Complex.I) ∈ Complex.slitPlane := by
    rw [hu]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hz)
  have hlin : ContDiffAt ℝ ∞ (fun v : ℂ => v * Complex.exp (-θ0 * Complex.I)) z :=
    (contDiff_id.mul contDiff_const).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (Complex.arg ∘ fun v : ℂ => v * Complex.exp (-θ0 * Complex.I)) z :=
    ContDiffAt.comp z (contDiffAt_arg_of_mem_slitPlane hsl) hlin
  have h1 : ContDiffAt ℝ ∞ (fun v => F (θ0 + Complex.arg (v * Complex.exp (-θ0 * Complex.I)))) z :=
    hs.contDiffAt.comp z (contDiffAt_const.add h3)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with v hv
  have hv' : v ≠ 0 := hv
  have := comp_arg_mul_exp_mul_I hF (mul_ne_zero hv' (Complex.exp_ne_zero (-θ0 * Complex.I))) θ0
  rw [mul_assoc, ← Complex.exp_add] at this
  simp only [Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one] at this
  rw [this, add_comm]; simp only [neg_mul]

theorem contDiffOn_comp_arg : ContDiffOn ℝ ∞ (fun z => F (Complex.arg z)) originComplement :=
  fun z hz => (contDiffAt_comp_arg hF hs hz).contDiffWithinAt

theorem isScaledDerivBounded_zero_comp_arg [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 (fun z => F (Complex.arg z)) :=
  isScaledDerivBounded_zero_of_forall_le _ (contDiffOn_comp_arg hF hs) (exists_scaled_iteratedFDeriv_le_of_homogeneous_zero _ (contDiffOn_comp_arg hF hs) (comp_arg_smul hF))

theorem hasFDerivAt_comp_arg {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun z => F (Complex.arg z)) (fderiv ℝ (fun z => F (Complex.arg z)) z) z :=
  ((contDiffAt_comp_arg hF hs hz).differentiableAt (by simp)).hasFDerivAt

theorem fderiv_comp_arg_apply_self {z : ℂ} (hz : z ≠ 0) : fderiv ℝ (fun z => F (Complex.arg z)) z z = 0 := by
  have hc : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * z) z 0 := by
    have := ((Real.hasDerivAt_exp 0).ofReal_comp).mul_const z
    simpa using this
  have h1 := (hasFDerivAt_comp_arg hF hs hz).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hc (by simp)
  have h2 : HasDerivAt ((fun z => F (Complex.arg z)) ∘ fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * z) 0 0 := by
    have e : ((fun z => F (Complex.arg z)) ∘ fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * z) = fun _ => F (Complex.arg z) := by
      funext t; simp only [Function.comp_apply, Complex.arg_real_mul _ (Real.exp_pos t)]
    rw [e]; exact hasDerivAt_const _ _
  exact h1.unique h2

theorem fderiv_comp_arg_apply_I_mul {z : ℂ} (hz : z ≠ 0) {F' : E} (hd : HasDerivAt F F' (Complex.arg z)) :
    fderiv ℝ (fun z => F (Complex.arg z)) z (Complex.I * z) = F' := by
  have hc : HasDerivAt (fun t : ℝ => z * Complex.exp (t * Complex.I)) (Complex.I * z) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    have := h0.cexp.const_mul z
    simpa [mul_comm] using this
  have h1 := (hasFDerivAt_comp_arg hF hs hz).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hc (by simp)
  have h2 : HasDerivAt ((fun z => F (Complex.arg z)) ∘ fun t : ℝ => z * Complex.exp (t * Complex.I)) F' 0 := by
    have e : ((fun z => F (Complex.arg z)) ∘ fun t : ℝ => z * Complex.exp (t * Complex.I)) =
        fun t => F (Complex.arg z + t) := by
      funext t; exact comp_arg_mul_exp_mul_I hF hz t
    rw [e]; exact HasDerivAt.comp_const_add _ _ (by simpa using hd)
  exact h1.unique h2
end
end TorusPathConjugation
end MonopoleEquations
