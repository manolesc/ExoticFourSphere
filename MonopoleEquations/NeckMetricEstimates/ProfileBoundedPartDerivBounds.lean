import MonopoleEquations.NeckMetricEstimates.SecondDerivativeCalculus
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.ProfileSecondDerivLowerBound
open BubbleGluing

variable {ι : Type}
abbrev singletonOneOne (ι : Type) : ι → Set (ℝ × ℝ) := fun _ => {(1, 1)}

theorem hasUniformDerivBounds_fun_const_of_isSmoothNear {g : ℝ × ℝ → ℝ} (hg : IsSmoothNear g (1, 1)) : HasUniformDerivBounds 2 (singletonOneOne ι) 1 fun _ => g := by
  refine ⟨fun _ x hx => by rw [mem_singleton_iff.1 hx]; exact hg,
    ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j g (1, 1)‖, by positivity, fun _ x hx j hj => ?_⟩
  rw [mem_singleton_iff.1 hx, Pi.one_apply, mul_one]
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g (1, 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (by omega))

theorem hasUniformDerivBounds_mul_of_one_right {w : ι → ℝ} {f g : ι → ℝ × ℝ → ℝ} (hf : HasUniformDerivBounds 2 (singletonOneOne ι) w f) (hg : HasUniformDerivBounds 2 (singletonOneOne ι) 1 g) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i x => f i x * g i x := by
  simpa using HasUniformDerivBounds.bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem hasUniformDerivBounds_mul_of_one_left {w : ι → ℝ} {f g : ι → ℝ × ℝ → ℝ} (hf : HasUniformDerivBounds 2 (singletonOneOne ι) 1 f) (hg : HasUniformDerivBounds 2 (singletonOneOne ι) w g) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i x => f i x * g i x := by
  simpa [mul_comm] using hasUniformDerivBounds_mul_of_one_right hg hf

theorem hasUniformDerivBounds_const_of_abs_le {w c : ι → ℝ} (C : ℝ) (h : ∀ i, |c i| ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i _ => c i := HasUniformDerivBounds.const _ _ _ c ⟨C, h⟩ hw

theorem hasUniformDerivBounds_one_of_le_one {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {w : ι → ℝ} {f : ι → ℝ × ℝ → A}
    (hf : HasUniformDerivBounds 2 (singletonOneOne ι) w f) (hw : ∀ i, w i ≤ 1) : HasUniformDerivBounds 2 (singletonOneOne ι) 1 f :=
  HasUniformDerivBounds.mono 1 2 _ hf le_rfl (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simpa using hw i⟩

theorem hasUniformDerivBounds_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] (K : Set A)
    (hK : IsCompact K) (F : A → ℝ) (hF : ∀ y ∈ K, IsSmoothNear F y) {g : ι → ℝ × ℝ → A} (hg : HasUniformDerivBounds 2 (singletonOneOne ι) 1 g)
    (hm : ∀ i, g i (1, 1) ∈ K) : HasUniformDerivBounds 2 (singletonOneOne ι) 1 fun i x => F (g i x) :=
  ((uniformDerivBoundsClosedUnderComp_holds (B := ℝ) 2 (singletonOneOne ι) 1).2.1 K F g g hK hF hg
    (fun i x hx => by rw [mem_singleton_iff.1 hx]; exact hm i)).1

theorem hasUniformDerivBounds_comp_sub_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] (K : Set A)
    (hK : IsCompact K) (F : A → ℝ) (hF : ∀ y ∈ K, IsSmoothNear F y) {w : ι → ℝ} {g g' : ι → ℝ × ℝ → A}
    (hg : HasUniformDerivBounds 2 (singletonOneOne ι) 1 g) (hm : ∀ i, g i (1, 1) ∈ K) (hg' : HasUniformDerivBounds 2 (singletonOneOne ι) 1 g') (hm' : ∀ i, g' i (1, 1) ∈ K)
    (hd : HasUniformDerivBounds 2 (singletonOneOne ι) w fun i x => g i x - g' i x) : HasUniformDerivBounds 2 (singletonOneOne ι) w fun i x => F (g i x) - F (g' i x) :=
  ((uniformDerivBoundsClosedUnderComp_holds (B := ℝ) 2 (singletonOneOne ι) w).2.1 K F g g' hK hF hg
    (fun i x hx => by rw [mem_singleton_iff.1 hx]; exact hm i)).2 hg'
    (fun i x hx => by rw [mem_singleton_iff.1 hx]; exact hm' i) hd

theorem isSmoothNear_smoothStep (y : ℝ) : IsSmoothNear smoothStep y := isSmoothNear_of_contDiff Real.smoothTransition.contDiff y

def profileBoundedPart (y : ℝ × ℝ × ℝ) : ℝ :=
  regularizedLogSincProfile y.1 + regularizedLogSincProfile y.2.1 - 2 * regularizedLogSincProfile y.2.2 + logSincProfile (1 - (y.1 + y.2.1 - y.2.2)) - logSincProfile (1 - y.2.2)
def parameterBox : Set (ℝ × ℝ × ℝ) := Icc 0 (3 / 5) ×ˢ Icc 0 (1 / 10) ×ˢ Icc 0 (1 / 10)

theorem isSmoothNear_profileBoundedPart [hP : Fact ProfileFunctionProperties] : ∀ y ∈ parameterBox, IsSmoothNear profileBoundedPart y := by
  rintro y ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  have P := hP.out
  refine isSmoothNear_sub (isSmoothNear_add (isSmoothNear_sub (isSmoothNear_add ?_ ?_) (isSmoothNear_mul (isSmoothNear_of_contDiff contDiff_const _) ?_)) ?_) ?_
  · exact isSmoothNear_comp (F := regularizedLogSincProfile) (P.regularizedProfile_isSmoothNear _ ⟨by linarith, by linarith⟩) (isSmoothNear_of_contDiff (by fun_prop) _)
  · exact isSmoothNear_comp (F := regularizedLogSincProfile) (P.regularizedProfile_isSmoothNear _ ⟨by linarith, by linarith⟩) (isSmoothNear_of_contDiff (by fun_prop) _)
  · exact isSmoothNear_comp (F := regularizedLogSincProfile) (P.regularizedProfile_isSmoothNear _ ⟨by linarith, by linarith⟩) (isSmoothNear_of_contDiff (by fun_prop) _)
  · exact isSmoothNear_comp (F := logSincProfile) (P.profile_isSmoothNear _ ⟨by linarith, by linarith⟩) (isSmoothNear_of_contDiff (by fun_prop) _)
  · exact isSmoothNear_comp (F := logSincProfile) (P.profile_isSmoothNear _ ⟨by linarith, by linarith⟩) (isSmoothNear_of_contDiff (by fun_prop) _)

theorem hasUniformDerivBounds_profileBoundedPart_comp [hP : Fact ProfileFunctionProperties] {w : ι → ℝ} {y : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hw : ∀ i, w i ≤ 1)
    (hy : HasUniformDerivBounds 2 (singletonOneOne ι) w y) (hm : ∀ i, y i (1, 1) ∈ parameterBox) : HasUniformDerivBounds 2 (singletonOneOne ι) w fun i x => profileBoundedPart (y i x) := by
  have h0 : profileBoundedPart 0 = 0 := by simp [profileBoundedPart, hP.out.profile_one_and_regularized_zero.2]
  have := hasUniformDerivBounds_comp_sub_comp parameterBox (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) profileBoundedPart isSmoothNear_profileBoundedPart (g' := fun _ _ => 0)
    (hasUniformDerivBounds_one_of_le_one hy hw) hm (HasUniformDerivBounds.const _ _ _ (fun _ => 0) ⟨0, by simp⟩ (by simp))
    (fun _ => ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩) (w := w) (by simpa using hy)
  simpa [h0] using this

def scaledProfileArgs (α β β' γ e : ℝ) (t : ℝ × ℝ) : ℝ × ℝ × ℝ := (α * t.1 * e, (β + β' * (t.2 - 1)) * e, γ * e)

theorem hasUniformDerivBounds_affine_snd {w β β' : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∀ i, |β i| ≤ 2 * w i) (h2 : ∀ i, |β' i| ≤ 2 * w i) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i t => β i + β' i * (t.2 - 1) :=
  (hasUniformDerivBounds_const_of_abs_le 2 h1 hw).add (hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_const_of_abs_le 2 h2 hw) (hasUniformDerivBounds_fun_const_of_isSmoothNear (g := fun t => t.2 - 1) (isSmoothNear_of_contDiff (by fun_prop) _)))

def ProfileParameterBounds (w α β β' γ : ℝ) : Prop := 0 ≤ w ∧ w ≤ 1 ∧ (0 ≤ α ∧ α ≤ 3 / 5 ∧ α ≤ 2 * w) ∧ (0 ≤ β ∧ β ≤ 1 / 10 ∧ β ≤ 2 * w) ∧
  (0 ≤ β' ∧ β' ≤ 2 * w) ∧ 0 ≤ γ ∧ γ ≤ β

theorem hasUniformDerivBounds_profileBoundedPart_scaledProfileArgs [Fact ProfileFunctionProperties] {w α β β' γ : ι → ℝ} {e : ι → ℝ × ℝ → ℝ} (h : ∀ i, ProfileParameterBounds (w i) (α i) (β i) (β' i) (γ i))
    (he : HasUniformDerivBounds 2 (singletonOneOne ι) 1 e) (he1 : ∀ i, e i (1, 1) = 1) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i t => profileBoundedPart (scaledProfileArgs (α i) (β i) (β' i) (γ i) (e i t) t) := by
  have hw := fun i => (h i).1
  refine hasUniformDerivBounds_profileBoundedPart_comp (fun i => (h i).2.1) (HasUniformDerivBounds.prodMk (hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_const_of_abs_le 2 (fun i => ?_) hw)
    (hasUniformDerivBounds_fun_const_of_isSmoothNear (g := fun t => t.1) (isSmoothNear_of_contDiff (by fun_prop) _))) he) (HasUniformDerivBounds.prodMk (hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_affine_snd hw (fun i => ?_) fun i => ?_) he)
    (hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_const_of_abs_le 2 (fun i => ?_) hw) he))) fun i => ?_
  all_goals obtain ⟨h1, h2, ⟨h3, h4, h5⟩, ⟨h6, h7, h8⟩, ⟨h9, h10⟩, h11, h12⟩ := h i
  · rwa [abs_of_nonneg h3]
  · rwa [abs_of_nonneg h6]
  · rwa [abs_of_nonneg h9]
  · rw [abs_of_nonneg h11]; linarith
  · simp only [scaledProfileArgs, parameterBox, he1, mul_one, sub_self, mul_zero, add_zero, mem_prod, mem_Icc]
    exact ⟨⟨h3, h4⟩, ⟨h6, h7⟩, h11, by linarith⟩

theorem hasUniformDerivBounds_smoothStep_interpolation {w c : ι → ℝ} {f g : ι → ℝ × ℝ → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 3) (hf : HasUniformDerivBounds 2 (singletonOneOne ι) w f)
    (hg : HasUniformDerivBounds 2 (singletonOneOne ι) w g) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i t => (1 - smoothStep (c i * t.1 - 1)) * f i t + smoothStep (c i * t.1 - 1) * g i t := by
  have h1 : HasUniformDerivBounds 2 (singletonOneOne ι) 1 fun _ _ => (1 : ℝ) := hasUniformDerivBounds_fun_const_of_isSmoothNear (isSmoothNear_of_contDiff contDiff_const _)
  have hχ : HasUniformDerivBounds 2 (singletonOneOne ι) 1 fun i t => smoothStep (c i * t.1 - 1) :=
    hasUniformDerivBounds_comp (Icc (-1) 2) isCompact_Icc smoothStep (fun y _ => isSmoothNear_smoothStep y)
      ((hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_const_of_abs_le 3 (fun i => by simpa [abs_of_nonneg (hc i).1] using (hc i).2) (by simp))
        (hasUniformDerivBounds_fun_const_of_isSmoothNear (g := fun t => t.1) (isSmoothNear_of_contDiff (by fun_prop) _))).sub h1)
      fun i => ⟨by simpa using (hc i).1, by have := (hc i).2; simp; linarith⟩
  exact (hasUniformDerivBounds_mul_of_one_left (h1.sub hχ) hf).add (hasUniformDerivBounds_mul_of_one_left hχ hg)

theorem isSmoothNear_log_fst : IsSmoothNear (fun t : ℝ × ℝ => Real.log t.1) (1, 1) := by
  have : ∀ᶠ t : ℝ × ℝ in 𝓝 (1, 1), t.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne (by simp)
  filter_upwards [this] with t ht using contDiffAt_fst.log ht

theorem isSmoothNear_log_snd : IsSmoothNear (fun t : ℝ × ℝ => Real.log t.2) (1, 1) := by
  have : ∀ᶠ t : ℝ × ℝ in 𝓝 (1, 1), t.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne (by simp)
  filter_upwards [this] with t ht using contDiffAt_snd.log ht

def widthRatio (y l d : ℝ) (t : ℝ × ℝ) : ℝ := Real.exp (-y * (smoothStep (d - l⁻¹ * Real.log t.2) - smoothStep d))

theorem hasUniformDerivBounds_widthRatio {y l d : ι → ℝ} (h : ∀ i, 1 ≤ l i ∧ |y i| ≤ 6 * l i ∧ 0 ≤ d i ∧ d i ≤ 2) :
    HasUniformDerivBounds 2 (singletonOneOne ι) 1 fun i => widthRatio (y i) (l i) (d i) := by
  have hl : ∀ i, 0 < l i := fun i => by linarith [(h i).1]
  have h1 : HasUniformDerivBounds 2 (singletonOneOne ι) (fun i => (l i)⁻¹) fun i t => (l i)⁻¹ * Real.log t.2 :=
    hasUniformDerivBounds_mul_of_one_right (hasUniformDerivBounds_const_of_abs_le 1 (fun i => by simp [abs_of_pos (hl i)]) fun i => (inv_pos.2 (hl i)).le) (hasUniformDerivBounds_fun_const_of_isSmoothNear isSmoothNear_log_snd)
  have hd : HasUniformDerivBounds 2 (singletonOneOne ι) 1 fun i _ => d i :=
    hasUniformDerivBounds_const_of_abs_le 2 (fun i => by simpa [abs_of_nonneg (h i).2.2.1] using (h i).2.2.2) (by simp)
  have h2 := hasUniformDerivBounds_comp_sub_comp (Icc 0 2) isCompact_Icc smoothStep (fun y _ => isSmoothNear_smoothStep y)
    (hd.sub (hasUniformDerivBounds_one_of_le_one h1 fun i => inv_le_one_of_one_le₀ (h i).1)) (fun i => by simpa using (h i).2.2) hd
    (fun i => (h i).2.2) (w := fun i => (l i)⁻¹) (by simpa using h1.smul fun _ => -1)
  have h3 := HasUniformDerivBounds.mono 1 2 _ (h2.smul fun i => -y i) le_rfl (fun _ => subset_rfl) ⟨6, by norm_num, fun i _ => by
    rw [abs_neg, ← div_eq_mul_inv, div_le_iff₀ (hl i)]; simpa using (h i).2.1⟩
  exact (uniformDerivBoundsSpecialFunctions_holds 2 (singletonOneOne ι) 1 1 one_pos).2.1 _ h3

end MonopoleEquations.ProfileSecondDerivLowerBound
