import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ComplexSecondDerivLowerBound
open MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

def complexPairLinearEquiv : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose
theorem coe_complexPairLinearEquiv : (complexPairLinearEquiv : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.1
theorem coe_complexPairLinearEquiv_symm : (complexPairLinearEquiv.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.2
theorem complexPairLinearEquiv_apply (z : ℂ × ℂ) : complexPairLinearEquiv z = complexPairToRealFourSpace z := congrFun coe_complexPairLinearEquiv z
theorem complexPairLinearEquiv_symm_apply (v : RealFourSpace) : complexPairLinearEquiv.symm v = realFourSpaceToComplexPair v := congrFun coe_complexPairLinearEquiv_symm v
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rw [← complexPairLinearEquiv_apply, ← complexPairLinearEquiv_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by rw [← coe_complexPairLinearEquiv_symm]; exact complexPairLinearEquiv.symm.continuous

theorem eventually_comp_realFourSpaceToComplexPair {P : ComplexTwoSpace → Prop} {p : ComplexTwoSpace} (h : ∀ᶠ z in 𝓝 p, P z) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), P (realFourSpaceToComplexPair y) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace p); rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this; exact this.eventually h

theorem contDiffAt_comp_realFourSpaceToComplexPair {g : ComplexTwoSpace → ℝ} {y : RealFourSpace} (h : ContDiffAt ℝ ∞ g (realFourSpaceToComplexPair y)) : ContDiffAt ℝ ∞ (g ∘ realFourSpaceToComplexPair) y := by
  rw [← coe_complexPairLinearEquiv_symm]; rw [← complexPairLinearEquiv_symm_apply] at h; exact h.comp y complexPairLinearEquiv.symm.contDiff.contDiffAt

theorem isSmoothNear_comp_realFourSpaceToComplexPair {g : ComplexTwoSpace → ℝ} {p : ComplexTwoSpace} (h : IsSmoothNear g p) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) := by
  have h' := eventually_comp_realFourSpaceToComplexPair (P := fun w => ContDiffAt ℝ ∞ g w) h
  filter_upwards [h'] with x hx; exact contDiffAt_comp_realFourSpaceToComplexPair hx
end

theorem isSmoothNear_comp {g : RealFourSpace → ℝ} {χ : ℝ → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g x) (hχ : IsSmoothNear χ (g x)) :
    IsSmoothNear (χ ∘ g) x := by
  have h0 : ContDiffAt ℝ ∞ g x := hg.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ χ (g y) := h0.continuousAt.tendsto.eventually hχ
  filter_upwards [hg, h1] with y hy hy1; exact hy1.comp y hy

theorem isSmoothNear_add {f g : RealFourSpace → ℝ} {x : RealFourSpace} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.add h2

theorem isSmoothNear_const (a : ℝ) (x : RealFourSpace) : IsSmoothNear (fun _ : RealFourSpace => a) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

section
variable [Fact ComplexSecondDerivCalculus]

theorem complexSecondDeriv_const_zero (x : RealFourSpace) : complexSecondDeriv (fun _ : RealFourSpace => (0 : ℝ)) x = 0 := by
  have := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear 0 0 x
  simpa using this

theorem complexSecondDeriv_sum {ι : Type} (s : Finset ι) (f : ι → RealFourSpace → ℝ) (x : RealFourSpace) (h : ∀ i, IsSmoothNear (f i) x) :
    IsSmoothNear (fun y => ∑ i ∈ s, f i y) x ∧ complexSecondDeriv (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, complexSecondDeriv (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨isSmoothNear_const 0 x, complexSecondDeriv_const_zero x⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨isSmoothNear_add (h a) ih.1, by rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub (h a) ih.1).1, ih.2]⟩

theorem inner_complexSymmProduct_self_nonneg (α : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : 0 ≤ ⟪complexSymmProduct α α v, v⟫ := by
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply]
  apply div_nonneg _ (by norm_num)
  nlinarith [mul_self_nonneg (α v), mul_self_nonneg (α (complexStructure v))]
end

def logProfileTerm (A : ℝ) (s : ℝ) : ℝ := -2 * Real.log ((A + s) / A)

theorem hasDerivAt_logProfileTerm {A s : ℝ} (hA : 0 < A) (hs : 0 < A + s) : HasDerivAt (logProfileTerm A) (-2 / (A + s)) s := by
  have h1 : HasDerivAt (fun s => (A + s) / A) (1 / A) s := ((hasDerivAt_id s).const_add A).div_const A
  have h2 := (h1.log (by positivity)).const_mul (-2)
  have e : -2 / (A + s) = -2 * (1 / A / ((A + s) / A)) := by
    rw [div_div_div_cancel_right₀ hA.ne']; ring
  rw [e]; exact h2

theorem deriv_logProfileTerm_eventuallyEq {A s : ℝ} (hA : 0 < A) (hs : 0 < A + s) :
    deriv (logProfileTerm A) =ᶠ[𝓝 s] fun s => -2 / (A + s) := by
  have : ∀ᶠ s' in 𝓝 s, 0 < A + s' :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [this] with s' hs' using (hasDerivAt_logProfileTerm hA hs').deriv

theorem deriv_logProfileTerm {A s : ℝ} (hA : 0 < A) (hs : 0 < A + s) : deriv (logProfileTerm A) s = -2 / (A + s) :=
  (hasDerivAt_logProfileTerm hA hs).deriv

theorem deriv_deriv_logProfileTerm {A s : ℝ} (hA : 0 < A) (hs : 0 < A + s) : deriv (deriv (logProfileTerm A)) s = 2 / (A + s) ^ 2 := by
  rw [(deriv_logProfileTerm_eventuallyEq hA hs).deriv_eq]
  have h1 : HasDerivAt (fun s => A + s) 1 s := (hasDerivAt_id s).const_add A
  have h2 : HasDerivAt (fun s => -2 * (A + s)⁻¹) (-2 * (-1 / (A + s) ^ 2)) s :=
    (h1.inv hs.ne').const_mul (-2)
  have : (fun s => -2 / (A + s)) = fun s => -2 * (A + s)⁻¹ := by funext s; ring
  rw [this, h2.deriv]; ring

theorem isSmoothNear_logProfileTerm {A s : ℝ} (hA : 0 < A) (hs : 0 < A + s) : IsSmoothNear (logProfileTerm A) s := by
  have : ∀ᶠ s' in 𝓝 s, 0 < A + s' :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [this] with s' hs'
  unfold logProfileTerm
  exact contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).div_const A |>.log (by positivity))

theorem selfInteractionTerm_zero (A l : ℝ) : selfInteractionTerm A 0 l = logProfileTerm A l := by simp [selfInteractionTerm, logProfileTerm]
theorem farPotential_zero (c : ConstantChoice) (u : ComplexTwoSpace) : c.farPotential 0 u = 0 := by simp [ConstantChoice.farPotential, farInteractionTerm]
theorem potential_zero_add_overlapCorrection (c : ConstantChoice) (u : ComplexTwoSpace) : c.potential 0 u + c.overlapCorrection u = logVolumeDensity u + ∑ D, logProfileTerm c.lengthOffset (c.depth D u) := by
  simp only [ConstantChoice.potential, selfInteractionTerm_zero, farPotential_zero]
  ring

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties]

theorem inner_complexSecondDeriv_potential_add_overlapCorrection (c : ConstantChoice) (hA : 0 < c.lengthOffset) (u : ComplexTwoSpace) (hu : u ∈ genericLocus)
    (hlam : ∀ D, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u) :
    IsSmoothNear ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∧ ∀ v,
      ⟪complexSecondDeriv ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ = ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ +
        ∑ D, (-2 / (c.lengthOffset + c.depth D u) * ⟪complexSecondDeriv (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ +
          2 / (c.lengthOffset + c.depth D u) ^ 2 *
            ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫) := by
  set f : TubeFace → RealFourSpace → ℝ := fun D => logProfileTerm c.lengthOffset ∘ (c.depth D ∘ realFourSpaceToComplexPair) with hfdef
  have hfun : (fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair = fun y => (logVolumeDensity ∘ realFourSpaceToComplexPair) y + ∑ D, f D y := by
    funext y; simp only [Function.comp_apply, potential_zero_add_overlapCorrection, hfdef]
  have hl : ∀ D, IsSmoothNear (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := fun D => isSmoothNear_comp_realFourSpaceToComplexPair (hlam D).1
  have hval : ∀ D, (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) = c.depth D u := fun D => by
    simp only [Function.comp_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hpos : ∀ D, 0 < c.lengthOffset + c.depth D u := fun D => by linarith [(hlam D).2]
  have hχ : ∀ D, IsSmoothNear (logProfileTerm c.lengthOffset) ((c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) := fun D => by
    rw [hval]; exact isSmoothNear_logProfileTerm hA (hpos D)
  have hf : ∀ D, IsSmoothNear (f D) (complexPairToRealFourSpace u) := fun D => isSmoothNear_comp (hl D) (hχ D)
  have hsig := ((Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth.2 u hu)
  have hu0 : IsSmoothNear (logVolumeDensity ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := isSmoothNear_comp_realFourSpaceToComplexPair hsig.2.1
  have hs := complexSecondDeriv_sum Finset.univ f (complexPairToRealFourSpace u) hf
  have hadd := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub hu0 hs.1
  have e1 : complexSecondDeriv (fun y => (logVolumeDensity ∘ realFourSpaceToComplexPair) y + ∑ D, f D y) (complexPairToRealFourSpace u) =
      complexSecondDeriv (logVolumeDensity ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) + ∑ D, complexSecondDeriv (f D) (complexPairToRealFourSpace u) := by
    rw [← hs.2]; exact hadd.1
  rw [hfun]
  refine ⟨isSmoothNear_add hu0 hs.1, fun v => ?_⟩
  rw [e1, hsig.2.2.1, ContinuousLinearMap.add_apply, inner_add_left, ContinuousLinearMap.sum_apply,
    sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun D _ => ?_
  have hc := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_comp (hl D) (hχ D)
  rw [show f D = logProfileTerm c.lengthOffset ∘ (c.depth D ∘ realFourSpaceToComplexPair) from rfl, hc, hval, deriv_logProfileTerm hA (hpos D),
    deriv_deriv_logProfileTerm hA (hpos D), ContinuousLinearMap.add_apply, inner_add_left, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_left]

theorem lowerQuadraticForm_le_inner_complexSecondDeriv (c : ConstantChoice) (C1 : ℝ) (_hC1 : 0 ≤ C1) (hA1 : 1 ≤ c.lengthOffset) (hA : 128 * C1 ≤ c.lengthOffset)
    (hlam : ∀ D, ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u)
    (hC : ∀ E, ∀ u ∈ genericLocus, ∀ v, |⟪complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ C1 * ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫) :
    ∀ u ∈ genericLocus, ∀ v, c.lowerQuadraticForm u v ≤ ⟪complexSecondDeriv ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ ∧
      (v ≠ 0 → 0 < c.lowerQuadraticForm u v) := by
  intro u hu v
  have hA0 : 0 < c.lengthOffset := by linarith
  obtain ⟨_, he⟩ := inner_complexSecondDeriv_potential_add_overlapCorrection c hA0 u hu (fun D => hlam D u hu)
  have hH := ((Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth.2 u hu).2.2.2
  set a := ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ with ha_def
  have ha : 0 ≤ a := by
    by_cases hv : v = 0
    · rw [ha_def, hv]; simp
    · exact le_of_lt (hH.1.2 v hv)
  have key : ∀ D, ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ /
      (c.lengthOffset + c.depth D u) ^ 2 - a / 64 ≤ -2 / (c.lengthOffset + c.depth D u) * ⟪complexSecondDeriv (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ +
        2 / (c.lengthOffset + c.depth D u) ^ 2 *
          ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ := by
    intro D
    set m := ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫
    set l := ⟪complexSecondDeriv (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫
    set t := c.lengthOffset + c.depth D u with ht
    have hm : 0 ≤ m := inner_complexSymmProduct_self_nonneg _ _
    have hl : l ≤ C1 * a := le_trans (le_abs_self l) (hC D u hu v)
    have htA : c.lengthOffset ≤ t := by linarith [(hlam D u hu).2]
    have ht0 : 0 < t := by linarith
    have h1 : 2 / t * l ≤ a / 64 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ ht0 (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hA ha, mul_le_mul_of_nonneg_right htA ha]
    have h2 : m / t ^ 2 ≤ 2 / t ^ 2 * m := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
    have h3 : -2 / t * l = -(2 / t * l) := by ring
    linarith
  have hsum := Finset.sum_le_sum (fun D (_ : D ∈ Finset.univ) => key D)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, show Fintype.card TubeFace = 8 from rfl,
    nsmul_eq_mul] at hsum
  have hnn : 0 ≤ ∑ D, ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ /
      (c.lengthOffset + c.depth D u) ^ 2 :=
    Finset.sum_nonneg fun D _ => div_nonneg (inner_complexSymmProduct_self_nonneg _ _) (sq_nonneg _)
  unfold ConstantChoice.lowerQuadraticForm
  rw [he, ← ha_def]
  refine ⟨by push_cast at hsum; linarith, fun hv => ?_⟩
  have := hH.1.2 v hv
  rw [← ha_def] at this
  linarith
end

theorem lowerQuadraticFormBound [Fact ComplexSecondDerivDepthLeLogSumSq] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties]
    [Fact OrthogonalComplexStructureFacts] : LowerQuadraticFormBound := by
  have hLL : ComplexSecondDerivDepthLeLogSumSq := Fact.out
  have hLA : TubeDepthProperties := Fact.out
  have hDB : DepthFunctionProperties := Fact.out
  unfold ComplexSecondDerivDepthLeLogSumSq at hLL; unfold TubeDepthProperties at hLA; unfold DepthFunctionProperties at hDB
  unfold LowerQuadraticFormBound; rw [eventually_constantChoiceFilter_iff]
  have h1 := eventually_constantChoiceFilter_iff.1 (hLA.and hDB)
  filter_upwards [hLL, h1] with k hk hk'
  filter_upwards [hk, hk'] with s1 hs1 hs1'
  obtain ⟨C1, hC1, hC⟩ := hs1
  filter_upwards [hs1', eventually_ge_atTop (128 * C1)] with A hA hA'
  filter_upwards [hA] with r hr
  filter_upwards [hr] with S2 hS2
  filter_upwards [hS2] with r1 hr1
  filter_upwards [hr1] with s3 hs3
  obtain ⟨hL, hD⟩ := hs3
  exact lowerQuadraticForm_le_inner_complexSecondDeriv _ C1 hC1 hD.2.2.1 hA' (fun D u hu => ⟨((hL D).1 u hu).1, ((hL D).1 u hu).2.1⟩)
    (hC _ rfl rfl)

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties]

theorem complexSecondDeriv_potential_mem_posDefComplexLinearOperators (c : ConstantChoice) (hA : 0 < c.lengthOffset) (hlam : ∀ D, ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u)
    (hPQ : ∀ u ∈ genericLocus, ∀ v, c.lowerQuadraticForm u v ≤ ⟪complexSecondDeriv ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ ∧
      (v ≠ 0 → 0 < c.lowerQuadraticForm u v))
    (hF : ∀ D, ∀ u ∈ genericLocus, c.terminalDepth ≤ c.depth D u → (∀ j, c.depth (neighborFace D j) u ≤ c.depthBound) →
      ∀ v, |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ c.lowerQuadraticForm u v / 2)
    (hCo : ∀ D j, ∀ u ∈ genericLocus, c.terminalDepth ≤ c.depth D u → c.depthBound < c.depth (neighborFace D j) u →
      ∀ v, |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ c.lowerQuadraticForm u v / 2)
    (hPS : ∀ u ∈ genericLocus, IsSmoothNear c.overlapCorrection u ∧ ((∀ D, c.depth D u < c.terminalDepth) → c.overlapCorrection =ᶠ[𝓝 u] fun _ => 0)) :
    ∀ u ∈ genericLocus, complexSecondDeriv (c.potential 0 ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators := by
  intro u hu
  have hP := (inner_complexSecondDeriv_potential_add_overlapCorrection c hA u hu (fun D => hlam D u hu)).1
  have hH : IsSmoothNear (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := isSmoothNear_comp_realFourSpaceToComplexPair (hPS u hu).1
  have hfun : c.potential 0 ∘ realFourSpaceToComplexPair = fun y => ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) y - (c.overlapCorrection ∘ realFourSpaceToComplexPair) y := by
    funext y; simp only [Function.comp_apply]; ring
  have hsm : IsSmoothNear (c.potential 0 ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := by
    rw [hfun]; filter_upwards [hP, hH] with y h1 h2; exact h1.sub h2
  have e : complexSecondDeriv (c.potential 0 ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) =
      complexSecondDeriv ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) - complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := by
    rw [hfun]; exact ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub hP hH).2
  have hb : ∀ v, v ≠ 0 → |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ c.lowerQuadraticForm u v / 2 := by
    intro v hv
    by_cases h0 : ∀ D, c.depth D u < c.terminalDepth
    · have hev : c.overlapCorrection ∘ realFourSpaceToComplexPair =ᶠ[𝓝 (complexPairToRealFourSpace u)] fun _ => 0 :=
        eventually_comp_realFourSpaceToComplexPair (P := fun z => c.overlapCorrection z = 0) ((hPS u hu).2 h0)
      rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq hev).self_of_nhds, complexSecondDeriv_const_zero]
      simp only [ContinuousLinearMap.zero_apply, inner_zero_left, abs_zero]
      linarith [(hPQ u hu v).2 hv]
    · push_neg at h0
      obtain ⟨D, hD⟩ := h0
      by_cases h1 : ∀ j, c.depth (neighborFace D j) u ≤ c.depthBound
      · exact hF D u hu hD h1 v
      · push_neg at h1
        obtain ⟨j, hj⟩ := h1
        exact hCo D j u hu hD hj v
  have hh := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear hsm
  refine ⟨⟨hh.1, fun v hv => ?_⟩, hh.2⟩
  rw [e, ContinuousLinearMap.sub_apply, inner_sub_left]
  have h1 := (hPQ u hu v).1
  have h2 := (hPQ u hu v).2 hv
  have h3 := (abs_le.1 (hb v hv)).2
  linarith
end

theorem potentialZeroPosDef_of_properties [Fact ComplexSecondDerivDepthLeLogSumSq] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties]
    [Fact OrthogonalComplexStructureFacts] [Fact OverlapCorrectionBoundShallowNeighbors] [Fact OverlapCorrectionBoundDeepNeighbor] [Fact PotentialsSmooth] : PotentialZeroPosDef := by
  have hPQ : LowerQuadraticFormBound := lowerQuadraticFormBound
  have hLA : TubeDepthProperties := Fact.out
  have hDB : DepthFunctionProperties := Fact.out
  have hF : OverlapCorrectionBoundShallowNeighbors := Fact.out
  have hC : OverlapCorrectionBoundDeepNeighbor := Fact.out
  have hPS : PotentialsSmooth := Fact.out
  unfold LowerQuadraticFormBound at hPQ; unfold TubeDepthProperties at hLA; unfold DepthFunctionProperties at hDB; unfold OverlapCorrectionBoundShallowNeighbors at hF
  unfold OverlapCorrectionBoundDeepNeighbor at hC; unfold PotentialsSmooth at hPS; unfold PotentialZeroPosDef
  filter_upwards [hPQ, hLA, hDB, hF, hC, hPS] with c h1 h2 h3 h4 h5 h6
  exact complexSecondDeriv_potential_mem_posDefComplexLinearOperators c (by linarith [h3.2.2.1]) (fun D u hu => ⟨((h2 D).1 u hu).1, ((h2 D).1 u hu).2.1⟩) h1 h4 h5
    h6.1

end MonopoleEquations.ComplexSecondDerivLowerBound

namespace MonopoleEquations.BubbleGluing

theorem potentialZeroPosDef [Fact ComplexSecondDerivDepthLeLogSumSq] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties]
    [Fact OrthogonalComplexStructureFacts] [Fact OverlapCorrectionBoundShallowNeighbors] [Fact OverlapCorrectionBoundDeepNeighbor] [Fact PotentialsSmooth] : PotentialZeroPosDef := MonopoleEquations.ComplexSecondDerivLowerBound.potentialZeroPosDef_of_properties

instance instFactPotentialZeroPosDef
    [Fact ComplexSecondDerivDepthLeLogSumSq] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties]
    [Fact OrthogonalComplexStructureFacts] [Fact OverlapCorrectionBoundShallowNeighbors] [Fact OverlapCorrectionBoundDeepNeighbor] [Fact PotentialsSmooth] : Fact PotentialZeroPosDef := ⟨potentialZeroPosDef⟩

end MonopoleEquations.BubbleGluing
