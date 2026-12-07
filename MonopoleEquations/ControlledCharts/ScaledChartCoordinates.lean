import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

def complexPairEquiv : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose
theorem coe_complexPairEquiv : (complexPairEquiv : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.1
theorem coe_complexPairEquiv_symm : (complexPairEquiv.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.2
theorem complexPairEquiv_apply (z : ℂ × ℂ) : complexPairEquiv z = complexPairToRealFourSpace z := congrFun coe_complexPairEquiv z
theorem complexPairEquiv_symm_apply (v : RealFourSpace) : complexPairEquiv.symm v = realFourSpaceToComplexPair v := congrFun coe_complexPairEquiv_symm v
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rw [← complexPairEquiv_apply, ← complexPairEquiv_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  rw [← complexPairEquiv_apply, ← complexPairEquiv_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
theorem continuous_complexPairToRealFourSpace : Continuous complexPairToRealFourSpace := by rw [← coe_complexPairEquiv]; exact complexPairEquiv.continuous

theorem realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : realFourSpaceToComplexPair (complexStructure v) = Complex.I • realFourSpaceToComplexPair v := by
  conv_lhs => rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair v]
  rw [(Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace]

def secondComplexCoord : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ) ∘L (complexPairEquiv.symm : RealFourSpace →L[ℝ] ℂ × ℂ)
theorem secondComplexCoord_apply (x : RealFourSpace) : secondComplexCoord x = (realFourSpaceToComplexPair x).2 := by
  simp [secondComplexCoord, complexPairEquiv_symm_apply]

end

theorem realFourSpaceToComplexPair_fst (x : RealFourSpace) : (realFourSpaceToComplexPair x).1 = ⟨x 0, x 1⟩ := rfl
theorem realFourSpaceToComplexPair_snd (x : RealFourSpace) : (realFourSpaceToComplexPair x).2 = ⟨x 2, x 3⟩ := rfl

theorem sq_norm_eq_sq_norm_fst_add_sq_norm_snd (x : RealFourSpace) : ‖x‖ ^ 2 = ‖(realFourSpaceToComplexPair x).1‖ ^ 2 + ‖(realFourSpaceToComplexPair x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four, realFourSpaceToComplexPair_fst, realFourSpaceToComplexPair_snd,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq_abs]; ring

theorem norm_fst_realFourSpaceToComplexPair_le (x : RealFourSpace) : ‖(realFourSpaceToComplexPair x).1‖ ≤ ‖x‖ := by
  have := sq_norm_eq_sq_norm_fst_add_sq_norm_snd x
  nlinarith [norm_nonneg (realFourSpaceToComplexPair x).1, norm_nonneg x, sq_nonneg ‖(realFourSpaceToComplexPair x).2‖]
theorem norm_snd_realFourSpaceToComplexPair_le (x : RealFourSpace) : ‖(realFourSpaceToComplexPair x).2‖ ≤ ‖x‖ := by
  have := sq_norm_eq_sq_norm_fst_add_sq_norm_snd x
  nlinarith [norm_nonneg (realFourSpaceToComplexPair x).2, norm_nonneg x, sq_nonneg ‖(realFourSpaceToComplexPair x).1‖]
theorem abs_apply_zero_le_norm (x : RealFourSpace) : |x 0| ≤ ‖x‖ := by
  have h1 := norm_fst_realFourSpaceToComplexPair_le x
  have : |x 0| ≤ ‖(realFourSpaceToComplexPair x).1‖ := by rw [realFourSpaceToComplexPair_fst]; exact Complex.abs_re_le_norm ⟨x 0, x 1⟩
  linarith

theorem sq_apply_zero_add_sq_complexStructure_apply_zero [Fact OrthogonalComplexStructureFacts] (v : RealFourSpace) : v 0 ^ 2 + (complexStructure v) 0 ^ 2 = ‖(realFourSpaceToComplexPair v).1‖ ^ 2 := by
  have h := congrArg (fun z : ℂ × ℂ => z.1.re) (realFourSpaceToComplexPair_complexStructure v)
  simp only [realFourSpaceToComplexPair_fst, Prod.smul_fst, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h
  rw [realFourSpaceToComplexPair_fst, Complex.sq_norm, Complex.normSq_mk, h]; ring

theorem isSmoothNear_comp {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] {f : A → B} {g : B → D} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g (f x)) : IsSmoothNear (g ∘ f) x := by
  have hc : ContinuousAt f x := hf.self_of_nhds.continuousAt
  have h2 := hf.eventually_nhds
  filter_upwards [h2, hc.tendsto.eventually hg] with y hy hgy
  exact hgy.comp y hy.self_of_nhds

theorem isSmoothNear_of_contDiff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} (hf : ContDiff ℝ ∞ f) (x : A) : IsSmoothNear f x :=
  Filter.Eventually.of_forall fun y => hf.contDiffAt

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

def scaledSecondCoordProjection (β : ℝ) : RealFourSpace →L[ℝ] RealFourSpace :=
  (complexPairEquiv : ℂ × ℂ →L[ℝ] RealFourSpace) ∘L ((ContinuousLinearMap.inr ℝ ℂ ℂ) ∘L (β • secondComplexCoord))
theorem scaledSecondCoordProjection_apply (β : ℝ) (v : RealFourSpace) : scaledSecondCoordProjection β v = complexPairToRealFourSpace (0, (β : ℂ) * (realFourSpaceToComplexPair v).2) := by
  simp only [scaledSecondCoordProjection, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.inr_apply, secondComplexCoord_apply, ContinuousLinearEquiv.coe_coe, complexPairEquiv_apply,
    Complex.real_smul]
theorem scaledSecondCoordProjection_complexStructure (β : ℝ) (v : RealFourSpace) : scaledSecondCoordProjection β (complexStructure v) = complexStructure (scaledSecondCoordProjection β v) := by
  rw [scaledSecondCoordProjection_apply, scaledSecondCoordProjection_apply, (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexStructure]
  congr 1; ext <;> simp <;> ring

theorem inner_complexSecondDeriv_comp_secondCoord (h : ℂ → ℝ) (w0 : ℂ) (β : ℝ) (x v : RealFourSpace) (hh : IsSmoothNear h (w0 + β * (realFourSpaceToComplexPair x).2)) :
    ⟪complexSecondDeriv (fun y => h (w0 + β * (realFourSpaceToComplexPair y).2)) x v, v⟫ =
      Laplacian.laplacian h (w0 + β * (realFourSpaceToComplexPair x).2) / 2 * (β ^ 2 * ‖(realFourSpaceToComplexPair v).2‖ ^ 2) := by
  set φ : RealFourSpace → RealFourSpace := fun y => complexPairToRealFourSpace (0, w0) + scaledSecondCoordProjection β y with hφdef
  have hφ : ∀ y, realFourSpaceToComplexPair (φ y) = (0, w0 + β * (realFourSpaceToComplexPair y).2) := by
    intro y; simp only [hφdef, scaledSecondCoordProjection_apply]
    rw [← complexPairEquiv_apply, ← complexPairEquiv_apply, ← map_add, complexPairEquiv_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]; simp
  have hfun : (fun y => h (w0 + β * (realFourSpaceToComplexPair y).2)) = (fun y => h (realFourSpaceToComplexPair y).2) ∘ φ := by
    funext y; simp [hφ]
  have hd : ∀ y, HasFDerivAt φ (scaledSecondCoordProjection β) y := fun y => (scaledSecondCoordProjection β).hasFDerivAt.const_add _
  have hsmφ : IsSmoothNear φ x := isSmoothNear_of_contDiff (contDiff_const.add (scaledSecondCoordProjection β).contDiff) x
  have hh' : IsSmoothNear h (realFourSpaceToComplexPair (φ x)).2 := by rw [hφ]; exact hh
  have hsmu : IsSmoothNear (fun y => h (realFourSpaceToComplexPair y).2) (φ x) := by
    have : (fun y => h (realFourSpaceToComplexPair y).2) = h ∘ secondComplexCoord := by funext y; simp [secondComplexCoord_apply]
    rw [this]; refine isSmoothNear_comp (isSmoothNear_of_contDiff secondComplexCoord.contDiff _) ?_
    rw [secondComplexCoord_apply]; exact hh'
  have := (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_comp_of_normalizes hsmφ hsmu
    (Filter.Eventually.of_forall fun y => by rw [(hd y).fderiv]; exact Or.inl (scaledSecondCoordProjection_complexStructure β)) v v
  rw [hfun, this, (hd x).fderiv, ((Fact.out : HolomorphicMapCalculus).inner_complexSecondDeriv_coord_eq_traceSecondDeriv (g := h) (x := φ x)).2 hh' (scaledSecondCoordProjection β v), hφ,
    scaledSecondCoordProjection_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  simp only
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

theorem inner_complexSymmProduct_self (α : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : ⟪complexSymmProduct α α v, v⟫ = (α v ^ 2 + α (complexStructure v) ^ 2) / 2 := by
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply]; ring

end

theorem hasUniformDerivBounds_of_fiberwise {ι E A κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [Fintype κ] (f : ι → κ) (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g : ι → E → A)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ d, HasUniformDerivBounds k (fun i : {i // f i = d} => S i) (fun i => w i) (fun i => g i)) : HasUniformDerivBounds k S w g := by
  refine ⟨fun i x hx => (h (f i)).1 ⟨i, rfl⟩ x hx, ?_⟩
  choose C hC0 hC using fun d => (h d).2
  refine ⟨∑ d, C d, Finset.sum_nonneg fun d _ => hC0 d, fun i x hx j hj => ?_⟩
  have := hC (f i) ⟨i, rfl⟩ x hx j hj
  calc _ ≤ C (f i) * w i := this
    _ ≤ (∑ d, C d) * w i := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun d _ => hC0 d) (Finset.mem_univ _)) (hw i)

theorem hasUniformDerivBounds_indexedComp_of_isCompact [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsClosedUnderAlgebra] {ι E A B κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ A] [Fintype κ] (k : ℕ) (S : ι → Set E) (D : ι → κ) (F : κ → A → B)
    (g : ι → E → A) (K : Set A) (hK : IsCompact K) (hF : ∀ d, ∀ y ∈ K, IsSmoothNear (F d) y)
    (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, MapsTo (g i) (S i) K) : HasUniformDerivBounds k S 1 (fun i => F (D i) ∘ g i) := by
  apply hasUniformDerivBounds_of_fiberwise D k S 1 _ (fun _ => zero_le_one)
  intro d
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  have hg' := (@U ι E A A A _ _ _ _ _ _ _ _ k S 1 1).2.2.2.2.1 g (Subtype.val : {i // D i = d} → ι) hg
  have C := @Fact.out UniformDerivBoundsClosedUnderComp _
  have := ((@C {i // D i = d} E A B _ _ _ _ _ _ k (fun i => S i) 1).2.1 K (F d) (fun i => g i)
    (fun i => g i) hK (hF d) hg' (fun i => hm i)).1
  convert this using 1
  all_goals first | rfl | (funext i; rw [i.2])

theorem abs_smoothRamp_sub_le (a a' b : ℝ) : |smoothRamp a b - smoothRamp a' b| ≤ |a| + |a'| + 1 := by
  simp only [smoothRamp, smoothStep]; rw [← mul_sub, abs_mul]
  have s1 := Real.smoothTransition.nonneg (b - a)
  have s2 := Real.smoothTransition.le_one (b - a)
  have s3 := Real.smoothTransition.nonneg (b - a')
  have s4 := Real.smoothTransition.le_one (b - a')
  rcases le_or_gt b (min a a') with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [min_le_left a a']),
      Real.smoothTransition.zero_of_nonpos (by linarith [min_le_right a a'])]
    simp; positivity
  rcases le_or_gt (max a a' + 1) b with h' | h'
  · rw [Real.smoothTransition.one_of_one_le (by linarith [le_max_left a a']),
      Real.smoothTransition.one_of_one_le (by linarith [le_max_right a a'])]
    simp; positivity
  have hb : |b| ≤ |a| + |a'| + 1 := by
    rcases le_total a a' with hl | hl
    · rw [min_eq_left hl] at h; rw [max_eq_right hl] at h'
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a', abs_nonneg a, abs_nonneg a']
    · rw [min_eq_right hl] at h; rw [max_eq_left hl] at h'
      rw [abs_le]; constructor <;> linarith [neg_abs_le a', le_abs_self a, abs_nonneg a, abs_nonneg a']
  have hs : |Real.smoothTransition (b - a) - Real.smoothTransition (b - a')| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |b| * |Real.smoothTransition (b - a) - Real.smoothTransition (b - a')| ≤ |b| * 1 :=
        mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ ≤ _ := by linarith
end MonopoleEquations.ScaledChartPotentialBounds
