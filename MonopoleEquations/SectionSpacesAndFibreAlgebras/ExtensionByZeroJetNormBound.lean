import MonopoleEquations.SectionSpacesAndFibreAlgebras.SectionExtensionByZero
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionExtensionByZero

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

lemma jetNormSq_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : RealFourSpace → A} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]

lemma jetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A)
    (x : RealFourSpace) : 0 ≤ jetNormSq k f x := by
  unfold jetNormSq; positivity

lemma jetNormSq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (x : RealFourSpace) :
    jetNormSq k (0 : RealFourSpace → A) x = 0 := by
  unfold jetNormSq
  have : (0 : RealFourSpace → A) = fun _ => 0 := rfl
  simp [this]

lemma continuous_jetNormSq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : Continuous (jetNormSq k f) := by
  unfold jetNormSq
  exact continuous_finsetSum _ fun j _ =>
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).pow 2

lemma setIntegral_comp_transition_le (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b))
    (hmap : ∀ a b, Set.MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.overlap b a))
    (hinv : ∀ a b, ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x) {a b : Fin 𝒜.numCharts} {T : Set RealFourSpace}
    (hTc : IsCompact T) (hT : T ⊆ 𝒜.overlap b a) :
    ∃ D, 0 ≤ D ∧ ∀ g : RealFourSpace → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      ∫ x in T, g (𝒜.transition b a x) ≤ D * ∫ y in 𝒜.transition b a '' T, g y := by
  have hT'c : IsCompact (𝒜.transition b a '' T) := hTc.image_of_continuousOn ((hψ b a).continuousOn.mono hT)
  have hT'sub : 𝒜.transition b a '' T ⊆ 𝒜.overlap a b := by
    rintro _ ⟨x, hx, rfl⟩; exact hmap b a (hT hx)
  have himg : 𝒜.transition a b '' (𝒜.transition b a '' T) = T := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id T]
    exact Set.image_congr fun x hx => hinv b a x (hT hx)
  have hcont : ContinuousOn (fun y => |(fderiv ℝ (𝒜.transition a b) y).det|) (𝒜.transition b a '' T) := by
    have h1 := ContinuousLinearMap.continuous_det.comp_continuousOn
      (((hψ a b).continuousOn_fderiv_of_isOpen (isOpen_overlap a b) (by simp)).mono hT'sub)
    exact h1.abs
  obtain ⟨D, hD⟩ := hT'c.exists_bound_of_continuousOn hcont
  refine ⟨max D 0, le_max_right _ _, fun g hg hg0 => ?_⟩
  have hderiv : ∀ y ∈ 𝒜.transition b a '' T,
      HasFDerivWithinAt (𝒜.transition a b) (fderiv ℝ (𝒜.transition a b) y) (𝒜.transition b a '' T) y := fun y hy =>
    (((hψ a b).differentiableOn (by simp)).differentiableAt
      ((isOpen_overlap a b).mem_nhds (hT'sub hy))).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (𝒜.transition a b) (𝒜.transition b a '' T) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hinv b a x (hT hx), hinv b a x' (hT hx')] at h; rw [h]
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume hT'c.measurableSet hderiv
    hinj (fun x => g (𝒜.transition b a x))
  rw [himg] at hcv
  rw [hcv]
  have heq : Set.EqOn (fun y => |(fderiv ℝ (𝒜.transition a b) y).det| • g (𝒜.transition b a (𝒜.transition a b y)))
      (fun y => |(fderiv ℝ (𝒜.transition a b) y).det| * g y) (𝒜.transition b a '' T) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [smul_eq_mul, hinv b a x (hT hx)]
  rw [setIntegral_congr_fun hT'c.measurableSet heq, ← integral_const_mul]
  refine setIntegral_mono_on ((hcont.mul hg.continuousOn).integrableOn_compact hT'c)
    ((continuous_const.mul hg).continuousOn.integrableOn_compact hT'c) hT'c.measurableSet
    fun y hy => ?_
  have := hD y hy
  rw [Real.norm_eq_abs, abs_abs] at this
  exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (hg0 y)

lemma integralJetNormSq_extendByZero_le [T2Space X] [FiniteDimensional ℝ W] (hJ : LocalJetEstimates) (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle)
    (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b))
    (hmap : ∀ a b, Set.MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.overlap b a))
    (hinv : ∀ a b, ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x) {a b : Fin 𝒜.numCharts} {L : Set RealFourSpace}
    (hLc : IsCompact L) (hL : L ⊆ 𝒜.chartTarget a) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget b)
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ L →
      integralJetNormSq K k (κ.extendByZero a f b) ≤ C * integralJetNormSq L k f := by
  have hSc : IsCompact ((𝒜.chart a).symm '' L) :=
    hLc.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hL)
  set T := K ∩ (𝒜.chart b).symm ⁻¹' ((𝒜.chart a).symm '' L) with hTdef
  have hTc : IsCompact T := hK.of_isClosed_subset
    (((𝒜.chart b).continuousOn_symm.mono hKU).preimage_isClosed_of_isClosed hK.isClosed
      hSc.isClosed) Set.inter_subset_left
  have hTov : ∀ x ∈ T, x ∈ 𝒜.overlap b a ∧ 𝒜.transition b a x ∈ L := fun x hx =>
    (mem_overlap_and_transition_mem_iff hL (hKU hx.1)).2 hx.2
  have hT : T ⊆ 𝒜.overlap b a := fun x hx => (hTov x hx).1
  have hTL : 𝒜.transition b a '' T ⊆ L := by rintro _ ⟨x, hx, rfl⟩; exact (hTov x hx).2
  obtain ⟨C1, hC1⟩ := (hJ W W W T (𝒜.overlap b a) k hTc (isOpen_overlap b a) hT).1 (κ b a) (hκ.contDiffOn b a)
  obtain ⟨C2, hC2⟩ := (hJ W W W T (𝒜.overlap b a) k hTc (isOpen_overlap b a) hT).2.2.2.1 (𝒜.transition b a)
    Set.univ isOpen_univ (hψ b a) (Set.mapsTo_univ _ _)
  obtain ⟨D, hD0, hD⟩ := setIntegral_comp_transition_le hψ hmap hinv hTc hT
  set C := max C1 0 * max C2 0 with hCdef
  have hC0 : 0 ≤ C := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨C * D, mul_nonneg hC0 hD0, fun f hfs hf => ?_⟩
  have hj : Continuous (jetNormSq k f) := continuous_jetNormSq hfs k
  set h := fun x => jetNormSq k f (𝒜.transition b a x) with hhdef
  have hhT : ContinuousOn h T := hj.comp_continuousOn ((hψ b a).continuousOn.mono hT)
  have hint : Integrable (fun x => C * T.indicator h x) :=
    ((integrable_indicator_iff hTc.measurableSet).2 (hhT.integrableOn_compact hTc)).const_mul C
  have hpt : ∀ x ∈ K, jetNormSq k (κ.extendByZero a f b) x ≤ C * T.indicator h x := by
    intro x hxK
    by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT, jetNormSq_congr (extendByZero_eventuallyEq_of_mem_overlap κ a b f (hT hxT)) k]
      have e1 := hC1 (f ∘ 𝒜.transition b a) (hfs.comp_contDiffOn (hψ b a)) x hxT
      have e2 := hC2 f hfs.contDiffOn x hxT
      calc jetNormSq k (fun y => κ b a y (f (𝒜.transition b a y))) x ≤ C1 * jetNormSq k (f ∘ 𝒜.transition b a) x := e1
        _ ≤ max C1 0 * jetNormSq k (f ∘ 𝒜.transition b a) x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormSq_nonneg _ _ _)
        _ ≤ max C1 0 * (max C2 0 * h x) := mul_le_mul_of_nonneg_left
          (e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormSq_nonneg _ _ _)))
          (le_max_right _ _)
        _ = C * h x := by rw [hCdef]; ring
    · rw [Set.indicator_of_notMem hxT, mul_zero]
      have hS : (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' L := fun hm => hxT ⟨hxK, hm⟩
      rw [jetNormSq_congr (extendByZero_eventuallyEq_zero κ hLc hL hf (hKU hxK) hS) k, jetNormSq_zero]
  unfold integralJetNormSq
  calc ∫ x in K, jetNormSq k (κ.extendByZero a f b) x ≤ ∫ x in K, C * T.indicator h x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg _ _ _)
          hint.integrableOn ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hpt))
    _ ≤ ∫ x, C * T.indicator h x := setIntegral_le_integral hint
        (Eventually.of_forall fun x => mul_nonneg hC0
          (Set.indicator_nonneg (fun y _ => jetNormSq_nonneg _ _ _) x))
    _ = C * ∫ x in T, h x := by rw [integral_const_mul, integral_indicator hTc.measurableSet]
    _ ≤ C * (D * ∫ y in 𝒜.transition b a '' T, jetNormSq k f y) :=
        mul_le_mul_of_nonneg_left (hD _ hj (jetNormSq_nonneg k f)) hC0
    _ ≤ C * (D * ∫ y in L, jetNormSq k f y) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hj.continuousOn.integrableOn_compact hLc)
          (Eventually.of_forall fun y => jetNormSq_nonneg _ _ _) hTL.eventuallyLE) hD0) hC0
    _ = C * D * ∫ y in L, jetNormSq k f y := by ring

end SectionExtensionByZero
end MonopoleEquations
