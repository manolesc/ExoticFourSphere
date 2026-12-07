import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordThickeningSurjectivity

theorem exists_list_stable_of_finiteDimensional {E α : Type} [AddCommGroup E] [Module ℝ E] (Ok : α → Prop) (R : List α → E → Prop)
    (hfin : ∀ F, (∀ w ∈ F, Ok w) → ∃ C : Submodule ℝ E, FiniteDimensional ℝ C ∧ ∀ e, R F e ↔ e ∈ C)
    (mono : ∀ F w, (∀ w ∈ F, Ok w) → Ok w → ∀ e, R (w :: F) e → R F e) :
    ∃ F, (∀ w ∈ F, Ok w) ∧ ∀ w, Ok w → ∀ e, R F e → R (w :: F) e := by
  classical
  choose! C hC hR using hfin
  have hex : ∃ n, ∃ F, (∀ w ∈ F, Ok w) ∧ Module.finrank ℝ (C F) = n := ⟨_, [], by simp, rfl⟩
  obtain ⟨F, hF, hn⟩ := Nat.find_spec hex
  refine ⟨F, hF, fun w hw e he => ?_⟩
  have hF' : ∀ v ∈ w :: F, Ok v := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [hw, hF v hv]
  have hle : C (w :: F) ≤ C F := fun e he => (hR F hF e).1 (mono F w hF hw e ((hR _ hF' e).2 he))
  have hmin : Nat.find hex ≤ Module.finrank ℝ (C (w :: F)) := Nat.find_min' hex ⟨_, hF', rfl⟩
  have := hC F hF
  have heq : C (w :: F) = C F := Submodule.eq_of_le_of_finrank_le hle (hn ▸ hmin)
  rw [hR _ hF', heq]
  exact (hR F hF e).1 he

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {p q : OrthogonalSum W W'} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)
theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := by simp [orthogonalSumMk]
theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := by simp [orthogonalSumMk]
theorem orthogonalSumMk_zero : (orthogonalSumMk (0 : W) (0 : W')) = 0 := by simp [orthogonalSumMk]
theorem inner_orthogonalSum (p q : OrthogonalSum W W') : ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ := by
  simp [WithLp.prod_inner_apply]
theorem firstOrderOperator_const_zero (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun _ => (0 : W)) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
theorem firstOrderOperator_zero (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (0 : RealFourSpace → W) x = 0 := firstOrderOperator_const_zero e Γ γ x
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem thickeningOfWords_word_castAdd (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) (k : Fin (E.numConstraints + 1)) :
    (thickeningOfWords E m F).word (Fin.castAdd F.length k) = .field := by
  simp [thickeningOfWords]

theorem thickeningOfWords_word_natAdd (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) (j : Fin F.length) :
    (thickeningOfWords E m F).word (Fin.natAdd (E.numConstraints + 1) j) = F.get j := by
  simp [thickeningOfWords]

theorem exists_thickeningOfWords_word_eq_of_mem (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) {w : OperatorWord 𝒜 r s V} (hw : w ∈ F) :
    ∃ i, (thickeningOfWords E m F).word i = w := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hw
  exact ⟨Fin.natAdd _ j, by rw [thickeningOfWords_word_natAdd, hj]⟩

theorem exists_thickeningOfWords_word_eq_of_subset (E : BlockWeightedExtension V) (m : ℝ) (F F' : List (OperatorWord 𝒜 r s V)) (hF : ∀ w ∈ F, w ∈ F') :
    ∀ i : Fin (thickeningOfWords E m F).numWords, ∃ i' : Fin (thickeningOfWords E m F').numWords,
      (thickeningOfWords E m F').word i' = (thickeningOfWords E m F).word i := by
  intro i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · exact ⟨Fin.castAdd _ k, by rw [thickeningOfWords_word_castAdd, thickeningOfWords_word_castAdd]⟩
  · rw [thickeningOfWords_word_natAdd]; exact exists_thickeningOfWords_word_eq_of_mem E m F' (hF _ (List.get_mem F j))

theorem wordCombinationDeriv_zero (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    p.wordCombinationDeriv M c 0 u = 0 := by
  funext a x; simp [ThickeningChoice.wordCombinationDeriv]

theorem wordCombination_single (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (i : Fin p.numWords) :
    p.wordCombination M c (EuclideanSpace.single i (1 : ℝ)) = M.wordValue p.shift c (p.word i) := by
  funext a x
  simp [ThickeningChoice.wordCombination]

theorem wordCombination_reindex (p p' : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hm : p'.shift = p.shift)
    (φ : Fin p.numWords → Fin p'.numWords) (hφ : ∀ i, p'.word (φ i) = p.word i) (γ : StandardInnerSpace p.numWords) :
    p'.wordCombination M c (∑ i, γ i • EuclideanSpace.single (φ i) (1 : ℝ)) = p.wordCombination M c γ := by
  funext a x
  have h : ∀ i, p'.wordCombination M c (EuclideanSpace.single (φ i) (1 : ℝ)) a x = M.wordValue p.shift c (p.word i) a x := fun i => by
    rw [wordCombination_single, hφ, hm]
  simp only [ThickeningChoice.wordCombination] at h ⊢
  simp only [← h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hj : j = φ i <;> simp [hj, Pi.single_apply]

variable [MeasurableSpace X]

theorem orthonormalFrameMetric_integral_zero (G : OrthonormalFrameMetric 𝒜) : G.integral (fun _ _ => (0 : ℝ)) = 0 := by
  simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]

theorem coker_thickeningOfWords_of_subset (M : CompatibleMetric B) (E : BlockWeightedExtension V) (m t : ℝ) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ)
    (F F' : List (OperatorWord 𝒜 r s V)) (hF : ∀ w ∈ F, w ∈ F') (y : 𝒜.LocalFamily (EquationFibre r s V)) (h : 𝒜.LocalFamily V)
    (H : StabilizedConfiguration.IsOrthogonalToRange (p := thickeningOfWords E m F') ⟨t, c, 0, 0⟩ M τ y h) :
    StabilizedConfiguration.IsOrthogonalToRange (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ M τ y h := by
  choose φ hφ using exists_thickeningOfWords_word_eq_of_subset (𝒜 := 𝒜) E m F F' hF
  refine ⟨H.1, H.2.1, fun u hu ξ hξ => ?_⟩
  have := H.2.2 u hu (ξ.1, ∑ i, ξ.2.1 i • EuclideanSpace.single (φ i) (1 : ℝ),
      ∑ i, ξ.2.2 i • EuclideanSpace.single (φ i) (1 : ℝ)) hξ
  convert this using 3
  · funext a x
    simp only [StabilizedConfiguration.linearizedFieldEquations, wordCombinationDeriv_zero]
    rw [wordCombination_reindex (thickeningOfWords E m F) (thickeningOfWords E m F') M c rfl φ hφ ξ.2.2]
    rfl
  · funext a x
    simp only [StabilizedConfiguration.linearizedAdjointEquation, wordCombinationDeriv_zero]
    rw [wordCombination_reindex (thickeningOfWords E m F) (thickeningOfWords E m F') M c rfl φ hφ ξ.2.1]

theorem weightedCurvatureDeriv_zero (M : CompatibleMetric B) (E : BlockWeightedExtension V) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    E.curvatureEquationDeriv M c 0 τ a x = 0 := by
  have h1 : E.blockSqNormsDeriv M c 0 = 0 := by
    funext β
    simp [BlockWeightedExtension.blockSqNormsDeriv, CompatibleMetric.l2Inner, orthonormalFrameMetric_integral_zero]
  have h2 : E.weightDeriv M c 0 = 0 := by simp [BlockWeightedExtension.weightDeriv, h1]
  have h3 : ∀ v : V, P.scaledMomentMap τ 0 v = 0 ∧ P.scaledMomentMap τ v 0 = 0 := fun v => by
    constructor <;> (ext1 b; simp [QuaternionicRepresentation.scaledMomentMap])
  simp [BlockWeightedExtension.curvatureEquationDeriv, h2, h3, codiffSelfDualOperator, firstOrderOperator_const_zero]

theorem equationLinearization_zero_eq (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (t : ℝ) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ)
    (ξ : ThickenedTargetSpace 𝒜 V p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    StabilizedConfiguration.linearizedFieldEquations (p := p) ⟨t, c, 0, 0⟩ M τ 0 ξ a x = orthogonalSumMk (-(p.wordCombination M c ξ.2.2 a x).snd.snd) (-ξ.1 a x) := by
  simp [StabilizedConfiguration.linearizedFieldEquations, wordCombinationDeriv_zero, weightedCurvatureDeriv_zero, QuaternionicRepresentation.chiralOperator, firstOrderOperator_const_zero]

theorem matterLinearization_zero_eq (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (t : ℝ) (c : Configuration 𝒜 r s V)
    (ξ : ThickenedTargetSpace 𝒜 V p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    StabilizedConfiguration.linearizedAdjointEquation (p := p) ⟨t, c, 0, 0⟩ M 0 ξ a x =
      P.chiralOperatorAdjoint (M.frame a) (c.potential a) (ξ.1 a) x - (p.wordCombination M c ξ.2.1 a x).fst := by
  simp [StabilizedConfiguration.linearizedAdjointEquation, wordCombinationDeriv_zero]

variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X]

theorem exists_words_linearizedFieldEquationsSurjective [Fact LinearizationSurjectiveOfCokernelTrivial] [Fact WordValuesSpanSections] [Fact ThickeningSurjectiveOfSubset] [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hX : ConnectedSpace X) (E : BlockWeightedExtension V) (m t : ℝ)
    (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (hE : E.IsAdmissible P) (hm : 0 < m) (hc : M.IsSmoothConfigurationSection c) (hG : M.IsGeneric E.blockProjection c) :
    ∃ F : List (OperatorWord 𝒜 r s V), (∀ w ∈ F, w.IsAdmissible B) ∧ StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ M τ := by
  have hOC := (Fact.out : LinearizationSurjectiveOfCokernelTrivial) r s V X P 𝒜 B M hP
  have hPM := (Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 B M hP E m
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hμ := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hB : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP
  obtain ⟨F, hF, hmin⟩ := exists_list_stable_of_finiteDimensional (E := 𝒜.LocalFamily (EquationFibre r s V) × 𝒜.LocalFamily V) (fun w : OperatorWord 𝒜 r s V => w.IsAdmissible B)
    (fun F e => StabilizedConfiguration.IsOrthogonalToRange (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ M τ e.1 e.2)
    (fun F hF => by
      obtain ⟨C, hC, hR⟩ := (hOC (thickeningOfWords E m F) ⟨t, c, 0, 0⟩ τ (hPM F hm hF).1 hE hc).2
      exact ⟨C, hC, fun e => hR e.1 e.2⟩)
    (fun F w _ _ e he => coker_thickeningOfWords_of_subset M E m t c τ F (w :: F) (fun v hv => List.mem_cons_of_mem _ hv) _ _ he)
  refine ⟨F, hF, (hOC (thickeningOfWords E m F) ⟨t, c, 0, 0⟩ τ (hPM F hm hF).1 hE hc).1 fun y h H => ?_⟩
  have hy := (hD.2.2.2.2.2.2.2.1 y).1 H.1.1
  have hYm : (fun a x => orthogonalSumMk (h a x) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (y a x).fst)) ∈ B.positiveFieldCocycle.smoothSections := by
    refine ⟨(hD.2.2.2.2.1 _).2 ⟨?_, ?_, ?_⟩, fun a x hx => ?_⟩
    · simpa only [orthogonalSumMk_fst] using H.2.1.1
    · have hz0 : B.adjointCocycle.IsSmoothSection (fun _ _ => (0 : InfinitesimalGaugeAlgebra r s)) := ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_zero
      simpa only [orthogonalSumMk_fst, orthogonalSumMk_snd] using hz0
    · simpa only [orthogonalSumMk_snd] using hy.1
    · simp [H.1.2 a x hx, H.2.1.2 a x hx, orthogonalSumMk_zero]
  have hY := (Fact.out : WordValuesSpanSections) r s V X P 𝒜 B M hP hX m c E.numBlocks E.blockProjection hm hc hE.blocks hG _ hYm fun w hw => by
    have H' := hmin w hw (y, h) H
    obtain ⟨i, hi⟩ := exists_thickeningOfWords_word_eq_of_mem E m (w :: F) (List.mem_cons_self (a := w))
    have hv := (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B M hP m c hm hc).1 w hw).1
    have hv' := (hD.2.2.2.2.1 _).1 hv.1
    have h0 := H'.2.2 0 (Submodule.zero_mem _) (0, EuclideanSpace.single i 1, EuclideanSpace.single i 1)
      (Submodule.zero_mem _)
    have c1 := (((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmooth_inner hB.positiveActionCocycle_isOrthogonalCocycle H.2.1.1 hv'.1).1
    have c2 := (((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualCocycle B.adjointCocycle) B.positiveActionCocycle).isSmooth_inner (hB.selfDualCocycle_isOrthogonalCocycle hB.adjointCocycle_isOrthogonalCocycle) hy.1 hv'.2.2).1
    have e := hμ.integral_add c1 c2
    have e1 := hμ.integral_const_mul (-1) fun a x => ⟪h a x, (M.wordValue m c w a x).fst⟫
    have e2 := hμ.integral_const_mul (-1) fun a x => ⟪(y a x).fst, (M.wordValue m c w a x).snd.snd⟫
    have hZ : ∀ a x, P.chiralOperatorAdjoint (M.frame a) (c.potential a) (0 : RealFourSpace → V) x = 0 := fun a x => by
      simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_zero, neg_zero]
    have hm' : (thickeningOfWords E m (w :: F)).shift = m := rfl
    simp only [CompatibleMetric.l2Inner, equationLinearization_zero_eq, matterLinearization_zero_eq, wordCombination_single, hi, hZ, hm', inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd,
      Pi.zero_apply, neg_zero, inner_zero_right, inner_zero_left, add_zero, zero_add, zero_sub,
      inner_neg_right] at h0 ⊢
    simp only [neg_mul, one_mul] at e1 e2
    rw [e]
    linarith
  have hh : h = 0 := by
    funext a x
    have := congrArg (fun u => (u a x).fst) hY
    simpa [orthogonalSumMk_fst] using this
  have hy1 : ∀ a x, (y a x).fst = 0 := fun a x => by
    have := congrArg (fun u => (u a x).snd.snd) hY
    simpa [orthogonalSumMk_snd] using this
  refine ⟨?_, hh⟩
  have hη : (fun a x => (y a x).snd) ∈ B.negativeActionCocycle.smoothSections := ⟨hy.2, fun a x hx => by simp [H.1.2 a x hx]⟩
  have h0 := H.2.2 0 (Submodule.zero_mem _) (fun a x => (y a x).snd, 0, 0) hη
  have c1 := (((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.negativeActionCocycle B.positiveActionCocycle).isSmooth_inner hB.negativeActionCocycle_isOrthogonalCocycle hy.2 hy.2).1
  have e1 := hμ.integral_const_mul (-1) fun a x => ⟪(y a x).snd, (y a x).snd⟫
  simp only [CompatibleMetric.l2Inner, equationLinearization_zero_eq, hh, inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, hy1,
      Pi.zero_apply, inner_zero_left, add_zero, zero_add, orthonormalFrameMetric_integral_zero, inner_neg_right] at h0
  simp only [neg_mul, one_mul] at e1
  have h0' : M.frameGeometry.integral (fun a x => -⟪(y a x).snd, (y a x).snd⟫) = 0 := by
    rw [← h0]; congr 1; funext a x; simp
  have hz := hμ.eq_zero_of_integral_nonpos c1 (fun a x _ => real_inner_self_nonneg) (by linarith)
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact orthogonalSum_ext (by simpa using hy1 a x) (by simpa using hz a x hx)
  · exact H.1.2 a x hx

theorem exists_words_isBlockwiseSurjective [Fact WordValuesSpanSections] [Fact ExistsResolventOnSections] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale] [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hX : ConnectedSpace X)
    (E : BlockWeightedExtension V) (m : ℝ) (c : Configuration 𝒜 r s V) (hE : E.IsAdmissible P) (hm : 0 < m) (hc : M.IsSmoothConfigurationSection c)
    (hG : M.IsGeneric E.blockProjection c) :
    ∃ F : List (OperatorWord 𝒜 r s V), (∀ w ∈ F, w.IsAdmissible B) ∧ (thickeningOfWords E m F).IsBlockwiseSurjective M c := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hμ := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hB : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP
  obtain ⟨Dp, Dm, T, hops, -, -, hGr⟩ := (Fact.out : ExistsResolventOnSections) r s V X P 𝒜 B M hP 1 c.potential one_pos hc.1.isConnection
  obtain ⟨σ, hσc, hσl⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hD.1).1 M.frameGeometry
  obtain ⟨σ', hσc', hσl'⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (DeformationTargetFiber r s V) B.negativeFieldCocycle hD.2.1).1 M.frameGeometry
  obtain ⟨hg, hg', hell, -⟩ := hGr σ σ' hσc hσc' hσl hσl'
  have hfd := ((Fact.out : EllipticRangeKernelDecomposition) _ σ _ σ' Dp Dm hg hg' hell).2.1
  have hv : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections := fun w hw =>
    (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B M hP m c hm hc).1 w hw).1
  obtain ⟨F, hF, hmin⟩ := exists_list_stable_of_finiteDimensional (E := B.positiveFieldCocycle.smoothSections) (fun w : OperatorWord 𝒜 r s V => w.IsAdmissible B)
    (fun F u => Dp u = 0 ∧ ∀ v : B.positiveFieldCocycle.smoothSections, (∃ w ∈ F, v.1 = M.wordValue m c w) → σ.innerForm 0 v u = 0)
    (fun F hF => by
      refine ⟨LinearMap.ker Dp ⊓ ⨅ v ∈ {v : B.positiveFieldCocycle.smoothSections | ∃ w ∈ F, v.1 = M.wordValue m c w},
        LinearMap.ker (σ.innerForm 0 v), Submodule.finiteDimensional_of_le inf_le_left, fun u => ?_⟩
      simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_setOf_eq])
    (fun F w _ _ e he => ⟨he.1, fun v ⟨w', hw', h⟩ => he.2 v ⟨w', List.mem_cons_of_mem _ hw', h⟩⟩)
  refine ⟨F, hF, fun u hu hDu horth => ?_⟩
  have hip : ∀ v : B.positiveFieldCocycle.smoothSections, σ.innerForm 0 v ⟨u, hu⟩ = M.l2Inner u v.1 := fun v => by
    rw [σ.inner_symm, hσl]; rfl
  have hR : Dp ⟨u, hu⟩ = 0 ∧ ∀ v : B.positiveFieldCocycle.smoothSections, (∃ w ∈ F, v.1 = M.wordValue m c w) → σ.innerForm 0 v ⟨u, hu⟩ = 0 := by
    constructor
    · ext1
      funext a x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · exact (hops.deformation_eqOn ⟨u, hu⟩ a hx).trans (hDu a x hx)
      · exact (Dp ⟨u, hu⟩).2.2 a x hx
    · rintro v ⟨w, hw, hvw⟩
      obtain ⟨i, hi⟩ := exists_thickeningOfWords_word_eq_of_mem E m F hw
      obtain ⟨h1, h2⟩ := horth i
      rw [hi] at h1 h2
      change M.frameGeometry.integral (fun a x => ⟪(u a x).fst, (M.wordValue m c w a x).fst⟫) = 0 at h1
      change M.frameGeometry.integral (fun a x => ⟪(u a x).snd, (M.wordValue m c w a x).snd⟫) = 0 at h2
      have hw' := hv w (hF w hw)
      have c1 := (((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmooth_inner hB.positiveActionCocycle_isOrthogonalCocycle ((hD.2.2.2.2.1 _).1 hu.1).1
        ((hD.2.2.2.2.1 _).1 hw'.1).1).1
      have c2 := (((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveFieldCocycle B.positiveActionCocycle).isSmooth_inner hD.1 hu.1 hw'.1).1
      have e := hμ.integral_sub c2 c1
      rw [h1, sub_zero] at e
      rw [hip, hvw, CompatibleMetric.l2Inner, ← e, ← h2]
      simp only [inner_orthogonalSum (W := V), add_sub_cancel_left]
  refine (Fact.out : WordValuesSpanSections) r s V X P 𝒜 B M hP hX m c E.numBlocks E.blockProjection hm hc hE.blocks hG u hu fun w hw => ?_
  have := (hmin w hw _ hR).2 ⟨_, hv w hw⟩ ⟨w, List.mem_cons_self, rfl⟩
  rwa [hip] at this

end WordThickeningSurjectivity
open WordThickeningSurjectivity

theorem exists_surjective_thickening [Fact LinearizationSurjectiveOfCokernelTrivial] [Fact WordValuesSpanSections] [Fact ThickeningSurjectiveOfSubset] [Fact ExistsResolventOnSections] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale]
    [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : ExistsFiniteSurjectiveThickening := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hX E m t c τ hE hm hc hG
  obtain ⟨F₁, h₁, H₁⟩ := exists_words_isBlockwiseSurjective M hP hX E m c hE hm hc hG
  obtain ⟨F₂, h₂, H₂⟩ := exists_words_linearizedFieldEquationsSurjective M hP hX E m t c τ hE hm hc hG
  have hPM := (Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 B M hP E m
  have h : ∀ w ∈ F₁ ++ F₂, w.IsAdmissible B := fun w hw => (List.mem_append.1 hw).elim (h₁ w) (h₂ w)
  exact ⟨F₁ ++ F₂, h,
    ((hPM F₁ hm h₁).2.2 _ h (fun w hw => List.mem_append_left _ hw) t c τ hE hc).1 H₁,
    ((hPM F₂ hm h₂).2.2 _ h (fun w hw => List.mem_append_right _ hw) t c τ hE hc).2 H₂⟩

instance instFactExistsFiniteChoice
    [Fact LinearizationSurjectiveOfCokernelTrivial] [Fact WordValuesSpanSections] [Fact ThickeningSurjectiveOfSubset] [Fact ExistsResolventOnSections] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale]
    [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : Fact ExistsFiniteSurjectiveThickening :=
  ⟨exists_surjective_thickening⟩

end MonopoleEquations
