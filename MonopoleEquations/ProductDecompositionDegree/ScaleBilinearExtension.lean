import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations
namespace ScaleBilinearExtension

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem continuousLinearMap_ext_of_denseRange {A : Type} {f : A → E} (hf : DenseRange f) (p q : E →L[ℝ] F)
    (h : ∀ a, p (f a) = q (f a)) : p = q :=
  DFunLike.coe_injective (hf.equalizer p.continuous q.continuous (funext h))

theorem continuousBilinearMap_ext_of_denseRange {A B : Type} {f : A → E} {g : B → F} (hf : DenseRange f) (hg : DenseRange g)
    (p q : E →L[ℝ] F →L[ℝ] G) (h : ∀ a b, p (f a) (g b) = q (f a) (g b)) : p = q := by
  have h1 : ∀ b, p.flip (g b) = q.flip (g b) := fun b =>
    continuousLinearMap_ext_of_denseRange hf _ _ (fun a => by simp [h])
  have h2 : p.flip = q.flip := continuousLinearMap_ext_of_denseRange hg _ _ h1
  rw [← p.flip_flip, h2, q.flip_flip]
end

def innerBilinear (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ

theorem innerBilinear_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    innerBilinear H x y = ⟪x, y⟫ := rfl

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem isBoundedLinear_of_le [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hkj : k ≤ j) (h : σ.IsBoundedLinear σ' k k P) : σ.IsBoundedLinear σ' j k P := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨-, -, -, -, hm, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  refine ⟨max C 0, fun u => ?_⟩
  calc σ'.levelNorm k (P u) ≤ C * σ.levelNorm k u := hC u
    _ ≤ max C 0 * σ.levelNorm k u := mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _)
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_left (hm u hkj) (le_max_right _ _)

def scaledBaseInner (σ τ : InnerProductScale S) (j k : ℕ) (c : ℝ) : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel k →L[ℝ] ℝ :=
  c • (innerBilinear (τ.CompletedLevel 0)).bilinearComp (σ.continuousExtension τ j 0 LinearMap.id) (σ.continuousExtension τ k 0 LinearMap.id)

theorem scaledBaseInner_apply (σ τ : InnerProductScale S) (j k : ℕ) (c : ℝ) (x : σ.CompletedLevel j) (y : σ.CompletedLevel k) :
    scaledBaseInner σ τ j k c x y = c * ⟪σ.continuousExtension τ j 0 LinearMap.id x, σ.continuousExtension τ k 0 LinearMap.id y⟫ := rfl

theorem continuousExtension_id_toCompletedLevel [Fact ContinuousExtensionProperties] {σ τ : InnerProductScale S} (hst : σ.IsEquivalent τ) (j : ℕ) (u : S) :
    σ.continuousExtension τ j 0 LinearMap.id (σ.toCompletedLevel j u) = τ.toCompletedLevel 0 u := by
  obtain ⟨-, -, -, -, -, -, -, hev, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S τ j 0
  exact hev LinearMap.id (isBoundedLinear_of_le (Nat.zero_le j) (hst 0).1) u

theorem scaledBaseInner_toCompletedLevel [Fact ContinuousExtensionProperties] {σ τ : InnerProductScale S} (hst : σ.IsEquivalent τ) (j k : ℕ) (c : ℝ) (u v : S) :
    scaledBaseInner σ τ j k c (σ.toCompletedLevel j u) (σ.toCompletedLevel k v) = c * τ.innerForm 0 u v := by
  obtain ⟨-, hip, -⟩ := (Fact.out : ContinuousExtensionProperties) S τ S τ 0 0
  rw [scaledBaseInner_apply, continuousExtension_id_toCompletedLevel hst, continuousExtension_id_toCompletedLevel hst, hip]

theorem continuousExtension_id_injective [Fact ContinuousExtensionProperties] [Fact InclusionProperties] {σ τ : InnerProductScale S} (hst : σ.IsEquivalent τ) (hinj : σ.HasInjectiveInclusion)
    (j : ℕ) : Function.Injective (σ.continuousExtension τ j 0 LinearMap.id) := by
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j j
  obtain ⟨-, -, -, -, -, hincl, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j 0
  obtain ⟨-, -, -, -, -, -, -, hev, -⟩ := (Fact.out : ContinuousExtensionProperties) S τ S σ 0 0
  have hF : ∀ u, τ.continuousExtension σ 0 0 LinearMap.id (τ.toCompletedLevel 0 u) = σ.toCompletedLevel 0 u := fun u =>
    hev LinearMap.id (hst 0).2 u
  have hc : (τ.continuousExtension σ 0 0 LinearMap.id) ∘L (σ.continuousExtension τ j 0 LinearMap.id) = σ.inclusion j 0 :=
    continuousLinearMap_ext_of_denseRange hd ((τ.continuousExtension σ 0 0 LinearMap.id) ∘L (σ.continuousExtension τ j 0 LinearMap.id)) (σ.inclusion j 0) (fun u => by
      rw [ContinuousLinearMap.comp_apply, continuousExtension_id_toCompletedLevel hst, hF, ((hincl (Nat.zero_le j)).1 u)])
  intro x y hxy
  apply ((Fact.out : InclusionProperties) S σ).1 hinj j 0 (Nat.zero_le j)
  rw [← hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hxy]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem extendsScaledL2Inner_scaledBaseInner [Fact ContinuousExtensionProperties] (G : OrthonormalFrameMetric 𝒜) {σ τ : InnerProductScale κ.smoothSections} (hst : σ.IsEquivalent τ) (hL2 : ZerothInnerEqIntegral G τ)
    (j k : ℕ) (c : ℝ) : ExtendsScaledL2Inner G σ j k c (scaledBaseInner σ τ j k c) := by
  intro u v
  rw [scaledBaseInner_toCompletedLevel hst, hL2]

theorem exists_extendsScaledL2Inner_and_symm_pos [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ExistsCoordinateScale] [Fact CoordinateScaleCompactInjective] (hκ : κ.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (G : OrthonormalFrameMetric 𝒜) (j k : ℕ) :
    (∀ c, ∃ p, ExtendsScaledL2Inner G σ j k c p) ∧
    ∀ p, ExtendsScaledL2Inner G σ j j 1 p → (∀ x y, p x y = p y x) ∧ ∀ x, x ≠ 0 → 0 < p x x := by
  obtain ⟨hG, hEq⟩ := (Fact.out : ExistsCoordinateScale) X 𝒜 W κ hκ
  obtain ⟨τ, hτ, hL2⟩ := hG G
  have hst := hEq σ τ hσ hτ
  refine ⟨fun c => ⟨scaledBaseInner σ τ j k c, extendsScaledL2Inner_scaledBaseInner G hst hL2 j k c⟩, fun p hp => ?_⟩
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) _ σ _ σ j j
  have hpe : p = scaledBaseInner σ τ j j 1 :=
    continuousBilinearMap_ext_of_denseRange hd hd _ _ (fun u v => by rw [hp u v, extendsScaledL2Inner_scaledBaseInner G hst hL2 j j 1 u v])
  subst hpe
  have hinj := continuousExtension_id_injective hst ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 W κ hκ σ hσ).2 j
  refine ⟨fun x y => by rw [scaledBaseInner_apply, scaledBaseInner_apply, real_inner_comm], fun x hx => ?_⟩
  rw [scaledBaseInner_apply, one_mul, real_inner_self_eq_norm_sq]
  refine pow_pos (norm_pos_iff.2 fun h => hx (hinj ?_)) 2
  rw [h, map_zero]

theorem exists_extension_of_fibreMap [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact CoordinateScaleDifferentialBounds] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (L : W →L[ℝ] W')
    (hL : κ.IsConstantBundleMap κ' L) (j k : ℕ) (hkj : k ≤ j) : ∃ T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k, ExtendsFibreMap σ σ' j k L T := by
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ W' κ' hκ'
  obtain ⟨P, hP⟩ := h4 L hL
  have hD : IsZerothOrderDiffOp P := ⟨fun _ _ => L, fun _ => contDiffOn_const, fun u a x hx => hP u a x hx⟩
  have hB : σ.IsBoundedLinear σ' k k P := ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' P k).2.1 hD
  have hB' := isBoundedLinear_of_le hkj hB
  obtain ⟨-, -, -, -, -, -, -, hev, -⟩ := (Fact.out : ContinuousExtensionProperties) _ σ _ σ' j k
  refine ⟨σ.continuousExtension σ' j k P, fun u => ⟨P u, ?_, hev P hB' u⟩⟩
  intro a x hx
  exact hP u a x hx

theorem eq_of_extendsLocalOperator [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (j k : ℕ) (f : 𝒜.LocalFamily W → 𝒜.LocalFamily W') (T T' : σ.CompletedLevel j → σ'.CompletedLevel k) (hT : Continuous T)
    (hT' : Continuous T') (hl : ExtendsLocalOperator σ σ' j k f T) (hl' : ExtendsLocalOperator σ σ' j k f T') : T = T' := by
  obtain ⟨h1, -⟩ := (Fact.out : LocalOperatorsExist) X 𝒜 W' κ' hκ' W' κ' hκ'
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) _ σ _ σ j j
  refine hd.equalizer hT hT' (funext fun u => ?_)
  obtain ⟨v, hv, e⟩ := hl u
  obtain ⟨v', hv', e'⟩ := hl' u
  have hvv : v = v' := h1 v v' (by intro a x hx; exact (hv a hx).trans (hv' a hx).symm)
  simp only [Function.comp_apply]
  rw [e, e', hvv]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

def modelBilinearExtension (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (σ'' : InnerProductScale κ''.smoothSections)
    (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7 :=
  (ContinuousLinearMap.compL ℝ (σ'.CompletedLevel (7 + 1)) (σ''.CompletedLevel (7 + 1)) (σ''.CompletedLevel 7) (σ''.inclusion (7 + 1) 7)) ∘L
    σ.bilinearExtension σ' σ'' (7 + 1) (7 + 1) (7 + 1) Q

theorem modelBilinearExtension_apply (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (σ'' : InnerProductScale κ''.smoothSections)
    (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (x : σ.CompletedLevel (7 + 1)) :
    modelBilinearExtension σ σ' σ'' Q x = σ''.inclusion (7 + 1) 7 ∘L σ.bilinearExtension σ' σ'' (7 + 1) (7 + 1) (7 + 1) Q x := rfl

theorem modelBilinearExtension_flip_apply (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (σ'' : InnerProductScale κ''.smoothSections)
    (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (y : σ'.CompletedLevel (7 + 1)) :
    (modelBilinearExtension σ σ' σ'' Q).flip y = σ''.inclusion (7 + 1) 7 ∘L (σ.bilinearExtension σ' σ'' (7 + 1) (7 + 1) (7 + 1) Q).flip y := by
  ext x; rfl

theorem modelBilinearExtension_toCompletedLevel [Fact ContinuousExtensionProperties] {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections}
    {Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections} (hQ : σ.IsBoundedBilinear σ' σ'' (7 + 1) (7 + 1) (7 + 1) Q)
    (u : κ.smoothSections) (u' : κ'.smoothSections) : modelBilinearExtension σ σ' σ'' Q (σ.toCompletedLevel (7 + 1) u) (σ'.toCompletedLevel (7 + 1) u') = σ''.toCompletedLevel 7 (Q u u') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hc⟩ := (Fact.out : ContinuousExtensionProperties) _ σ _ σ' (7 + 1) (7 + 1)
  obtain ⟨-, h2, -⟩ := hc _ σ'' (7 + 1)
  obtain ⟨-, -, -, -, -, hincl, -⟩ := (Fact.out : ContinuousExtensionProperties) _ σ'' _ σ'' (7 + 1) 7
  rw [modelBilinearExtension_apply, ContinuousLinearMap.comp_apply, h2 Q hQ, (hincl (by norm_num)).1]

theorem exists_bilinearExtension_and_compact [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleBilinearBounds]
    [Fact LocalOperatorsExist] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (hσ'' : IsEquivalentToCoordinateNorm σ'')
    (β : W →L[ℝ] W' →L[ℝ] W'')
    (hβ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ' a b x w) = κ'' a b x (β v w)) :
    (∃ T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7,
      ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) fun x y => T x y) ∧
    ∀ T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7,
      ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) (fun x y => T x y) →
        (∀ x, IsFiniteRankLimit (T x)) ∧ ∀ y, IsFiniteRankLimit (T.flip y) := by
  obtain ⟨-, -, -, -, h5⟩ := (Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ W' κ' hκ'
  obtain ⟨Q, hQ⟩ := h5 W'' κ'' hκ'' β hβ
  have hB0 : IsPointwiseBilinear Q := ⟨fun _ _ => β, fun _ => contDiffOn_const, hQ⟩
  have hB : σ.IsBoundedBilinear σ' σ'' (7 + 1) (7 + 1) (7 + 1) Q :=
    ((Fact.out : CoordinateScaleBilinearBounds) X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' hσ hσ' hσ'' Q hB0
      (7 + 1) (7 + 1) (by norm_num) le_rfl).1
  have hT0 : ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w)
      (fun x y => modelBilinearExtension σ σ' σ'' Q x y) := fun u u' =>
    ⟨Q u u', fun a x hx => hQ u u' a x hx, modelBilinearExtension_toCompletedLevel hB u u'⟩
  refine ⟨⟨modelBilinearExtension σ σ' σ'' Q, hT0⟩, fun T hT => ?_⟩
  obtain ⟨h1, -⟩ := (Fact.out : LocalOperatorsExist) X 𝒜 W'' κ'' hκ'' W'' κ'' hκ''
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) _ σ _ σ (7 + 1) (7 + 1)
  obtain ⟨-, -, hd', -⟩ := (Fact.out : ContinuousExtensionProperties) _ σ' _ σ' (7 + 1) (7 + 1)
  have hTe : T = modelBilinearExtension σ σ' σ'' Q := by
    refine continuousBilinearMap_ext_of_denseRange hd hd' _ _ (fun u u' => ?_)
    obtain ⟨v, hv, e⟩ := hT u u'
    have e' : T (σ.toCompletedLevel (7 + 1) u) (σ'.toCompletedLevel (7 + 1) u') = σ''.toCompletedLevel 7 v := e
    rw [e', modelBilinearExtension_toCompletedLevel hB u u']
    congr 1
    refine h1 v (Q u u') ?_
    intro a x hx
    rw [hv a x hx, hQ u u' a x hx]
  subst hTe
  have hI : IsFiniteRankLimit (σ''.inclusion (7 + 1) 7) :=
    ((Fact.out : InclusionProperties) _ σ'').2.1 ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 W'' κ'' hκ'' σ'' hσ'').1
      (7 + 1) 7 (by norm_num)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [modelBilinearExtension_apply]
    exact ((Fact.out : ApproximableIsClosedIdeal) (σ'.CompletedLevel (7 + 1)) (σ''.CompletedLevel (7 + 1)) (σ''.CompletedLevel 7)).2.2.2.2.2.1 _ _ hI
  · rw [modelBilinearExtension_flip_apply]
    exact ((Fact.out : ApproximableIsClosedIdeal) (σ.CompletedLevel (7 + 1)) (σ''.CompletedLevel (7 + 1)) (σ''.CompletedLevel 7)).2.2.2.2.2.1 _ _ hI
end

end ScaleBilinearExtension
open ScaleBilinearExtension

theorem completedSpaceExtensionExists_of_fact [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleCompactInjective]
    [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleBilinearBounds] [Fact LocalOperatorsExist] : CompletedSpaceExtensionExists := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ σ hκ hσ
  refine ⟨fun G j k => exists_extendsScaledL2Inner_and_symm_pos hκ hσ G j k, fun W' _ _ _ κ' σ' hκ' hσ' =>
    ⟨fun L hL j k hkj => exists_extension_of_fibreMap hκ hκ' hσ hσ' L hL j k hkj,
     fun j k f T T' hT hT' hl hl' => eq_of_extendsLocalOperator hκ' j k f T T' hT hT' hl hl',
     fun W'' _ _ _ κ'' σ'' hκ'' hσ'' β hβ => exists_bilinearExtension_and_compact hκ hκ' hκ'' hσ hσ' hσ'' β hβ⟩⟩

instance instFactCompletedSpaceExtensionExists
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleCompactInjective]
    [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleBilinearBounds] [Fact LocalOperatorsExist] : Fact CompletedSpaceExtensionExists := ⟨completedSpaceExtensionExists_of_fact⟩

end MonopoleEquations
