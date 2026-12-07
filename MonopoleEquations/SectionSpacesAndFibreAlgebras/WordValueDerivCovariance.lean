import MonopoleEquations.SectionSpacesAndFibreAlgebras.WordValueDerivFormula
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace WordValueDeriv

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}

theorem orthogonalSumMk_add_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (a b : W) (c d : W') :
    orthogonalSumMk a c + orthogonalSumMk b d = orthogonalSumMk (a + b) (c + d) := rfl

theorem smul_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W]
    [InnerProductSpace ℝ W'] (τ : ℝ) (a : W) (c : W') : τ • orthogonalSumMk a c = orthogonalSumMk (τ • a) (τ • c) := rfl

theorem wordValue_deriv_fst_eq (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (hMet : HasSmoothOperations) (hG : DeformationOperatorGlobalProperties) (hV : WordValuesAreSections) (hGr : ShiftedInverseCharacterization)
    (hD : ExistsDeformationOperators) (hCo : ExistsCoordinateScale) (hO : SourcesAreSmoothSections) (hWL : ExistsWordValueLift) (hMk : LocalOperatorsExist) (hB : CoordinateScaleBilinearBounds) (hDf : CoordinateScaleDifferentialBounds)
    (hP : P.IsQuaternionicUnitary) {m : ℝ} (hm : 0 < m) {σX : InnerProductScale B.configCocycle.smoothSections} {σ : InnerProductScale B.positiveFieldCocycle.smoothSections}
    (cX : IsEquivalentToCoordinateNorm σX) (cσ : IsEquivalentToCoordinateNorm σ) (hi : σ.HasInjectiveInclusion) (hc : σ.IsCompleteAllLevels) (t : ℝ) (u v : B.configCocycle.smoothSections)
    (w : OperatorWord 𝒜 r s V) : w.IsAdmissible B → ∀ F, 𝒟.IsWordValue m w σX σ F → ∀ F', HasDerivAtZeroAtAllLevels σ (fun τ => F t (u + τ • v)) F' →
      F'.1 = (𝒟.metric t).wordValueDeriv m (𝒟.configuration t u.1) v.1 w := by
  have hκ : B.positiveFieldCocycle.IsOrthogonalCocycle := (hD X 𝒜 r s V P hP B 𝒟).1
  obtain ⟨o1, -, -, o4, o5, ⟨Q₁, Q₂, hQ, -⟩, -⟩ := hO r s V X P 𝒜 B (𝒟.metric t) hP
  have hval : ∀ {w : OperatorWord 𝒜 r s V}, w.IsAdmissible B → ∀ {F}, 𝒟.IsWordValue m w σX σ F → ∀ u,
      (F t u).1 = (𝒟.metric t).wordValue m (𝒟.configuration t u.1) w :=
    fun hw _ hF u => coe_eq_wordValue_of_isWordValue hMet hG hV hP hm hw hF t u
  induction w with
  | field =>
    intro hw F hF F' hF'
    have e : (fun τ : ℝ => F t (u + τ • v)) = fun τ : ℝ => F t u + τ • F t v := by
      funext τ
      refine smoothSections_ext fun a x _ => ?_
      show (F t (u + τ • v)).1 a x = (F t u).1 a x + τ • (F t v).1 a x
      rw [hval hw hF, hval hw hF, hval hw hF]
      show orthogonalSumMk ((u.1 a x).snd + τ • (v.1 a x).snd) 0 = orthogonalSumMk (u.1 a x).snd 0 + τ • orthogonalSumMk (v.1 a x).snd 0
      rw [smul_orthogonalSumMk, orthogonalSumMk_add_orthogonalSumMk, smul_zero, add_zero]
    rw [e] at hF'
    rw [HasDerivAtZeroAtAllLevels.unique hE hF' (HasDerivAtZeroAtAllLevels.const_add_smul σ _ _), hval hw hF]
    rfl
  | applyMap o w ih =>
    intro hw F hF F' hF'
    obtain ⟨F₁, h₁⟩ := hWL X 𝒜 r s V P hP B 𝒟 m hm σX σ cX cσ w hw.2
    obtain ⟨D₁, d₁⟩ := exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly hE hI hi hc h₁.lifts t u v
    obtain ⟨-, hs, ⟨L, -, hL, hL', -⟩, -⟩ := o1 o hw.1
    obtain ⟨K, hK, hK'⟩ := exists_isBoundedLinear_of_pointwise hMk hDf hκ L hL (fun u hu => by simpa only [hL'] using hs u hu) cσ
    refine deriv_wordValue_eq_shiftedCompositeOperatorInverse hE hMet hG hV hGr hD hCo hP hm hw (by simp) cX cσ hF t u v hF' (HasDerivAtZeroAtAllLevels.linearMap_apply hE hK d₁)
      (fun τ a x hx => ?_) _ fun a x hx => ?_
    · rw [hK' _ a x hx, hL', hval hw.2 h₁]; rfl
    · rw [hK' _ a x hx, hL', ih hw.2 F₁ h₁ D₁ d₁]
  | momentMap w w' ih ih' =>
    intro hw F hF F' hF'
    obtain ⟨F₁, h₁⟩ := hWL X 𝒜 r s V P hP B 𝒟 m hm σX σ cX cσ w hw.1
    obtain ⟨D₁, d₁⟩ := exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly hE hI hi hc h₁.lifts t u v
    obtain ⟨F₂, h₂⟩ := hWL X 𝒜 r s V P hP B 𝒟 m hm σX σ cX cσ w' hw.2
    obtain ⟨D₂, d₂⟩ := exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly hE hI hi hc h₂.lifts t u v
    obtain ⟨Q, hq, hq'⟩ := exists_isTameBilinear_of_pointwise hMk hB hκ Q₁
      (fun u v hu hv => by simpa only [fun u v => (hQ u v).1] using (o4 u v hu hv).1) cσ
    have hd := HasDerivAtZeroAtAllLevels.bilinear_apply hE hq d₁ d₂
    simp only [zero_smul, add_zero] at hd
    refine deriv_wordValue_eq_shiftedCompositeOperatorInverse hE hMet hG hV hGr hD hCo hP hm hw (by simp) cX cσ hF t u v hF' hd
      (fun τ a x hx => ?_) _ fun a x hx => ?_
    · rw [hq' _ _ a x hx, (hQ _ _).1, hval hw.1 h₁, hval hw.2 h₂]; rfl
    · congr 1
      show _ = (Q D₁ (F₂ t u)).1 a x + (Q (F₁ t u) D₂).1 a x
      rw [hq' _ _ a x hx, hq' _ _ a x hx, (hQ _ _).1, (hQ _ _).1, hval hw.1 h₁, hval hw.2 h₂,
        ih hw.1 F₁ h₁ D₁ d₁, ih' hw.2 F₂ h₂ D₂ d₂, orthogonalSumMk_add_orthogonalSumMk, orthogonalSumMk_add_orthogonalSumMk, add_zero, add_zero]
  | action w w' ih ih' =>
    intro hw F hF F' hF'
    obtain ⟨F₁, h₁⟩ := hWL X 𝒜 r s V P hP B 𝒟 m hm σX σ cX cσ w hw.1
    obtain ⟨D₁, d₁⟩ := exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly hE hI hi hc h₁.lifts t u v
    obtain ⟨F₂, h₂⟩ := hWL X 𝒜 r s V P hP B 𝒟 m hm σX σ cX cσ w' hw.2
    obtain ⟨D₂, d₂⟩ := exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly hE hI hi hc h₂.lifts t u v
    obtain ⟨Q, hq, hq'⟩ := exists_isTameBilinear_of_pointwise hMk hB hκ Q₂
      (fun u v hu hv => by simpa only [fun u v => (hQ u v).2] using (o4 u v hu hv).2) cσ
    have hd := HasDerivAtZeroAtAllLevels.bilinear_apply hE hq d₁ d₂
    simp only [zero_smul, add_zero] at hd
    refine deriv_wordValue_eq_shiftedCompositeOperatorInverse hE hMet hG hV hGr hD hCo hP hm hw (by simp) cX cσ hF t u v hF' hd
      (fun τ a x hx => ?_) _ fun a x hx => ?_
    · rw [hq' _ _ a x hx, (hQ _ _).2, hval hw.1 h₁, hval hw.2 h₂]; rfl
    · congr 1
      show _ = (Q D₁ (F₂ t u)).1 a x + (Q (F₁ t u) D₂).1 a x
      rw [hq' _ _ a x hx, hq' _ _ a x hx, (hQ _ _).2, (hQ _ _).2, hval hw.1 h₁, hval hw.2 h₂,
        ih hw.1 F₁ h₁ D₁ d₁, ih' hw.2 F₂ h₂ D₂ d₂, orthogonalSumMk_add_orthogonalSumMk, add_zero]
  | constant b =>
    intro hw F hF F' hF'
    obtain ⟨c, hc⟩ := (hMk X 𝒜 _ B.positiveFieldCocycle hκ _ B.positiveFieldCocycle hκ).2.1 _ (o5 b)
    refine deriv_wordValue_eq_shiftedCompositeOperatorInverse hE hMet hG hV hGr hD hCo hP hm hw (by simp) cX cσ hF t u v hF' (HasDerivAtZeroAtAllLevels.const σ c)
      (fun τ a x hx => hc a hx) _ fun a x hx => ?_
    exact (zero_sub _).symm

end WordValueDeriv
open WordValueDeriv

theorem wordValueDerivGaugeCovariant [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact HasSmoothOperations] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact ShiftedInverseCharacterization]
    [Fact ExistsDeformationOperators] [Fact ExistsCoordinateScale] [Fact SourcesAreSmoothSections] [Fact ExistsWordValueLift] [Fact LocalOperatorsExist] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds]
    [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact WordValuesNaturalUnderIsomorphism] : WordValueDerivGaugeCovariant := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 m hm σX σ cX cσ w hw F hF t u
  have hκ : B.positiveFieldCocycle.IsOrthogonalCocycle := ((Fact.out : ExistsDeformationOperators) X 𝒜 r s V P hP B 𝒟).1
  have hi := ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 _ B.positiveFieldCocycle hκ σ cσ).2
  have hc := (Fact.out : CoordinateScaleComplete) X 𝒜 _ B.positiveFieldCocycle hκ σ cσ
  have hM : HasSmoothOperations := @Fact.out HasSmoothOperations _
  refine ⟨fun v => ?_, fun g u' hg hA hΦ a x hx => ?_⟩
  · obtain ⟨F', hF'⟩ := exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly Fact.out Fact.out hi hc hF.lifts t u v
    refine ⟨F', hF' 0, fun a x _ => ?_⟩
    rw [wordValue_deriv_fst_eq Fact.out Fact.out hM Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out
      Fact.out Fact.out Fact.out hP hm cX cσ hi hc t u v w hw F hF F' hF']
  · have h := ((Fact.out : WordValuesNaturalUnderIsomorphism) r s V X P 𝒜 B (𝒟.metric t) hP B (fun _ _ _ _ => ⟨rfl, rfl⟩) g
      ⟨fun a => ⟨hg.smooth a, hg.mem_unitary a⟩, hg.mul_gaugePart_eq⟩).2.2.2 m (𝒟.configuration t u.1) (𝒟.configuration t u'.1) hm
      (isValidConfiguration_configuration hM Fact.out hP t u) (isValidConfiguration_configuration hM Fact.out hP t u') hA hΦ w hw a hx
    rw [hF.eqOn_wordValue t u' a hx, hF.eqOn_wordValue t u a hx]
    exact h

instance instFactDerivativeOfThickeningWords
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact HasSmoothOperations] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact ShiftedInverseCharacterization]
    [Fact ExistsDeformationOperators] [Fact ExistsCoordinateScale] [Fact SourcesAreSmoothSections] [Fact ExistsWordValueLift] [Fact LocalOperatorsExist] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds]
    [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact WordValuesNaturalUnderIsomorphism] : Fact WordValueDerivGaugeCovariant := ⟨wordValueDerivGaugeCovariant⟩

end MonopoleEquations
