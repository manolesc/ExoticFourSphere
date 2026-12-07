import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationIndexSign

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem isBundleIsomorphism_one (κ : TransitionCocycle 𝒜 W) : κ.IsBundleIsomorphism κ (fun _ _ => 1) :=
  ⟨⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩, fun _ _ _ =>
    ContinuousLinearMap.IsInvertible.of_inverse (g := 1) (by ext v; simp) (by ext v; simp)⟩

theorem isBundleIsomorphism_neg_one (κ : TransitionCocycle 𝒜 W) : κ.IsBundleIsomorphism κ (fun _ _ => -1) :=
  ⟨⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩, fun _ _ _ =>
    ContinuousLinearMap.IsInvertible.of_inverse (g := -1) (by ext v; simp) (by ext v; simp)⟩
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W₁ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]

theorem codiffSelfDualIndex_orthogonalSum [Fact CodiffSelfDualSignProperties] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁}
    (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) : M.codiffSelfDualIndex (κ.orthogonalSum κ₁) = M.codiffSelfDualIndex κ + M.codiffSelfDualIndex κ₁ :=
  ((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP 0 W κ hκ).2.2 W₁ κ₁ hκ₁ |>.1

theorem codiffSelfDualIndex_eq_of_isBundleIsomorphism [Fact CodiffSelfDualSignProperties] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁}
    (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) {u : 𝒜.LocalFamily (W →L[ℝ] W₁)} (hu : κ.IsBundleIsomorphism κ₁ u) :
    M.codiffSelfDualIndex κ₁ = M.codiffSelfDualIndex κ :=
  (((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP 0 W κ hκ).2.2 W₁ κ₁ hκ₁).2.2 u hu |>.1

theorem codiffSelfDualAdjointSign_eq_of_isBundleIsomorphism [Fact CodiffSelfDualSignProperties] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (k : ℕ) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁}
    (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) {u : W →L[ℝ] W₁} (hu : κ.IsBundleIsomorphism κ₁ fun _ _ => u)
    {l : W →L[ℝ] W} {L : W₁ →L[ℝ] W₁} (hl : κ.IsBundleIsomorphism κ fun _ _ => l) (hLu : L ∘L u = u ∘L l) :
    κ₁.IsBundleIsomorphism κ₁ (fun _ _ => L) ∧ M.codiffSelfDualAdjointSign κ₁ k (fun _ _ => L) = M.codiffSelfDualAdjointSign κ k (fun _ _ => l) := by
  have h := ((((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ).2.2 W₁ κ₁ hκ₁).2.2 _ hu).2
    (fun _ _ => l) (fun _ _ => L) hl (fun _ _ _ => hLu)
  exact ⟨h.1, h.2.2⟩

theorem codiffSelfDualAdjointSign_one_neg_one [Fact CodiffSelfDualSignProperties] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (k : ℕ) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) :
    (κ.orthogonalSum κ).IsBundleIsomorphism (κ.orthogonalSum κ) (fun _ _ => orthogonalSumMap 1 (-1)) ∧
    M.codiffSelfDualAdjointSign (κ.orthogonalSum κ) k (fun _ _ => orthogonalSumMap 1 (-1)) = if Even (M.codiffSelfDualIndex κ) then 1 else -1 := by
  have hD := (Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ
  have h := (hD.2.2 W κ hκ).2.1 (fun _ _ => 1) (fun _ _ => -1) (isBundleIsomorphism_one κ) (isBundleIsomorphism_neg_one κ)
  have h1 := hD.2.1 (M.codiffSelfDualAdjointSign κ k) (Or.inr rfl)
  refine ⟨h.1, ?_⟩
  rw [h.2.2, h1.1, h1.2.1, one_mul]

theorem codiffSelfDualAdjointSign_orthogonalSumMap_one [Fact CodiffSelfDualSignProperties] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (k : ℕ) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁}
    (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) {l : W →L[ℝ] W} (hl : κ.IsBundleIsomorphism κ fun _ _ => l) :
    (κ.orthogonalSum κ₁).IsBundleIsomorphism (κ.orthogonalSum κ₁) (fun _ _ => orthogonalSumMap l 1) ∧
    M.codiffSelfDualAdjointSign (κ.orthogonalSum κ₁) k (fun _ _ => orthogonalSumMap l 1) = M.codiffSelfDualAdjointSign κ k (fun _ _ => l) := by
  have hD := (Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ
  have h := (hD.2.2 W₁ κ₁ hκ₁).2.1 (fun _ _ => l) (fun _ _ => 1) hl (isBundleIsomorphism_one κ₁)
  have h1 := ((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W₁ κ₁ hκ₁).2.1 (M.codiffSelfDualAdjointSign κ₁ k) (Or.inr rfl)
  refine ⟨h.1, ?_⟩
  rw [h.2.2, h1.1, mul_one]

theorem isOrthogonalCocycle_orthogonalSum [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} (hκ : κ.IsOrthogonalCocycle)
    (hκ₁ : κ₁.IsOrthogonalCocycle) : (κ.orthogonalSum κ₁).IsOrthogonalCocycle := by
  have h : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  exact (h G κ κ₁).orthogonalSum_isOrthogonalCocycle hκ hκ₁

theorem isOrthogonalCocycle_trivial [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) : (TransitionCocycle.trivial 𝒜 W).IsOrthogonalCocycle := by
  have h : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  exact (h G (TransitionCocycle.trivial 𝒜 W) (TransitionCocycle.trivial 𝒜 W)).trivial_isOrthogonalCocycle

theorem isOrthogonalCocycle_selfDualAdjointCocycle [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (i : Fin r) : (B.selfDualAdjointCocycle i).IsOrthogonalCocycle :=
  ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).2.2.2.1 i |>.2

theorem isUnitConjugation_quaternionConjugationCocycle [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (i : Fin r) : (B.quaternionConjugationCocycle i).IsUnitConjugation :=
  ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).2.2.2.1 i |>.1

theorem selfDualAdjointCocycle_isBundleIsomorphism (B : LiftedPrincipalBundle P 𝒜) {i j : Fin r} (hi : B.IsPositiveSpinFactor i) (hj : B.IsPositiveSpinFactor j) :
    (B.selfDualAdjointCocycle i).IsBundleIsomorphism (B.selfDualAdjointCocycle j) (fun _ _ => 1) :=
  ⟨⟨fun _ => contDiffOn_const, fun a b x hx => by
    simp only [LiftedPrincipalBundle.selfDualAdjointCocycle, hi a b x hx, hj a b x hx]; ext v; simp⟩, fun _ _ _ =>
    ContinuousLinearMap.IsInvertible.of_inverse (g := 1) (by ext v; simp) (by ext v; simp)⟩

theorem codiffSelfDualIndex_selfDualAdjointCocycle_eq [Fact CodiffSelfDualSignProperties] [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {i j : Fin r}
    (hi : B.IsPositiveSpinFactor i) (hj : B.IsPositiveSpinFactor j) : M.codiffSelfDualIndex (B.selfDualAdjointCocycle i) = M.codiffSelfDualIndex (B.selfDualAdjointCocycle j) :=
  (codiffSelfDualIndex_eq_of_isBundleIsomorphism hP M (isOrthogonalCocycle_selfDualAdjointCocycle hP M i) (isOrthogonalCocycle_selfDualAdjointCocycle hP M j) (selfDualAdjointCocycle_isBundleIsomorphism B hi hj)).symm
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : QuaternionicRepresentation r s (QuaternionInnerProductSpace ι)} {B : LiftedPrincipalBundle P 𝒜}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem spinorPair_index_eq_neg_codiffSelfDualIndex [Fact CodiffSelfDualSignProperties] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] (hP : P.IsQuaternionicUnitary) (hq : P.quaternionMul = QuaternionInnerProductSpace.leftMul) (M : CompatibleMetric B)
    {κ : TransitionCocycle 𝒜 W} {l : W →L[ℝ] W} {c : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι} (h : B.IsRealMatrixTwist κ l c) :
    B.spinorPair.index M.frameGeometry = -M.codiffSelfDualIndex κ := by
  obtain ⟨N, u, L, hN, hκ, hu, _, _, hk⟩ := h
  rw [((Fact.out : SpinorOperatorEqCodiffSelfDualAdjoint) X 𝒜 r s ι P B M N hP hq hN hk).1, codiffSelfDualIndex_eq_of_isBundleIsomorphism hP M hκ hN hu]

theorem spinorSign_eq_codiffSelfDualAdjointSign [Fact CodiffSelfDualSignProperties] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] (hP : P.IsQuaternionicUnitary) (hq : P.quaternionMul = QuaternionInnerProductSpace.leftMul) (M : CompatibleMetric B)
    {κ : TransitionCocycle 𝒜 W} {l : W →L[ℝ] W} {c : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι} (h : B.IsRealMatrixTwist κ l c) (k : ℕ)
    (hl : κ.IsBundleIsomorphism κ fun _ _ => l) :
    B.spinorPair.IsIso B.spinorPair (fun _ _ => c) (fun _ _ => c) ∧ M.spinorSign k (fun _ _ => c) = M.codiffSelfDualAdjointSign κ k (fun _ _ => l) := by
  obtain ⟨N, u, L, hN, hκ, hu, hLu, rfl, hk⟩ := h
  have h2 := codiffSelfDualAdjointSign_eq_of_isBundleIsomorphism hP M k hκ hN hu hl hLu
  have h3 := ((Fact.out : SpinorOperatorEqCodiffSelfDualAdjoint) X 𝒜 r s ι P B M N hP hq hN hk).2 k (fun _ _ => L) h2.1
  exact ⟨h3.1, h3.2.trans h2.2⟩
end

theorem sign_mul_sign_eq_one_of_even_add (a b : ℤ) (h : Even (a + b)) :
    (if Even a then (1 : ℤ) else -1) * (if Even b then 1 else -1) = 1 := by
  rw [Int.even_add] at h
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb] <;> tauto

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isOrthogonalCocycle_adjointCocycle [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) : B.adjointCocycle.IsOrthogonalCocycle := by
  have h : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  exact (h (B := B) B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle

theorem deformationPair_index_eq_add [Fact BundlePairAxioms] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    B.deformationPair.index M.frameGeometry = M.codiffSelfDualIndex B.adjointCocycle + B.spinorPair.index M.frameGeometry := by
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  exact ((Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) (hCP.2.2.1 _ B.adjointCocycle (isOrthogonalCocycle_adjointCocycle hP)).1
    _ _ B.spinorPair hCP.1).2.1

theorem deformationSign_conjFactorDifferential [Fact BundlePairAxioms] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] [Fact CodiffSelfDualFunctorial] [Fact AdjointIndexFormula]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (b : Fin s) {c : V →L[ℝ] V} (k : ℕ)
    (hc : B.spinorPair.IsIso B.spinorPair (fun _ _ => c) (fun _ _ => c)) :
    B.deformationPair.IsIso B.deformationPair (fun _ _ => orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) c) (fun _ _ => orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) c) ∧
    M.deformationSign k (fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) (fun _ _ => c) = (if Even M.trivialCodiffSelfDualIndex then 1 else -1) * M.spinorSign k (fun _ _ => c) := by
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  have hAd := isOrthogonalCocycle_adjointCocycle (B := B) hP
  have hI := ((Fact.out : AdjointIndexFormula) X 𝒜 r s V P B M hP).2.2 k b
  have hF := (((Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s V P B M hP _ _ B.adjointCocycle B.adjointCocycle hAd hAd).1 _ hI.1).1
  have hS := ((Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) (hCP.2.2.1 _ B.adjointCocycle hAd).1
    _ _ B.spinorPair hCP.1).2.2 _ _ _ _ k hF hc
  refine ⟨hS.1, ?_⟩
  have e : M.deformationSign k (fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) (fun _ _ => c) =
      M.codiffSelfDualSign B.adjointCocycle k (fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) * M.spinorSign k (fun _ _ => c) := hS.2
  rw [e, hI.2]

theorem conjPreservesOrientation_of_spinorSign [Fact BundlePairAxioms] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] [Fact CodiffSelfDualFunctorial] [Fact AdjointIndexFormula] [Fact QuaternionLeftMulSignEqOne]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (b : Fin s) {c : V →L[ℝ] V} (i : Fin r)
    (hc : ∀ k, B.spinorPair.IsIso B.spinorPair (fun _ _ => c) (fun _ _ => c) ∧
      M.spinorSign k (fun _ _ => c) = if Even (M.codiffSelfDualIndex (B.selfDualAdjointCocycle i)) then 1 else -1) : M.ConjPreservesOrientation b c := by
  refine ⟨(deformationSign_conjFactorDifferential hP M b 0 (hc 0).1).1, fun k => ?_⟩
  rw [(deformationSign_conjFactorDifferential hP M b k (hc k).1).2, (hc k).2]
  apply sign_mul_sign_eq_one_of_even_add
  rw [← ((Fact.out : AdjointIndexFormula) X 𝒜 r s V P B M hP).2.1 i]
  exact ((Fact.out : QuaternionLeftMulSignEqOne) X 𝒜 r s V P B M hP 0 (B.quaternionConjugationCocycle i) (isUnitConjugation_quaternionConjugationCocycle hP M i)).1
end

end DeformationIndexSign

open DeformationIndexSign in
theorem spinorIndexFormulas [Fact BundlePairAxioms] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] [Fact PositiveSpinBundlesRealMatrixTwist] [Fact CodiffSelfDualSignProperties] [Fact AdjointIndexFormula]
    [Fact HasSmoothSectionCalculus] : SpinorIndexFormulas := by
  intro X _ _ _ _ _ _ _ 𝒜
  have hN := (Fact.out : PositiveSpinBundlesRealMatrixTwist) X 𝒜
  refine ⟨fun B M h0 hT => ?_, fun B M h0 hT => ?_, fun B M h0 h1 hT => ?_, fun B M h0 h1 h2 hT => ?_,
    fun B M h0 h1 h2 => ?_⟩
  · have hP : bifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    rw [spinorPair_index_eq_neg_codiffSelfDualIndex hP rfl M (hN.1 B M h0 hT), codiffSelfDualIndex_orthogonalSum hP M ha ha]; ring
  · have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    have ht := isOrthogonalCocycle_trivial (W := ℝ) M.frameGeometry
    have hd0 : M.trivialCodiffSelfDualIndex = M.codiffSelfDualIndex (TransitionCocycle.trivial 𝒜 ℝ) := rfl
    rw [spinorPair_index_eq_neg_codiffSelfDualIndex hP rfl M (hN.2.1 B M h0 hT), codiffSelfDualIndex_orthogonalSum hP M (isOrthogonalCocycle_orthogonalSum M.frameGeometry ha ha) (isOrthogonalCocycle_orthogonalSum M.frameGeometry ht ht),
      codiffSelfDualIndex_orthogonalSum hP M ha ha, codiffSelfDualIndex_orthogonalSum hP M ht ht, hd0]; ring
  · have hP : bifundamentalDoubletSecondRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    have ht := isOrthogonalCocycle_trivial (W := ℝ) M.frameGeometry
    have hd0 : M.trivialCodiffSelfDualIndex = M.codiffSelfDualIndex (TransitionCocycle.trivial 𝒜 ℝ) := rfl
    rw [spinorPair_index_eq_neg_codiffSelfDualIndex hP rfl M (hN.2.2.1 B M h0 h1 hT), codiffSelfDualIndex_orthogonalSum hP M (isOrthogonalCocycle_orthogonalSum M.frameGeometry ha ha) (isOrthogonalCocycle_orthogonalSum M.frameGeometry ht ht),
      codiffSelfDualIndex_orthogonalSum hP M ha ha, codiffSelfDualIndex_orthogonalSum hP M ht ht, hd0]; ring
  · have hP : bifundamentalTrifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    rw [spinorPair_index_eq_neg_codiffSelfDualIndex hP rfl M (hN.2.2.2.1 B M h0 h1 h2 hT),
      codiffSelfDualIndex_orthogonalSum hP M (isOrthogonalCocycle_orthogonalSum M.frameGeometry ha ha) (isUnitConjugation_quaternionConjugationCocycle hP M 1).1, codiffSelfDualIndex_orthogonalSum hP M ha ha,
      ((Fact.out : AdjointIndexFormula) X 𝒜 3 1 _ bifundamentalTrifundamentalRep B M hP).2.1 1]; ring
  · have hP : trifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.trifundamentalRepValidAndMomentNormSq.1
    rw [spinorPair_index_eq_neg_codiffSelfDualIndex hP rfl M (hN.2.2.2.2 B M h0 h1 h2), ((Fact.out : AdjointIndexFormula) X 𝒜 3 0 _ trifundamentalRep B M hP).2.1 1]; ring

open DeformationIndexSign in
theorem virtualDimensionFormulas [Fact BundlePairAxioms] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] [Fact PositiveSpinBundlesRealMatrixTwist] [Fact CodiffSelfDualSignProperties] [Fact AdjointIndexFormula]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] : VirtualDimensionFormulas := by
  intro X _ _ _ _ _ _ _ 𝒜
  have hM := spinorIndexFormulas X 𝒜
  refine ⟨fun B M h0 h1 hT => ?_, fun B M h0 h1 hT => ?_, fun B M h0 h1 hT => ?_, fun B M h0 h1 h2 hT => ?_,
    fun B M h0 h1 h2 => ?_⟩
  · have hP : bifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalRepIsQuaternionicUnitary
    rw [deformationPair_index_eq_add hP M, ((Fact.out : AdjointIndexFormula) X 𝒜 2 1 _ bifundamentalRep B M hP).1, hM.1 B M h0 hT, Fin.sum_univ_two,
      codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h0 h1]; push_cast; ring
  · have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
    rw [deformationPair_index_eq_add hP M, ((Fact.out : AdjointIndexFormula) X 𝒜 2 2 _ bifundamentalDoubletFirstRep B M hP).1, hM.2.1 B M h0 hT, Fin.sum_univ_two,
      codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h0 h1]; push_cast; ring
  · have hP : bifundamentalDoubletSecondRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepIsQuaternionicUnitary
    rw [deformationPair_index_eq_add hP M, ((Fact.out : AdjointIndexFormula) X 𝒜 2 2 _ bifundamentalDoubletSecondRep B M hP).1, hM.2.2.1 B M h0 h1 hT, Fin.sum_univ_two,
      codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h0 h1]; push_cast; ring
  · have hP : bifundamentalTrifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary
    rw [deformationPair_index_eq_add hP M, ((Fact.out : AdjointIndexFormula) X 𝒜 3 1 _ bifundamentalTrifundamentalRep B M hP).1, hM.2.2.2.1 B M h0 h1 h2 hT,
      Fin.sum_univ_three, codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h0 h1, codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h2 h1]; push_cast; ring
  · have hP : trifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.trifundamentalRepValidAndMomentNormSq.1
    rw [deformationPair_index_eq_add hP M, ((Fact.out : AdjointIndexFormula) X 𝒜 3 0 _ trifundamentalRep B M hP).1, hM.2.2.2.2 B M h0 h1 h2,
      Fin.sum_univ_three, codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h0 h1, codiffSelfDualIndex_selfDualAdjointCocycle_eq hP M h2 h1]; push_cast; ring

instance instFactVirtualDimensionFormulas
    [Fact BundlePairAxioms] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] [Fact PositiveSpinBundlesRealMatrixTwist] [Fact CodiffSelfDualSignProperties] [Fact AdjointIndexFormula] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] : Fact VirtualDimensionFormulas := ⟨virtualDimensionFormulas⟩

open DeformationIndexSign in
theorem conjSignEqOne [Fact BundlePairAxioms] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] [Fact PositiveSpinBundlesRealMatrixTwist] [Fact CodiffSelfDualSignProperties] [Fact AdjointIndexFormula]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] [Fact CodiffSelfDualFunctorial] [Fact QuaternionLeftMulSignEqOne] : ConjSignEqOne := by
  intro X _ _ _ _ _ _ _ 𝒜
  have hN := (Fact.out : PositiveSpinBundlesRealMatrixTwist) X 𝒜
  refine ⟨fun B M h0 hT => ?_, fun B M h0 hT => ?_, fun B M h0 h1 hT => ?_, fun B M h0 h1 h2 hT => ?_⟩
  · have hP : bifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    refine conjPreservesOrientation_of_spinorSign hP M 0 1 fun k => ?_
    have hpm := codiffSelfDualAdjointSign_one_neg_one hP M k ha
    have h := spinorSign_eq_codiffSelfDualAdjointSign hP rfl M (hN.1 B M h0 hT) k hpm.1
    exact ⟨h.1, h.2.trans hpm.2⟩
  · have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    have ht := isOrthogonalCocycle_trivial (W := ℝ) M.frameGeometry
    refine conjPreservesOrientation_of_spinorSign hP M 0 1 fun k => ?_
    have hpm := codiffSelfDualAdjointSign_one_neg_one hP M k ha
    have hl := codiffSelfDualAdjointSign_orthogonalSumMap_one hP M k (isOrthogonalCocycle_orthogonalSum M.frameGeometry ha ha) (isOrthogonalCocycle_orthogonalSum M.frameGeometry ht ht) hpm.1
    have h := spinorSign_eq_codiffSelfDualAdjointSign hP rfl M (hN.2.1 B M h0 hT) k hl.1
    exact ⟨h.1, h.2.trans (hl.2.trans hpm.2)⟩
  · have hP : bifundamentalDoubletSecondRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    have ht := isOrthogonalCocycle_trivial (W := ℝ) M.frameGeometry
    refine conjPreservesOrientation_of_spinorSign hP M 0 1 fun k => ?_
    have hpm := codiffSelfDualAdjointSign_one_neg_one hP M k ha
    have hl := codiffSelfDualAdjointSign_orthogonalSumMap_one hP M k (isOrthogonalCocycle_orthogonalSum M.frameGeometry ha ha) (isOrthogonalCocycle_orthogonalSum M.frameGeometry ht ht) hpm.1
    have h := spinorSign_eq_codiffSelfDualAdjointSign hP rfl M (hN.2.2.1 B M h0 h1 hT) k hl.1
    exact ⟨h.1, h.2.trans (hl.2.trans hpm.2)⟩
  · have hP : bifundamentalTrifundamentalRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary
    have ha := isOrthogonalCocycle_selfDualAdjointCocycle hP M 1
    refine conjPreservesOrientation_of_spinorSign hP M 0 1 fun k => ?_
    have hpm := codiffSelfDualAdjointSign_one_neg_one hP M k ha
    have hl := codiffSelfDualAdjointSign_orthogonalSumMap_one hP M k (isOrthogonalCocycle_orthogonalSum M.frameGeometry ha ha) (isUnitConjugation_quaternionConjugationCocycle hP M 1).1 hpm.1
    have h := spinorSign_eq_codiffSelfDualAdjointSign hP rfl M (hN.2.2.2.1 B M h0 h1 h2 hT) k hl.1
    exact ⟨h.1, h.2.trans (hl.2.trans hpm.2)⟩

instance instFactConjSignEqOne
    [Fact BundlePairAxioms] [Fact SpinorOperatorEqCodiffSelfDualAdjoint] [Fact PositiveSpinBundlesRealMatrixTwist] [Fact CodiffSelfDualSignProperties] [Fact AdjointIndexFormula] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] [Fact CodiffSelfDualFunctorial] [Fact QuaternionLeftMulSignEqOne] : Fact ConjSignEqOne := ⟨conjSignEqOne⟩

end MonopoleEquations
