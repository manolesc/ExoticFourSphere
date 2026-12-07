import MonopoleEquations.BundlePairOrientation.PairSignComposition
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalSumMapCalculus

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem codiffSelfDualPair_valid_and_adjoint_valid [Fact BundlePairAxioms] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) :
    (B.codiffSelfDualPair κ).IsAnticommutingSymbol M.frameGeometry ∧ (B.codiffSelfDualPair κ).adjoint.IsAnticommutingSymbol M.frameGeometry :=
  ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).2.2.1 W κ hκ

end OrthogonalSumMapCalculus

open OrthogonalSumMapCalculus in
theorem codiffSelfDualSignProperties_holds [Fact BundlePairAxioms] [Fact CodiffSelfDualFunctorial] [Fact OrientationSignHomomorphism] [Fact OperatorsWithSymbolElliptic] [Fact IndexSignAdditive]
    [Fact IndexSignIsoInvariant] [Fact BundleMapsActOnSections] [Fact HasSmoothSectionCalculus] : CodiffSelfDualSignProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP k W _ _ _ κ hκ
  obtain ⟨hC, hCa⟩ := codiffSelfDualPair_valid_and_adjoint_valid M hP hκ
  obtain ⟨hiso, hcomp, ⟨hL1, hR1, hlin⟩, -⟩ :=
    (Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s V P B M hP W W κ κ hκ hκ
  have hmL : ∀ L L' : W →L[ℝ] W, oneFormMap (L * L') = oneFormMap L * oneFormMap L' := fun L L' => (hcomp W L L').1
  have hmR : ∀ L L' : W →L[ℝ] W, scalarSelfDualMap (L * L') = scalarSelfDualMap L * scalarSelfDualMap L' := fun L L' => (hcomp W L L').2
  have hnL : oneFormMap (-1 : W →L[ℝ] W) = -1 :=
    map_neg_one_of_map_one_of_linear (fun L : W →L[ℝ] W => oneFormMap L) hL1 fun c L L' => (hlin c L L').1
  have hnR : scalarSelfDualMap (-1 : W →L[ℝ] W) = -1 :=
    map_neg_one_of_map_one_of_linear (fun L : W →L[ℝ] W => scalarSelfDualMap L) hR1 fun c L L' => (hlin c L L').2
  have hadj : (B.codiffSelfDualPair κ).adjoint.index M.frameGeometry = -M.codiffSelfDualIndex κ :=
    ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair κ) hC).1
  have hS := pairSignComp_sign_and_map_mul M.frameGeometry (B.codiffSelfDualPair κ) hC κ (fun L => oneFormMap L) (fun L => scalarSelfDualMap L) hL1 hR1 hnL hnR hmL hmR
    (fun L hL => (hiso L hL).1) k
  have hSa := pairSignComp_sign_and_map_mul M.frameGeometry (B.codiffSelfDualPair κ).adjoint hCa κ (fun L => scalarSelfDualMap L) (fun L => oneFormMap L) hR1 hL1 hnR hnL
    hmR hmL (fun L hL => (hiso L hL).2) k
  refine ⟨hadj, ?_, ?_⟩
  · rintro f (rfl | rfl)
    · obtain ⟨h1, hn, h⟩ := hS
      exact ⟨h1, hn, fun L hL => ⟨(h L hL).1, (h L hL).2.1,
        fun L₁ hL₁ => ⟨isBundleIsomorphism_mul hL hL₁, (h L hL).2.2 L₁ hL₁⟩⟩⟩
    · obtain ⟨h1, hn, h⟩ := hSa
      refine ⟨h1, hn.trans ?_, fun L hL => ⟨(h L hL).1, (h L hL).2.1,
        fun L₁ hL₁ => ⟨isBundleIsomorphism_mul hL hL₁, (h L hL).2.2 L₁ hL₁⟩⟩⟩
      rw [hadj]; simp only [even_neg]
  intro W₁ _ _ _ κ₁ hκ₁
  obtain ⟨hC₁, hCa₁⟩ := codiffSelfDualPair_valid_and_adjoint_valid M hP hκ₁
  have hCA : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hsumV : (κ.orthogonalSum κ₁).IsOrthogonalCocycle := (hCA M.frameGeometry κ κ₁).orthogonalSum_isOrthogonalCocycle hκ hκ₁
  obtain ⟨hCs, hCas⟩ := codiffSelfDualPair_valid_and_adjoint_valid M hP hsumV
  obtain ⟨hiso₁, -, -, -⟩ := (Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s V P B M hP W₁ W₁ κ₁ κ₁ hκ₁ hκ₁
  obtain ⟨hisoX, hcompX, -, sm, tm, hIs, hIas, hsm⟩ :=
    (Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s V P B M hP W W₁ κ κ₁ hκ hκ₁
  obtain ⟨hVs, hinds, hsgns⟩ :=
    (Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair κ) hC _ _ (B.codiffSelfDualPair κ₁) hC₁
  obtain ⟨hVas, -, hsgnas⟩ :=
    (Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair κ).adjoint hCa _ _ (B.codiffSelfDualPair κ₁).adjoint hCa₁
  obtain ⟨hindI, -, hconjI⟩ := (Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry _ _ ((B.codiffSelfDualPair κ).orthogonalSum (B.codiffSelfDualPair κ₁)) hVs
    _ _ (B.codiffSelfDualPair (κ.orthogonalSum κ₁)) hCs _ _ hIs
  obtain ⟨-, -, hconjIa⟩ := (Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry _ _ ((B.codiffSelfDualPair κ).adjoint.orthogonalSum (B.codiffSelfDualPair κ₁).adjoint)
    hVas _ _ (B.codiffSelfDualPair (κ.orthogonalSum κ₁)).adjoint hCas _ _ hIas
  refine ⟨?_, fun L L₁ hL hL₁ => ⟨isBundleIsomorphism_orthogonalSumMap hL hL₁, ?_, ?_⟩, fun sI hsI => ?_⟩
  · show (B.codiffSelfDualPair (κ.orthogonalSum κ₁)).index M.frameGeometry = (B.codiffSelfDualPair κ).index M.frameGeometry + (B.codiffSelfDualPair κ₁).index M.frameGeometry
    rw [hindI, hinds]
  · obtain ⟨hIsum, hsg⟩ := hsgns (fun a x => oneFormMap (L a x)) (fun a x => scalarSelfDualMap (L a x))
      (fun a x => oneFormMap (L₁ a x)) (fun a x => scalarSelfDualMap (L₁ a x)) k (hiso L hL).1 (hiso₁ L₁ hL₁).1
    exact (hconjI _ _ (fun a x => oneFormMap (orthogonalSumMap (L a x) (L₁ a x)))
      (fun a x => scalarSelfDualMap (orthogonalSumMap (L a x) (L₁ a x))) k hIsum fun a x _ => hsm (L a x) (L₁ a x)).2.trans hsg
  · obtain ⟨hIsum, hsg⟩ := hsgnas (fun a x => scalarSelfDualMap (L a x)) (fun a x => oneFormMap (L a x))
      (fun a x => scalarSelfDualMap (L₁ a x)) (fun a x => oneFormMap (L₁ a x)) k (hiso L hL).2 (hiso₁ L₁ hL₁).2
    exact (hconjIa _ _ (fun a x => scalarSelfDualMap (orthogonalSumMap (L a x) (L₁ a x)))
      (fun a x => oneFormMap (orthogonalSumMap (L a x) (L₁ a x))) k hIsum
      fun a x _ => ⟨(hsm (L a x) (L₁ a x)).2, (hsm (L a x) (L₁ a x)).1⟩).2.trans hsg
  · obtain ⟨hIs1, hIs1a⟩ := hisoX sI hsI
    obtain ⟨hind1, -, hconj1⟩ := (Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair κ) hC
      _ _ (B.codiffSelfDualPair κ₁) hC₁ _ _ hIs1
    obtain ⟨-, -, hconj1a⟩ := (Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair κ).adjoint hCa
      _ _ (B.codiffSelfDualPair κ₁).adjoint hCa₁ _ _ hIs1a
    have hsi : κ₁.IsBundleMorphism κ fun a x => (sI a x).inverse :=
      (((Fact.out : BundleMapsActOnSections) X 𝒜 M.frameGeometry W W₁ κ κ₁ sI hκ hκ₁ hsI.1).2.2.2 hsI.2).1
    refine ⟨hind1, fun L L₁ hL hc => ⟨isBundleIsomorphism_conj hsI hsi hL hc, ?_, ?_⟩⟩
    · have hcL : ∀ a, ∀ x ∈ 𝒜.chartTarget a, oneFormMap (L₁ a x) ∘L oneFormMap (sI a x) = oneFormMap (sI a x) ∘L oneFormMap (L a x) ∧
          scalarSelfDualMap (L₁ a x) ∘L scalarSelfDualMap (sI a x) = scalarSelfDualMap (sI a x) ∘L scalarSelfDualMap (L a x) := fun a x hx => by
        rw [← (hcompX W₁ (L₁ a x) (sI a x)).1, ← (hcomp W₁ (sI a x) (L a x)).1,
          ← (hcompX W₁ (L₁ a x) (sI a x)).2, ← (hcomp W₁ (sI a x) (L a x)).2, hc a x hx]
        exact ⟨rfl, rfl⟩
      exact (hconj1 _ _ _ _ k (hiso L hL).1 hcL).2
    · have hcL : ∀ a, ∀ x ∈ 𝒜.chartTarget a, scalarSelfDualMap (L₁ a x) ∘L scalarSelfDualMap (sI a x) = scalarSelfDualMap (sI a x) ∘L scalarSelfDualMap (L a x) ∧
          oneFormMap (L₁ a x) ∘L oneFormMap (sI a x) = oneFormMap (sI a x) ∘L oneFormMap (L a x) := fun a x hx => by
        rw [← (hcompX W₁ (L₁ a x) (sI a x)).1, ← (hcomp W₁ (sI a x) (L a x)).1,
          ← (hcompX W₁ (L₁ a x) (sI a x)).2, ← (hcomp W₁ (sI a x) (L a x)).2, hc a x hx]
        exact ⟨rfl, rfl⟩
      exact (hconj1a _ _ _ _ k (hiso L hL).2 hcL).2

instance instFactCodiffSelfDualSignProperties
    [Fact BundlePairAxioms] [Fact CodiffSelfDualFunctorial] [Fact OrientationSignHomomorphism] [Fact OperatorsWithSymbolElliptic] [Fact IndexSignAdditive]
    [Fact IndexSignIsoInvariant] [Fact BundleMapsActOnSections] [Fact HasSmoothSectionCalculus] : Fact CodiffSelfDualSignProperties := ⟨codiffSelfDualSignProperties_holds⟩

end MonopoleEquations
