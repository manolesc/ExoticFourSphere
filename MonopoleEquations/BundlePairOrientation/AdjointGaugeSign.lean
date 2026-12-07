import MonopoleEquations.BundlePairOrientation.AdjointSumTrivialIsomorphism
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
open GaugeMultiplicationIsomorphism

theorem adjointGaugeSignEqOne_of_hasSmoothSectionCalculus [Fact BundlePairAxioms] [Fact CodiffSelfDualSignProperties] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] : AdjointGaugeSignEqOne := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP k g hg
  have hBA : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hCoc : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hAd : B.adjointCocycle.IsOrthogonalCocycle := (hBA (B := B) B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle
  have hCA := hCoc M.frameGeometry B.adjointCocycle (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s))
  have hT : (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)).IsOrthogonalCocycle :=
    (hCoc M.frameGeometry (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)) (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s))).trivial_isOrthogonalCocycle
  have hW : (adjointSumTrivialCocycle B).IsOrthogonalCocycle := hCA.orthogonalSum_isOrthogonalCocycle hAd hT
  have hD := (Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k
  obtain ⟨_, _, hsumAd⟩ := hD (InfinitesimalGaugeAlgebra r s) B.adjointCocycle hAd
  obtain ⟨_, hS, _⟩ := hsumAd (FactorCoordinateSpace r s) (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)) hT
  obtain ⟨_, hfT, _⟩ := hD (FactorCoordinateSpace r s) (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)) hT
  have hT1 : M.codiffSelfDualSign (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)) k (fun _ _ => 1) = 1 := (hfT _ (Or.inl rfl)).1
  have hAdIso : B.adjointCocycle.IsBundleIsomorphism B.adjointCocycle (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) :=
    (((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).2.2.2.2.2.1 g hg).2.2.1
  have hTIso : (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)).IsBundleIsomorphism (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)) (fun _ _ => 1) :=
    ⟨⟨fun a => contDiffOn_const, fun a b x hx => by simp [TransitionCocycle.trivial]⟩,
      fun a x hx => ⟨ContinuousLinearEquiv.refl ℝ (FactorCoordinateSpace r s), rfl⟩⟩
  have E1 : M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (fun a x => orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s)) =
      M.codiffSelfDualSign B.adjointCocycle k (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) * M.codiffSelfDualSign (TransitionCocycle.trivial 𝒜 (FactorCoordinateSpace r s)) k (fun _ _ => 1) :=
    (hS (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) (fun _ _ => 1) hAdIso hTIso).2.1
  obtain ⟨_, hfW, hsumW⟩ := hD (GaugeAlgebraWithRealParts r s) (adjointSumTrivialCocycle B) hW
  obtain ⟨_, _, hL⟩ := hfW _ (Or.inl rfl)
  obtain ⟨hpm, _, hmul⟩ := hL (leftMulFamily g) (isBundleIsomorphism_leftMulFamily hg)
  obtain ⟨hLRiso, hLR⟩ := hmul (rightMulStarFamily g) (isBundleIsomorphism_rightMulStarFamily hg)
  have E2 : M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (fun a x => orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s)) =
      M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (fun a x => leftMulFamily g a x * rightMulStarFamily g a x) :=
    ((hL _ hLRiso).2.1 _ (eqOnTargets_orthogonalSumMap_adjointAction_mul hg))
  obtain ⟨_, _, hTr⟩ := hsumW (GaugeAlgebraWithRealParts r s) (adjointSumTrivialCocycle B) hW
  have E3 : M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (rightMulStarFamily g) = M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (leftMulFamily g) :=
    ((hTr (fun _ _ => negSumId) isBundleIsomorphism_negSumId).2 (leftMulFamily g) (rightMulStarFamily g) (isBundleIsomorphism_leftMulFamily hg) (fun a x _ => rightMulStarFamily_comp_negSumId g a x)).2.1
  have E4 : M.codiffSelfDualSign B.adjointCocycle k (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) =
      M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (leftMulFamily g) * M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (leftMulFamily g) := by
    have E5 : M.codiffSelfDualSign B.adjointCocycle k (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) =
        M.codiffSelfDualSign (adjointSumTrivialCocycle B) k (fun a x => orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (1 : FactorCoordinateSpace r s →L[ℝ] FactorCoordinateSpace r s)) := by
      rw [E1, hT1, mul_one]
    rw [E5, E2, hLR, E3]
  rw [E4]
  rcases hpm with h | h <;> rw [h] <;> norm_num

instance instFactAdjointBlockSign
    [Fact BundlePairAxioms] [Fact CodiffSelfDualSignProperties] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] : Fact AdjointGaugeSignEqOne := ⟨adjointGaugeSignEqOne_of_hasSmoothSectionCalculus⟩

end MonopoleEquations
