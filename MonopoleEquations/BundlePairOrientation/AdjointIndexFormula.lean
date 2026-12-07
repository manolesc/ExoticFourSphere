import MonopoleEquations.BundlePairOrientation.QuaternionComponentDecomposition
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DiagonalCocycleIndex

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜)

def adjointSumTrivialCocycle : TransitionCocycle 𝒜 (OrthogonalSum (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ)) :=
  (diagonalCocycle fun i => B.selfDualAdjointCocycle i).orthogonalSum (diagonalCocycle fun _ : Fin s => TransitionCocycle.trivial 𝒜 ℝ)

theorem adjointSumTrivialCocycle_isBundleIsomorphism : (adjointSumTrivialCocycle B).IsBundleIsomorphism B.adjointCocycle (fun _ _ => ofComponents) := by
  refine ⟨⟨fun _ => contDiffOn_const, fun a b x hx => ?_⟩, fun _ _ _ => ofComponents_isInvertible⟩
  have hu := (mem_unitary_iff _).1 (snd_snd_mem_unitary_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx))
  ext v (⟨i, k⟩ | j)
  · show selfDualTensorMap ((B.liftedTransition a b x).2.2.1 i) 1 (v.fst i) k = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (ofComponents v) (Sum.inl (i, k))
    rw [InfinitesimalGaugeAlgebra.adjointAction_inl, selfDualTensorMap_apply_eq_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ofComponents_inl, smul_eq_mul]; rfl
  · show v.snd j = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (ofComponents v) (Sum.inr j)
    rw [InfinitesimalGaugeAlgebra.adjointAction_inr, ofComponents_inr, SpinGaugeMonoid.gaugePart, hu.2 j]; simp

theorem orthogonalSum_selfDualAdjointCocycle_isBundleIsomorphism (i : Fin r) : ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualAdjointCocycle i)).IsBundleIsomorphism (B.quaternionConjugationCocycle i) (fun _ _ => quaternionOfReIm) := by
  refine ⟨⟨fun _ => contDiffOn_const, fun a b x hx => ?_⟩, fun _ _ _ => isInvertible_quaternionOfReIm⟩
  have hu := (mem_unitary_iff _).1 (snd_snd_mem_unitary_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx))
  refine ContinuousLinearMap.ext fun v => ?_
  show quaternionOfReIm (WithLp.toLp 2 (v.fst, selfDualTensorMap ((B.liftedTransition a b x).2.2.1 i) 1 v.snd)) =
    (B.liftedTransition a b x).2.2.1 i * quaternionOfReIm v * star ((B.liftedTransition a b x).2.2.1 i)
  exact quaternionOfReIm_selfDualTensorMap_eq_conj (hu.1 i) v
end

def coordinateSign {s : ℕ} (b j : Fin s) : ℝ →L[ℝ] ℝ := if j = b then -1 else 1

theorem coordinateSign_coordinateSign {s : ℕ} (b j : Fin s) (t : ℝ) : coordinateSign b j (coordinateSign b j t) = t := by
  unfold coordinateSign; split_ifs <;> simp

theorem trivial_isBundleIsomorphism_coordinateSign {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {s : ℕ} (b j : Fin s) :
    (TransitionCocycle.trivial 𝒜 ℝ).IsBundleIsomorphism (TransitionCocycle.trivial 𝒜 ℝ) (fun _ _ => coordinateSign b j) :=
  ⟨⟨fun _ => contDiffOn_const, fun _ _ _ _ => ContinuousLinearMap.ext_ring rfl⟩,
    fun _ _ _ => ⟨ContinuousLinearEquiv.equivOfInverse (coordinateSign b j) (coordinateSign b j) (coordinateSign_coordinateSign b j) (coordinateSign_coordinateSign b j), rfl⟩⟩

theorem conjFactorDifferential_comp_ofComponents {r s : ℕ} (b : Fin s) :
    InfinitesimalGaugeAlgebra.conjFactorDifferential b ∘L ofComponents = ofComponents ∘L orthogonalSumMap (diagonalCLM fun _ : Fin r => (1 : SelfDualTensor ℝ →L[ℝ] SelfDualTensor ℝ)) (diagonalCLM fun j => coordinateSign b j) := by
  ext v (⟨i, k⟩ | j)
  · show InfinitesimalGaugeAlgebra.couplingScale _ (ofComponents v) (Sum.inl (i, k)) = v.fst i k
    rw [InfinitesimalGaugeAlgebra.couplingScale_apply]; simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.elim_inl, one_mul]; rfl
  · show InfinitesimalGaugeAlgebra.couplingScale _ (ofComponents v) (Sum.inr j) = coordinateSign b j (v.snd j)
    rw [InfinitesimalGaugeAlgebra.couplingScale_apply]; simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inr, Sum.elim_inr, id, ofComponents_inr]
    unfold coordinateSign; split_ifs <;> simp

end DiagonalCocycleIndex
end MonopoleEquations

namespace MonopoleEquations
open DiagonalCocycleIndex in
theorem adjointIndexFormula_holds [Fact BundlePairAxioms] [Fact CodiffSelfDualSignProperties] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : AdjointIndexFormula := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  have hκad : ∀ i, (B.selfDualAdjointCocycle i).IsOrthogonalCocycle := fun i => (hCP.2.2.2.1 i).2
  have hκH : ∀ i, (B.quaternionConjugationCocycle i).IsOrthogonalCocycle := fun i => (hCP.2.2.2.1 i).1.1
  have hAd : B.adjointCocycle.IsOrthogonalCocycle := (‹Fact HasAssociatedBundleCocycles›.out (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).adjointCocycle_isOrthogonalCocycle
  have htriv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (‹Fact HasSmoothSectionCalculus›.out M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hD1 := diagonalCocycle_isOrthogonalCocycle (fun i => B.selfDualAdjointCocycle i) hκad
  have hD2 := diagonalCocycle_isOrthogonalCocycle (fun _ : Fin s => TransitionCocycle.trivial 𝒜 ℝ) (fun _ => htriv)
  have hS : (adjointSumTrivialCocycle B).IsOrthogonalCocycle := (‹Fact HasSmoothSectionCalculus›.out M.frameGeometry _ _).orthogonalSum_isOrthogonalCocycle hD1 hD2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p1, -⟩ := codiffSelfDualIndex_and_sign_diagonalCocycle M hP 0 r (fun i => B.selfDualAdjointCocycle i) (fun _ => fun _ _ => 1) hκad (fun i => isBundleIsomorphism_self_one _)
    obtain ⟨p2, -⟩ := codiffSelfDualIndex_and_sign_diagonalCocycle M hP 0 s (fun _ => TransitionCocycle.trivial 𝒜 ℝ) (fun _ => fun _ _ => 1) (fun _ => htriv)
      (fun _ => isBundleIsomorphism_self_one _)
    rw [codiffSelfDualIndex_eq_of_isBundleIsomorphism M hP hS hAd (adjointSumTrivialCocycle_isBundleIsomorphism B)]
    show M.codiffSelfDualIndex ((diagonalCocycle fun i => B.selfDualAdjointCocycle i).orthogonalSum (diagonalCocycle fun _ : Fin s => TransitionCocycle.trivial 𝒜 ℝ)) = _
    rw [codiffSelfDualIndex_orthogonalSum M hP hD1 hD2, p1, p2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · intro i
    rw [codiffSelfDualIndex_eq_of_isBundleIsomorphism M hP ((‹Fact HasSmoothSectionCalculus›.out M.frameGeometry _ _).orthogonalSum_isOrthogonalCocycle htriv (hκad i)) (hκH i) (orthogonalSum_selfDualAdjointCocycle_isBundleIsomorphism B i),
      codiffSelfDualIndex_orthogonalSum M hP htriv (hκad i)]
    rfl
  · intro k b
    obtain ⟨-, q2⟩ := codiffSelfDualIndex_and_sign_diagonalCocycle M hP k r (fun i => B.selfDualAdjointCocycle i) (fun _ => fun _ _ => 1) hκad (fun i => isBundleIsomorphism_self_one _)
    obtain ⟨-, r2⟩ := codiffSelfDualIndex_and_sign_diagonalCocycle M hP k s (fun _ => TransitionCocycle.trivial 𝒜 ℝ) (fun j => fun _ _ => coordinateSign b j) (fun _ => htriv)
      (fun j => trivial_isBundleIsomorphism_coordinateSign b j)
    obtain ⟨hs1, hs2⟩ := codiffSelfDualSign_orthogonalSum M hP k hD1 hD2 (diagonalCocycle_isBundleIsomorphism_diagonalFamily _ _ (fun i => isBundleIsomorphism_self_one (B.selfDualAdjointCocycle i)))
      (diagonalCocycle_isBundleIsomorphism_diagonalFamily _ _ (fun j => trivial_isBundleIsomorphism_coordinateSign (𝒜 := 𝒜) b j))
    obtain ⟨h1, h2⟩ := codiffSelfDualSign_eq_of_isBundleIsomorphism M hP k hS hAd (adjointSumTrivialCocycle_isBundleIsomorphism B) (L₁ := fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) hs1
      (fun _ _ _ => conjFactorDifferential_comp_ofComponents b)
    refine ⟨h1, ?_⟩
    have hj : ∀ j, M.codiffSelfDualSign (TransitionCocycle.trivial 𝒜 ℝ) k (fun _ _ => coordinateSign b j) =
        if j = b then (if Even M.trivialCodiffSelfDualIndex then 1 else -1) else 1 := by
      intro j
      by_cases h : j = b
      · simp only [coordinateSign, h, if_true]; exact codiffSelfDualSign_neg_one M hP k htriv
      · simp only [coordinateSign, h, if_false]; exact codiffSelfDualSign_one M hP k htriv
    have e1 : M.codiffSelfDualSign (diagonalCocycle fun i => B.selfDualAdjointCocycle i) k (diagonalFamily fun _ => fun _ _ => 1) = 1 := by
      rw [q2]; exact Finset.prod_eq_one fun i _ => codiffSelfDualSign_one M hP k (hκad i)
    rw [h2]
    refine hs2.trans ?_
    rw [e1, r2, one_mul]
    simp only [hj, Finset.prod_ite_eq', Finset.mem_univ, if_true]

instance instFactAdjointBundleIndex
    [Fact BundlePairAxioms] [Fact CodiffSelfDualSignProperties] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : Fact AdjointIndexFormula := ⟨adjointIndexFormula_holds⟩
end MonopoleEquations
