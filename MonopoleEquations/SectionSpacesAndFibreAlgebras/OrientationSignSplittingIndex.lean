import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignAlgebraicIndex
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

def linearEquivProdOfSplitting {S SY SL : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] (pL : S →ₗ[ℝ] SL) (pY : S →ₗ[ℝ] SY) (iL : SL →ₗ[ℝ] S)
    (iY : SY →ₗ[ℝ] S) (hsplit : ∀ w, iL (pL w) + iY (pY w) = w) (hpiL : ∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0)
    (hpiY : ∀ y, pY (iY y) = y ∧ pL (iY y) = 0) : S ≃ₗ[ℝ] SY × SL :=
  LinearEquiv.ofLinear (pY.prod pL) (iY.coprod iL)
    (LinearMap.ext fun p => by
      simp [(hpiY p.1).1, (hpiY p.1).2, (hpiL p.2).1, (hpiL p.2).2])
    (LinearMap.ext fun w => by
      show iY (pY w) + iL (pL w) = w
      rw [add_comm]; exact hsplit w)

theorem index_gaugeSystemOperator_eq_deformationPair [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact EllipticRegularityBootstrap] [Fact DeformationOperatorProperties] [Fact FibreAlgebraOperationsContinuousLinear]
    (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem) (hg : 𝒟.IsGeometric 𝒮) (k : ℕ) (hk : 7 ≤ k)
    (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2))
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    index (𝒢.deformationOperator t x) = B.deformationPair.index (𝒟.metric t).frameGeometry := by
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 hg
  rw [((Fact.out : LevelCompletionFiniteIndex) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR).2.1 t t x (𝒮.configScale.toCompletedLevel (k + 1) 0)]
  obtain ⟨-, -, -, -, -, hDF, hδ⟩ := ((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR).2.2.2.2 t 0
  have hb := (((Fact.out : EllipticRegularityBootstrap) _ _ _ _ _ 𝒮 hV k hk J).2.2 t 0).2.2.2
  unfold ParametrizedGaugeSystem.deformationOperator
  rw [hDF, hδ, hb]
  obtain ⟨-, T, Ts, pL, pY, iL, iY, hT, -, -, hdef, hpLT, hpYT, -, -, -, -, -, -, -, hsplit, hpiL, hpiY⟩ :=
    (Fact.out : DeformationOperatorSplitting) X 𝒜 r s V P hP B 𝒟 𝒮 hg t 0
  have hc : (𝒮.linearizedEquation t 0).prod (𝒮.sliceOperator t 0) = (linearEquivProdOfSplitting pL pY iL iY hsplit hpiL hpiY).toLinearMap ∘ₗ T := by
    rw [← hpLT, ← hpYT]; rfl
  rw [hc, algebraicIndex_linearEquiv_comp]
  exact (algebraicIndex_eq_deformationPair_index hP B (𝒟.metric t) (𝒟.coupling t) _ (((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 𝒮 hg t).1 0) T
    hdef).1

end
end DeformationOrientationSign
end MonopoleEquations
