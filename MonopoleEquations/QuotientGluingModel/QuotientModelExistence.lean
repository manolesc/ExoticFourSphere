import MonopoleEquations.QuotientGluingModel.TubeMapLocalDiffeomorph
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TorusTubeCoordinates

theorem existsQuotientModel [Fact ExistsQuotientManifoldWithInvolution] [Fact ParameterBoundsHold] [Fact CoverCoordsPropertiesHold] [Fact CoverCoordsInjectiveModLattice] [Fact CoverCoordsLocallySmooth] [Fact LabelSwapIsFold]
    [Fact SwapFixedClassesOnFoldLocus] [Fact LocalDiffeomorphCriteria] : ExistsQuotientModel := by
  intro g hg C
  have hA := (Fact.out : ParameterBoundsHold) g hg
  have hZ := (Fact.out : CoverCoordsPropertiesHold) g hg
  obtain ⟨hE, X, iT, iC, iCl, iS, e, τ, hP, hτs, hτe⟩ := (Fact.out : ExistsQuotientManifoldWithInvolution) g hg
  have hF := (Fact.out : LabelSwapIsFold) g hg
  refine ⟨X, iT, iC, iCl, iS, ⟨?_⟩⟩
  let c : TubularInvolution X :=
    { involution := τ
      tube := tubeMap C e
      involution_involution := by
        intro x
        obtain ⟨i, u, hu, rfl⟩ := hP.exists_eq x
        have hu' : u ∈ g.pieceDomain (swapLabel i) := by rw [pieceDomain_swapLabel]; exact hu
        rw [hτe _ _ hu, hτe _ _ hu']
        rcases i with ⟨p, b⟩
        simp [swapLabel]
      contMDiff_involution := hτs
      involution_eq_self_iff := by
        intro x
        constructor
        · intro hx
          obtain ⟨i, u, hu, rfl⟩ := hP.exists_eq x
          rw [hτe _ _ hu] at hx
          have hR : g.RelAfterSectors (i, u) (swapLabel i, u) :=
            (hP.eq_iff_rel _ _ _ hu _ (by rw [pieceDomain_swapLabel]; exact hu)).1 hx.symm
          obtain ⟨y, a', hya, hR', hy1, hy2⟩ := (Fact.out : SwapFixedClassesOnFoldLocus) g hg (i, u) hu hR
          obtain ⟨θ, hθ⟩ := exists_collarMap_eq_of_isReflection_self C hy2
          let t₁ : Circle := ⟨y.1, mem_sphere_zero_iff_norm.2 hy1⟩
          refine ⟨(t₁, Circle.exp θ), ?_⟩
          have hy : C.coverCoords t₁ θ 0 = y := by
            simp only [FixedCurveCollar.coverCoords, zero_im, zero_re, heightFunction_zero, Real.exp_zero, ofReal_one, one_mul, hθ]
            rfl
          rw [← hy] at hya
          rw [tubeMap_eq_of_hasCoverCoords C hZ hP (by simp) hya]
          exact ((hP.eq_iff_rel _ _ _ hu _ (mem_pieceDomain_of_hasCoverCoords hZ hya)).2 hR').symm
        · rintro ⟨t, rfl⟩
          have := apply_tubeMap_eq_tubeMap_neg C hA hZ hP hF hτe t (z := 0) (by simp)
          rwa [neg_zero] at this
      involution_tube_eq_tube_neg := fun t z hz => apply_tubeMap_eq_tubeMap_neg C hA hZ hP hF hτe t hz
      tube_injOn := injOn_tubeMap C hA hZ hP ((Fact.out : CoverCoordsInjectiveModLattice) g hg)
      tube_isLocalDiffeomorphAt := fun t z hz => isLocalDiffeomorphAt_tubeMap C hA hZ hP ((Fact.out : CoverCoordsLocallySmooth) g hg) t hz }
  exact
    { pieceMap := e
      tubularInvolution := c
      isQuotientPresentation := hP
      isEtaleEquivalence := hE
      involution_pieceMap := hτe
      tube_eq_pieceMap := fun t₁ θ z a hz h => tubeMap_eq_of_hasCoverCoords C hZ hP hz h }

instance instFactGluedModelExists
    [Fact ExistsQuotientManifoldWithInvolution] [Fact ParameterBoundsHold] [Fact CoverCoordsPropertiesHold] [Fact CoverCoordsInjectiveModLattice] [Fact CoverCoordsLocallySmooth] [Fact LabelSwapIsFold] [Fact SwapFixedClassesOnFoldLocus]
    [Fact LocalDiffeomorphCriteria] : Fact ExistsQuotientModel := ⟨existsQuotientModel⟩

end MonopoleEquations.BubbleGluing
