import MonopoleEquations.GaugeRepresentations.WindingClassSliceNormalForm
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BasePointOrbitDistance
open PlanarFieldEquations

theorem eq_zero_of_infinitesimalAction_basePointSpinor_eq_zero (ξ : InfinitesimalGaugeAlgebra 2 2) (h : bifundamentalDoubletFirstRep.infinitesimalAction ξ basePointSpinor = 0) : ξ = 0 := by
  have hb := (QuaternionicRepresentationFacts.firstRepBasePointOrbitMapBijective 1 (Or.inl rfl)).1
  have e : bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor (Pi.single 0 ξ) = bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor 0 := by
    simp only [QuaternionicRepresentation.quaternionicOrbitMap, map_zero]
    simp [Fin.sum_univ_four, h]
  have := congrFun (hb e) 0
  simpa using this

end BasePointOrbitDistance

theorem signClassWellDefined_of_existsSliceOfFreeOrbit [Fact ExistsSliceOfFreeOrbit] : SignClassWellDefined := by
  obtain ⟨δ₁, hδ₁, hsl⟩ := (Fact.out : ExistsSliceOfFreeOrbit) 2 2 PlanarFieldEquations.MatterSpace bifundamentalDoubletFirstRep PlanarFieldEquations.basePointSpinor QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
    BasePointOrbitDistance.eq_zero_of_infinitesimalAction_basePointSpinor_eq_zero (QuaternionicRepresentationFacts.firstRepBasePointStabilizerTrivial 1 (Or.inl rfl))
  refine ⟨min δ₁ (1 / 64), by positivity, 1, le_rfl, fun δ hδ R Φ => ⟨?_, ?_, ?_⟩⟩
  · exact fun w w' hw hw' h h' => BasePointOrbitDistance.hasWindingClass_unique (hδ.trans (min_le_right _ _)) hw hw' h h'
  · exact fun w g hg hu h => BasePointOrbitDistance.hasWindingClass_groupAction hg hu h
  · intro hΦ hR hn
    simp only [div_one] at hn
    by_cases hδ0 : 0 < δ
    · exact BasePointOrbitDistance.hasWindingClass_one_or_neg_one (hsl δ hδ0 (hδ.trans (min_le_left _ _)))
        (by linarith [min_le_right δ₁ (1 / 64)]) hΦ hR hn
    · exfalso
      obtain ⟨g, -, h⟩ := hn 0
      linarith [norm_nonneg (Φ (R * Complex.exp ((0 : ℝ) * Complex.I)) -
        bifundamentalDoubletFirstRep.quaternionMul (PlanarFieldEquations.quaternionExpJ (-(0 : ℝ) / 4)) (bifundamentalDoubletFirstRep.groupAction g PlanarFieldEquations.basePointSpinor))]

instance instFactSignClassWellDefined [Fact ExistsSliceOfFreeOrbit] : Fact SignClassWellDefined := ⟨signClassWellDefined_of_existsSliceOfFreeOrbit⟩

end MonopoleEquations
