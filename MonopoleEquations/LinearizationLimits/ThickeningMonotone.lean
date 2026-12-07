import MonopoleEquations.LinearizationLimits.WordCombinationLinearMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem thickeningOfWords_word_castAdd (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) (k : Fin (E.numConstraints + 1)) :
    (thickeningOfWords E m F).word (Fin.castAdd F.length k) = .field := by
  simp [thickeningOfWords]

theorem thickeningOfWords_word_natAdd (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) (j : Fin F.length) :
    (thickeningOfWords E m F).word (Fin.natAdd (E.numConstraints + 1) j) = F.get j := by
  simp [thickeningOfWords]

theorem exists_thickeningOfWords_word_eq_of_subset (E : BlockWeightedExtension V) (m : ℝ) (F F' : List (OperatorWord 𝒜 r s V)) (hF : ∀ w ∈ F, w ∈ F') :
    ∀ i : Fin (thickeningOfWords E m F).numWords, ∃ i' : Fin (thickeningOfWords E m F').numWords, (thickeningOfWords E m F').word i' = (thickeningOfWords E m F).word i := by
  intro i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · exact ⟨Fin.castAdd _ k, by rw [thickeningOfWords_word_castAdd, thickeningOfWords_word_castAdd]⟩
  · obtain ⟨j', hj'⟩ := List.mem_iff_get.1 (hF _ (List.get_mem F j))
    exact ⟨Fin.natAdd _ j', by rw [thickeningOfWords_word_natAdd, thickeningOfWords_word_natAdd, hj']⟩

theorem thickeningOfWords_isAdmissible (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) (hm : 0 < m) (hF : ∀ w ∈ F, w.IsAdmissible B) :
    (thickeningOfWords E m F).IsAdmissible B := by
  refine ⟨hm, fun i => ?_, fun j j' h => ?_, fun j => thickeningOfWords_word_castAdd E m F _⟩
  · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · rw [thickeningOfWords_word_castAdd]; trivial
    · rw [thickeningOfWords_word_natAdd]; exact hF _ (List.get_mem F j)
  · simp only [thickeningOfWords, Fin.ext_iff, Fin.val_castAdd] at h
    exact Fin.ext h

end WordCombinationLinearity
open WordCombinationLinearity

theorem thickening_monotone : ThickeningSurjectiveOfSubset := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP E m F hm hF
  refine ⟨thickeningOfWords_isAdmissible E m F hm hF, by show 0 < E.numConstraints + 1 + F.length; omega, ?_⟩
  intro F' hF' hsub t c τ hE hc
  choose φ hφ using exists_thickeningOfWords_word_eq_of_subset (𝒜 := 𝒜) E m F F' hsub
  refine ⟨fun h u hu hD horth => h u hu hD fun i => ?_, fun h y hy hh hh' => ?_⟩
  · have := horth (φ i)
    rw [hφ i] at this
    exact this
  · obtain ⟨u, hu, ξ, hξ, hY, hH⟩ := h y hy hh hh'
    refine ⟨u, hu, (ξ.1, ∑ i, ξ.2.1 i • EuclideanSpace.single (φ i) (1 : ℝ),
      ∑ i, ξ.2.2 i • EuclideanSpace.single (φ i) (1 : ℝ)), hξ, fun a x hx => ?_, fun a x hx => ?_⟩
    · rw [← hY a hx]
      simp only [StabilizedConfiguration.linearizedFieldEquations, wordCombinationDeriv_zero]
      rw [wordCombination_sum_smul_single_comp (thickeningOfWords E m F) (thickeningOfWords E m F') M c rfl φ hφ ξ.2.2]
      rfl
    · rw [← hH a hx]
      simp only [StabilizedConfiguration.linearizedAdjointEquation, wordCombinationDeriv_zero]
      rw [wordCombination_sum_smul_single_comp (thickeningOfWords E m F) (thickeningOfWords E m F') M c rfl φ hφ ξ.2.1]

instance instFactThickeningMonotone : Fact ThickeningSurjectiveOfSubset := ⟨thickening_monotone⟩

end MonopoleEquations
