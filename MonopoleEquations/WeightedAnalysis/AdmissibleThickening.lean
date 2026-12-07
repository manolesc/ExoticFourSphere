import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

theorem existsAdmissibleThickening_holds [Fact ScaleFunctionsProperties] : ExistsAdmissibleThickening := by
  intro K hK hKO
  obtain ⟨-, -, -, hD, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_puncturedPlane hKO
  have hcl : IsClosed (cthickening δ K) := isClosed_cthickening
  have h0 : (0 : ℂ) ∈ (cthickening δ K)ᶜ := fun h => hsub h rfl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 h0
  have hnorm : ∀ z ∈ cthickening δ K, r ≤ ‖z‖ := by
    intro z hz
    by_contra hlt
    exact hball (by simpa using not_le.1 hlt) hz
  refine ⟨min δ (min r 1 / 8), lt_min hδ (by positivity), ?_, ?_⟩
  · exact (cthickening_mono (min_le_left _ _) K).trans hsub
  · intro z hz
    have hz' : z ∈ cthickening δ K := cthickening_mono (min_le_left _ _) K hz
    have h1 : min ‖z‖ 1 ≤ lengthScale z := (hD z (hsub hz')).2.1
    have h2 : min r 1 ≤ min ‖z‖ 1 := min_le_min_right 1 (hnorm z hz')
    have h3 : min δ (min r 1 / 8) ≤ min r 1 / 8 := min_le_right _ _
    linarith

instance instFactWeightConvexity [Fact ScaleFunctionsProperties] : Fact ExistsAdmissibleThickening := ⟨existsAdmissibleThickening_holds⟩

end MonopoleEquations
