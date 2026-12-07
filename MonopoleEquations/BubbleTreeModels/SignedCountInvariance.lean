import MonopoleEquations.BubbleTreeModels.PerturbedZerosCompactness
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open EndZerosCompactness

theorem signedCountInvariance [Fact ChartIndependentSignAndContinuity] [Fact BranchedDegreeInvariance] [Fact SmoothApproximationOfSections] [Fact ExistsWeightedPullbackMultisection] [Fact ExistsSpanningMultisections]
    [Fact VolumeVanishingParametersEqZero] : SignedCountInvariance := by
  intro r Y _ _ _ K α E _ _ _ R ι ε Λ hD h0 h1
  classical
  let L0 := {l : ℝ × StandardInnerSpace r × (∀ a, E a) // l ∈ Λ ∧ l.2.1 = 0 ∧ l.1 ∈ Icc (0 : ℝ) 1}
  choose a n Ms O ρ η hρ hO hspan hη0 hη1 hη using fun l : L0 =>
    exists_spanning_multisections_of_section_eq_zero hD l.1 l.2.1 l.2.2.1 l.2.2.2
  obtain ⟨s, c, hc, hcov⟩ := exists_finset_cover_of_norm_section_lt hD (fun l : L0 => l.1)
    (fun l hl hl0 ht => ⟨⟨l, hl, hl0, ht⟩, rfl⟩) a ρ η hρ hη
  choose gs δ hgsec hgsm hδ hgδ using fun a' =>
    (Fact.out : SmoothApproximationOfSections) r Y K (E a') (R a') (ι a') (hD.isAssociatedSection a') (hD.continuousOn a')
  obtain ⟨N, hN, d, A, cs, cc, hdim, hdimΛ⟩ := hD.exists_lowerDimensional_parametrization
  have hbad := volume_spanningZeroParams_eq_zero_of_countable (fun j : (Σ l : s, Fin (n l.1)) => E (a j.1.1)) (fun j => R (a j.1.1))
    (fun j => Ms j.1.1 j.2) N d A cs (fun n x j => cc n x (a j.1.1)) (fun n => (hdim n).1)
    (fun n => (hdim n).2.1) (fun n j => (hdim n).2.2 (a j.1.1))
  obtain ⟨w, hwbad, hwsmall⟩ := exists_notMem_sum_abs_lt_of_volume_eq_zero _ hbad (min c ε) (lt_min hc hD.threshold_pos)
  obtain ⟨η', hη'0, hη'1, hη'le⟩ := exists_pos_lt_half_le_of_finset s η (fun l => ⟨hη0 l, hη1 l⟩)
  obtain ⟨χ, hχsm, hχ01, hχ0, hχ1, hχη⟩ := exists_smooth_bump_eq_one_on_Icc η' hη'0 hη'1
  obtain ⟨ms, hms⟩ := (Fact.out : ExistsWeightedPullbackMultisection) r Y K (Σ l : s, Fin (n l.1))
    (fun j => E (a j.1.1)) (fun j => R (a j.1.1)) (fun j => Ms j.1.1 j.2)
    (fun j => gs (a j.1.1)) (fun j y => χ (K.time y) * w j) (fun j => hgsec _) (fun j => hgsm _)
    (fun j => isSmoothFamily_comp_time K (fun x => χ x * w j) (hχsm.mul contDiff_const))
  refine (Fact.out : BranchedDegreeInvariance) r Y K ms ?_ ?_ h0 h1
  · exact isCompact_perturbedZeros_of_not_mem_spanningZeroParams hD (fun l : L0 => l.1) a n Ms O ρ η hspan hO s c hcov gs δ hδ hgδ N d A cs cc
      hdimΛ w hwbad hwsmall η' hη'le χ hχsm.continuous hχ01 hχη ms hms
  · intro i y hy u hu
    obtain ⟨v, -, rfl⟩ := (hms i y u).1 hu
    rcases hy with hy | hy <;> simp [hy, hχ0, hχ1]

instance instFactEnds
    [Fact ChartIndependentSignAndContinuity] [Fact BranchedDegreeInvariance] [Fact SmoothApproximationOfSections] [Fact ExistsWeightedPullbackMultisection] [Fact ExistsSpanningMultisections]
    [Fact VolumeVanishingParametersEqZero] : Fact SignedCountInvariance := ⟨signedCountInvariance⟩

end MonopoleEquations
