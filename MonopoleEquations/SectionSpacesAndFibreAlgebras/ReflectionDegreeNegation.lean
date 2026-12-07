import MonopoleEquations.SectionSpacesAndFibreAlgebras.ReflectionRelativeSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ReflectionDegreeFlip
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem relativeSign_mul_self {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (S T : E →L[ℝ] F) :
    relativeSign S T * relativeSign S T = 1 := by
  rcases relativeSign_eq_one_or_eq_neg_one S T with h | h <;> rw [h] <;> norm_num

theorem isOrientedIndexZero_comp_of_isFiniteRank (hR : RelativeSignCalculus) (hC : ApproximableIsClosedIdeal) {ρ : (Y × L') × RealCoordinateSpace 0 →L[ℝ] (Y × L') × RealCoordinateSpace 0}
    (hρI : ρ.IsInvertible) (hfin : IsFiniteRank (ρ - 1)) {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
    (h : 𝒢.IsOrientedIndexZero R) : 𝒢.IsOrientedIndexZero (fun t => ρ ∘L R t) := by
  obtain ⟨hv, hadm, ⟨hcont, hinv, hgauge⟩⟩ := h
  refine ⟨hv, hadm, ⟨continuousOn_const.clm_comp hcont, fun t x hx => ?_, fun t x g hx => ?_⟩⟩
  · obtain ⟨hI, hK⟩ := hinv t x hx
    refine ⟨hρI.comp hI, ?_⟩
    have := (hC X ((Y × L') × RealCoordinateSpace 0) ((Y × L') × RealCoordinateSpace 0)).2.1 _ _ hK (isFiniteRankLimit_neg hC (isFiniteRankLimit_comp_sub_of_isFiniteRank hC hfin (R t)))
    convert this using 1
    abel
  · set a := 𝒢.configurationAction g
    set b := ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))
    have hU1 : relativeSign (R t) (conjugate a b (R t)) = 1 := hgauge t x g hx
    have hS := (hinv t x hx).1
    have hS' := hρI.comp hS
    have hU := isInvertible_conjugate a b hS
    have hU' := isInvertible_conjugate a b hS'
    have hS'S : IsFiniteRankLimit (ρ ∘L R t - R t) := isFiniteRankLimit_comp_sub_of_isFiniteRank hC hfin (R t)
    have hSS' := isFiniteRankLimit_sub_comm hC hS'S
    have hUS : IsFiniteRankLimit (conjugate a b (R t) - R t) := isFiniteRankLimit_sub_of_relativeSign_eq_one hC hS hU1
    have hU'U : IsFiniteRankLimit (conjugate a b (ρ ∘L R t) - conjugate a b (R t)) := isFiniteRankLimit_conjugate_sub_conjugate hC a b hS'S
    have hU'S : IsFiniteRankLimit (conjugate a b (ρ ∘L R t) - R t) := isFiniteRankLimit_sub_trans hC hUS hU'U
    have hU'S' : IsFiniteRankLimit (conjugate a b (ρ ∘L R t) - ρ ∘L R t) := isFiniteRankLimit_sub_trans hC hSS' hU'S
    have R2 := (hR X ((Y × L') × RealCoordinateSpace 0)).2.1
    have e1 := (R2 _ _ _ hS' hS hU' hSS' hU'S').1
    have e2 := (R2 _ _ _ hS hU hU' hUS hU'S).1
    have e3 := ((hR X ((Y × L') × RealCoordinateSpace 0)).2.2 _ _ hS hS' hS'S).2.1 X ((Y × L') × RealCoordinateSpace 0) a b
    have e4 := (R2 _ _ _ hS hS' hS' hS'S hS'S).2
    show relativeSign (ρ ∘L R t) (conjugate a b (ρ ∘L R t)) = 1
    rw [e1, e2, e3, e4, hU1, one_mul, relativeSign_mul_self]

theorem hasDeg_comp_neg_of_compactPerturbationSign_eq_neg_one (hD : DegreeNaturalityUnderIso) (hB : DegreeWellDefined) (hR : RelativeSignCalculus) (hC : ApproximableIsClosedIdeal) (hSA : SignIsLocallyConstantHom)
    {ρ : (Y × L') × RealCoordinateSpace 0 →L[ℝ] (Y × L') × RealCoordinateSpace 0} (hρI : ρ.IsInvertible) (hfin : IsFiniteRank (ρ - 1))
    (hsg : compactPerturbationSign ρ = -1) {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} (h : 𝒢.IsOrientedIndexZero R) (t : ℝ) (n : ℤ)
    (hn : 𝒢.HasDegree R t n) : 𝒢.HasDegree (fun t => ρ ∘L R t) t (-n) := by
  have h' := isOrientedIndexZero_comp_of_isFiniteRank 𝒢 hR hC hρI hfin h
  by_cases hΩ : ∃ x, (t, x) ∈ 𝒢.domain
  · obtain ⟨x, hx⟩ := hΩ
    have hS := (h.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t x hx).1
    have iso : 𝒢.IsAffineIsoAt t 𝒢 t (.refl ℝ X) 0 (.refl ℝ Y) (.refl ℝ L') :=
      ⟨fun g => ⟨g, by simp, by simp⟩, fun g => ⟨g, by simp, by simp⟩, by simp, by simp, by simp⟩
    have := hD X Y L L' G 𝒢 R h X Y L L' G 𝒢 (fun t => ρ ∘L R t) h' t t (.refl ℝ X) 0 (.refl ℝ Y)
      (.refl ℝ L') n iso hn
    have hcj : conjugate (.refl ℝ X) (((ContinuousLinearEquiv.refl ℝ Y).prodCongr (.refl ℝ L')).prodCongr
        (.refl ℝ (RealCoordinateSpace 0))) (R t) = R t := by
      ext v <;> simp [conjugate]
    rw [hcj] at this
    have hS' := hρI.comp hS
    have hS'S : IsFiniteRankLimit (ρ ∘L R t - R t) := isFiniteRankLimit_comp_sub_of_isFiniteRank hC hfin (R t)
    have e4 := ((hR X ((Y × L') × RealCoordinateSpace 0)).2.1 _ _ _ hS hS' hS' hS'S hS'S).2
    have hr : relativeSign (R t) (ρ ∘L R t) = -1 := by
      obtain ⟨e, he⟩ := hS
      have hinv : (R t).inverse = (e.symm : (Y × L') × RealCoordinateSpace 0 →L[ℝ] X) := by
        rw [← he]; exact ContinuousLinearMap.inverse_equiv e
      have hcj2 : (R t).inverse ∘L (ρ ∘L R t) = conjugate e.symm e.symm ρ := by
        rw [hinv, ← he]; ext v; simp [conjugate]
      have hρG : ρ ∈ invertibleCompactPerturbations ((Y × L') × RealCoordinateSpace 0) := ⟨hρI, (hC ((Y × L') × RealCoordinateSpace 0) ((Y × L') × RealCoordinateSpace 0) ((Y × L') × RealCoordinateSpace 0)).1 _ hfin⟩
      have := ((hSA ((Y × L') × RealCoordinateSpace 0)).2.2.2.1 X e.symm ρ hρG).2
      rw [relativeSign, hcj2, this, hsg]
    simpa [e4, hr] using this
  · have hZ : 𝒢.zeroSetOn {t} = ∅ := by
      ext z
      simp only [zeroSetOn, zeroSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hz, -⟩, rfl⟩
      exact hΩ ⟨z.2, hz⟩
    have h0 := (hB X Y L L' G 𝒢 R h t).2.1 hZ
    have hn0 : n = 0 := (hB X Y L L' G 𝒢 R h t).2.2.1 n 0 hn h0
    subst hn0
    simpa using (hB X Y L L' G 𝒢 _ h' t).2.1 hZ
end ReflectionDegreeFlip
end MonopoleEquations
