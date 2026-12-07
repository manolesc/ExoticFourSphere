import MonopoleEquations.ThickenedFiniteIndexSystems.AffineTransportLinearization
import MonopoleEquations.ThickenedFiniteIndexSystems.AffineTransportConjugateSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

open DegreeAffineTransport in
theorem degreeNaturalityUnderIso_holds [Fact DegreeWellDefined] [Fact ExistsRegularLinearPerturbation] [Fact SignedZeroCountEqSumSigns] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility]
    [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact OrbitMapOpenSeparated] : DegreeNaturalityUnderIso := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hR X₂ _ _ _ Y₂ _ _ _ L₂ _ _ _ L₂' _ _ _ G₂ _
    𝒢₂ R₂ hR₂ t t₂ a x₀ b c n hiso hdeg
  have hDB := (Fact.out : DegreeWellDefined) X Y L L' G 𝒢 R hR t
  have hcpt : IsCompact (𝒢.orbitZeroSetOn {t}) := hDB.2.2.2.1.2 ⟨n, hdeg⟩
  obtain ⟨σ, O, hO, hOi, hOΩ, hZO, hσs, hσe, hσc, hfc, hfr⟩ :=
    (Fact.out : ExistsRegularLinearPerturbation) X Y L L' G 𝒢 R hR t hcpt
  have hn : n = (𝒢.linearPerturbationAt t σ O).signedZeroCount (fun _ => R t) 1 :=
    hDB.2.2.1 _ _ hdeg (hDB.2.2.2.2.2 σ O hO hOi hOΩ hZO hσs hσe hσc hfc hfr)
  have hF1 := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hR.isAdmissible).2.2.2.2 t σ O hO hOi hOΩ hσs hσe hσc
  have hG1 : (𝒢.linearPerturbationAt t σ O).IsOrientedIndexZero (fun _ => R t) := ⟨hF1.1, hF1.2.1 hR.cutoffPerturbable, hF1.2.2.1 0 R hR.invariantOrientation⟩
  have hσc2 := isFiniteRankLimit_fderiv_transportedPerturbation (a := a) (x₀ := x₀) (b := b) (Fact.out : ApproximableIsClosedIdeal) hO hσs hσc
  have hF2 := ((Fact.out : OperationsPreserveAdmissibility) X₂ Y₂ L₂ L₂' G₂ 𝒢₂ hR₂.isAdmissible).2.2.2.2 t₂ (transportedPerturbation a x₀ b σ)
    (transportedDomain a x₀ O) (isOpen_transportedDomain hO) (action_mem_transportedDomain hiso hOi) (mem_domain_of_mem_transportedDomain hiso hOΩ) (contDiffOn_transportedPerturbation hσs)
    (transportedPerturbation_equivariant hiso hσe) hσc2
  have hG2 : (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).IsOrientedIndexZero (fun _ => R₂ t₂) :=
    ⟨hF2.1, hF2.2.1 hR₂.cutoffPerturbable, hF2.2.2.1 0 R₂ hR₂.invariantOrientation⟩
  obtain ⟨m, x, hxZ, hxd, hxc⟩ := exists_zero_orbit_representatives (𝒢.linearPerturbationAt t σ O) 1
    (fun z z' h => (((Fact.out : OrbitMapOpenSeparated) X Y L L' G _ hF1.1).2.2.1 z z').1 h) hfr.1
  have hxO : ∀ i, x i ∈ O := fun i => ((mem_zeroSet_linearPerturbationAt_iff 1 (x i)).1 (hxZ i)).1
  have hsurj : ∀ i, Function.Surjective ((𝒢.linearPerturbationAt t σ O).linearizedEquation 1 (x i)) := fun i => hfr.2 _ (hxZ i)
  have hC1 := ((Fact.out : SignedZeroCountEqSumSigns) X Y L L' G _ _ hG1 1).2 m x (fun i => ⟨hxZ i, hsurj i⟩) hxd hxc
  have hC2 := ((Fact.out : SignedZeroCountEqSumSigns) X₂ Y₂ L₂ L₂' G₂ _ _ hG2 1).2 m (fun i => a (x i) + x₀)
    (fun i => ⟨(affine_mem_zeroSet_transport_iff hiso hOΩ 1 (x i)).2 (hxZ i),
      surjective_linearizedEquation_transport hiso hR.isAdmissible hO hOΩ hσs 1 (hxO i) (hsurj i)⟩)
    (fun i j g₂ h => by
      obtain ⟨g, hg, -⟩ := hiso.exists_intertwining_of_target g₂
      have h' : a (x j) + x₀ = a (𝒢.action t g (x i)) + x₀ := h.trans (hg _)
      exact hxd i j g (a.injective (add_right_cancel h')))
    (fun y hy => by
      have hz1 : (1, affineInverse a x₀ y) ∈ (𝒢.linearPerturbationAt t σ O).zeroSet :=
        (affine_mem_zeroSet_transport_iff hiso hOΩ 1 _).1 (by rwa [apply_affineInverse_add])
      obtain ⟨i, g, hg⟩ := hxc _ hz1
      have hg' : affineInverse a x₀ y = 𝒢.action t g (x i) := hg
      obtain ⟨g₂, hg₂, -⟩ := hiso.exists_intertwining_of_source g
      refine ⟨i, g₂, ?_⟩
      show y = 𝒢₂.action t₂ g₂ (a (x i) + x₀)
      rw [hg₂, ← hg', apply_affineInverse_add])
  have hW1 := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G _ hF1.1).1
  have hW2 := ((Fact.out : OperationsPreserveAdmissibility) X₂ Y₂ L₂ L₂' G₂ _ hF2.1).1
  have hK1 := ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G _ hW1 _ isCompact_Icc).1.1 hfc
  have hfc2 := ((Fact.out : OrbitZeroSetCompactIffCompactLift) X₂ Y₂ L₂ L₂' G₂ _ hW2 _ isCompact_Icc).1.2
    (exists_compact_orbit_cover_transport hiso hOΩ _ hK1)
  have hdeg2 := ((Fact.out : DegreeWellDefined) X₂ Y₂ L₂ L₂' G₂ 𝒢₂ R₂ hR₂ t₂).2.2.2.2.2 (transportedPerturbation a x₀ b σ)
    (transportedDomain a x₀ O) (isOpen_transportedDomain hO) (action_mem_transportedDomain hiso hOi) (mem_domain_of_mem_transportedDomain hiso hOΩ) (mem_transportedDomain_of_mem_zeroSet hiso hZO)
    (contDiffOn_transportedPerturbation hσs) (transportedPerturbation_equivariant hiso hσe) hσc2 hfc2 hC2.1
  rw [hC2.2] at hdeg2
  convert hdeg2 using 1
  rw [hn, hC1.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hΩ1 : (1, x i) ∈ (𝒢.linearPerturbationAt t σ O).domain := ⟨trivial, hxO i⟩
  have hΩ2 : (1, a (x i) + x₀) ∈ (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).domain :=
    ⟨trivial, by simp [transportedDomain, hxO i]⟩
  obtain ⟨hRi, hc1⟩ := hG1.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub 1 (x i) hΩ1
  obtain ⟨hR2i, hc2⟩ := hG2.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub 1 _ hΩ2
  have hT1 := (((Fact.out : SignedZeroCountEqSumSigns) X Y L L' G _ _ hG1 1).1 (x i) 1 (hxZ i) (hsurj i)).1
  rw [deformationOperator_transport_eq_conjugate hiso hR.isAdmissible hO hOΩ hσs 1 (hxO i)] at hc2 ⊢
  exact (relativeSign_conjugate_eq_mul (Fact.out : RelativeSignCalculus) (Fact.out : ApproximableIsClosedIdeal) a _ (R t) _ (R₂ t₂) hRi hT1 hR2i
    hc1 hc2).symm

instance instFactDegreeInvariantUnderIso
    [Fact DegreeWellDefined] [Fact ExistsRegularLinearPerturbation] [Fact SignedZeroCountEqSumSigns] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] [Fact RelativeSignCalculus]
    [Fact ApproximableIsClosedIdeal] [Fact OrbitMapOpenSeparated] : Fact DegreeNaturalityUnderIso := ⟨degreeNaturalityUnderIso_holds⟩

end MonopoleEquations
