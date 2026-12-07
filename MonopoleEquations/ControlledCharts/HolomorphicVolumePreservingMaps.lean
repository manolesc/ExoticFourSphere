import MonopoleEquations.ControlledCharts.DeckInversionNegationSymmetries
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

def IsHolomorphicVolumePreserving (Φ : ComplexTwoSpace → ComplexTwoSpace) : Prop := ∀ u ∈ genericLocus, Φ u ∈ genericLocus ∧ IsHolomorphicWithSignAt Φ 1 u ∧ volumeFormPullback logVolumeDensity Φ u = logVolumeDensity u

lemma isHolomorphicVolumePreserving_of_scaling [Fact LogAbsDetFDerivPullbackProperties] {Φ : ComplexTwoSpace → ComplexTwoSpace} (hM : ∀ u ∈ genericLocus, Φ u ∈ genericLocus) (ha : ∀ u ∈ genericLocus, AnalyticAt ℂ Φ u)
    (c r J : ComplexTwoSpace → ℂ) (hJ : ∀ u ∈ genericLocus, complexDerivDet Φ u = J u) (hc : ∀ u ∈ genericLocus, c u ≠ 0) (σ : Equiv.Perm (Fin 5))
    (hh : ∀ u ∈ genericLocus, ∀ i, ‖logTwoFormCoefficients (Φ u) i‖ = ‖c u‖ * ‖logTwoFormCoefficients u (σ i)‖) (hd : ∀ u ∈ genericLocus, potentialDenominator (Φ u) = r u * potentialDenominator u)
    (hn : ∀ u ∈ genericLocus, ‖c u‖ * ‖J u‖ = ‖r u‖) : IsHolomorphicVolumePreserving Φ := by
  intro u hu
  have hJ0 : complexDerivDet Φ u ≠ 0 := by
    rw [hJ u hu]; intro h0
    have h1 := hn u hu
    rw [h0, norm_zero, mul_zero] at h1
    have h2 : r u = 0 := norm_eq_zero.mp h1.symm
    have := hd u hu
    rw [h2, zero_mul] at this
    exact potentialDenominator_ne_zero (hM u hu) this
  have hol : IsHolomorphicWithSignAt Φ 1 u := Or.inl ⟨rfl, ha u hu, hJ0⟩
  refine ⟨hM u hu, hol, ?_⟩
  have hl := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ 1 u hol).2.2.2 rfl
  unfold volumeFormPullback
  rw [hl.1, hJ u hu]
  exact logVolumeDensity_add_two_mul_logNorm_eq (c u) (r u) (J u) (hc u hu) hu (hM u hu) (sum_norm_sq_eq_of_norm_eq_mul_perm _ _ _ σ (hh u hu)) (hd u hu) (hn u hu)

lemma IsHolomorphicVolumePreserving.comp [Fact LogAbsDetFDerivPullbackProperties] {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} (hΦ : IsHolomorphicVolumePreserving Φ) (hΨ : IsHolomorphicVolumePreserving Ψ) : IsHolomorphicVolumePreserving (Φ ∘ Ψ) := by
  intro u hu
  obtain ⟨m1, h1, p1⟩ := hΨ u hu
  obtain ⟨m2, h2, p2⟩ := hΦ (Ψ u) m1
  have LJ : LogAbsDetFDerivPullbackProperties := Fact.out
  have hol : IsHolomorphicWithSignAt (Φ ∘ Ψ) 1 u := by simpa using LJ.isHolomorphicWithSignAt_comp Φ Ψ 1 1 u h1 h2
  refine ⟨m2, hol, ?_⟩
  rw [(LJ.logAbsDetFDeriv_comp Φ Ψ u (LJ.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Ψ 1 u h1).1 (LJ.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ 1 (Ψ u) h2).1).2 logVolumeDensity]
  show volumeFormPullback logVolumeDensity Φ (Ψ u) + logAbsDetFDeriv Ψ u = logVolumeDensity u
  rw [p2]; exact p1

lemma isHolomorphicVolumePreserving_id [Fact LogAbsDetFDerivPullbackProperties] : IsHolomorphicVolumePreserving id := by
  refine isHolomorphicVolumePreserving_of_scaling (fun u hu => hu) (fun u _ => analyticAt_id) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun u _ => ?_) (fun _ _ => one_ne_zero) (Equiv.refl _) (fun u _ i => by simp) (fun u _ => by simp)
    (fun _ _ => by simp)
  rw [complexDerivDet_eq_of_hasDerivAt differentiableAt_id (hasDerivAt_id' u.1) (hasDerivAt_id' u.2) (hasDerivAt_const u.2 u.1)
    (hasDerivAt_const u.1 u.2)]
  ring

lemma isHolomorphicVolumePreserving_deckInvolution [Fact LogAbsDetFDerivPullbackProperties] : IsHolomorphicVolumePreserving deckInvolution := by
  refine isHolomorphicVolumePreserving_of_scaling (fun u hu => deckInvolution_mem_genericLocus hu) (fun u hu => analyticAt_deckInvolution hu) (fun u => (((1 + u.1) * u.2 - 1) ^ 2)⁻¹)
    (fun u => (((1 + u.1) * u.2 - 1) ^ 4)⁻¹) (fun u => -(((1 + u.1) * u.2 - 1) ^ 2)⁻¹)
    (fun u hu => complexDerivDet_deckInvolution hu) (fun u hu => inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hu.2.2.2)))
    (Equiv.refl _) (fun u hu => norm_logTwoFormCoefficients_deckInvolution hu) (fun u hu => potentialDenominator_deckInvolution hu) (fun u _ => ?_)
  simp only [norm_neg, norm_inv, norm_pow]; ring

lemma isHolomorphicVolumePreserving_inversionSymmetry [Fact LogAbsDetFDerivPullbackProperties] : IsHolomorphicVolumePreserving inversionSymmetry := by
  refine isHolomorphicVolumePreserving_of_scaling (fun u hu => inversionSymmetry_mem_genericLocus hu) (fun u hu => analyticAt_inversionSymmetry hu) (fun u => u.1⁻¹)
    (fun u => (u.1 ^ 2)⁻¹) (fun u => -u.1⁻¹)
    (fun u hu => complexDerivDet_inversionSymmetry hu) (fun u hu => inv_ne_zero hu.1)
    Fin.revPerm (fun u hu => norm_logTwoFormCoefficients_inversionSymmetry hu) (fun u hu => potentialDenominator_inversionSymmetry hu) (fun u _ => ?_)
  simp only [norm_neg, norm_inv, norm_pow]; ring

lemma isHolomorphicVolumePreserving_negationSymmetry [Fact LogAbsDetFDerivPullbackProperties] : IsHolomorphicVolumePreserving negationSymmetry := by
  refine isHolomorphicVolumePreserving_of_scaling (fun u hu => negationSymmetry_mem_genericLocus hu) (fun u hu => analyticAt_negationSymmetry hu) (fun u => ((1 - u.1 * u.2) ^ 2)⁻¹)
    (fun u => -((1 - u.1 * u.2) ^ 4)⁻¹) (fun u => -((1 - u.1 * u.2) ^ 2)⁻¹)
    (fun u hu => complexDerivDet_negationSymmetry hu) (fun u hu => inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hu.2.2.1))))
    (Equiv.refl _) (fun u hu => norm_logTwoFormCoefficients_negationSymmetry hu) (fun u hu => potentialDenominator_negationSymmetry hu) (fun u _ => ?_)
  simp only [norm_neg, norm_inv, norm_pow]; ring

lemma isHolomorphicVolumePreserving_negInversionSymmetry [Fact LogAbsDetFDerivPullbackProperties] : IsHolomorphicVolumePreserving negInversionSymmetry := by
  have : negInversionSymmetry = deckInvolution ∘ (inversionSymmetry ∘ negationSymmetry) := rfl
  rw [this]; exact isHolomorphicVolumePreserving_deckInvolution.comp (isHolomorphicVolumePreserving_inversionSymmetry.comp isHolomorphicVolumePreserving_negationSymmetry)

lemma isHolomorphicVolumePreserving_faceSymmetry [Fact LogAbsDetFDerivPullbackProperties] (D : FourManifoldQuotient.TubeFace) : IsHolomorphicVolumePreserving (BubbleGluing.faceSymmetry D) := by
  cases D
  · exact isHolomorphicVolumePreserving_id
  · exact isHolomorphicVolumePreserving_deckInvolution
  · exact isHolomorphicVolumePreserving_negInversionSymmetry.comp isHolomorphicVolumePreserving_deckInvolution
  · exact isHolomorphicVolumePreserving_negInversionSymmetry
  · exact isHolomorphicVolumePreserving_id
  · exact isHolomorphicVolumePreserving_deckInvolution
  · exact isHolomorphicVolumePreserving_negInversionSymmetry.comp isHolomorphicVolumePreserving_deckInvolution
  · exact isHolomorphicVolumePreserving_negInversionSymmetry

end MonopoleEquations.NegInversionSymmetryInvariance
