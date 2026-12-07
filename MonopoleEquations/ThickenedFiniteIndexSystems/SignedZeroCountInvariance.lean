import MonopoleEquations.ThickenedFiniteIndexSystems.SignedZeroCountTrivialThickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCountInvariance
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem signedZeroCount_zero_eq_signedZeroCount_one (hTE : ExistsTransverseTrivialThickening) (hTV : TrivialThickeningPreservesAdmissibility) (hKT : OrbitZeroSetIsFibredBundleSection) (hDT : BranchedDegreeInvarianceTrivialBundle) (hCS : SignedZeroCountEqSumSigns)
    (hQT : OrbitMapOpenSeparated) (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.IsOrientedIndexZero R)
    (hcpt : IsCompact (𝒢.orbitZeroSetOn (Icc 0 1))) (h0 : 𝒢.IsRegularAt 0) (h1 : 𝒢.IsRegularAt 1) :
    𝒢.signedZeroCount R 0 = 𝒢.signedZeroCount R 1 := by
  obtain ⟨N, σ, O, ε, hN, hε, hOi, hOΩ, hZO, hP, -, hsurj, hK⟩ :=
    hTE X Y L L' G 𝒢 hR.isAdmissible hR.cutoffPerturbable (Icc 0 1) (fun _ => univ) isCompact_Icc hcpt
      (fun _ => univ_mem)
  obtain ⟨-, hV⟩ := hTV X Y L L' G 𝒢 N σ O ε hOi hOΩ hP
  obtain ⟨hTv, -, hTR⟩ := hV hR.isAdmissible
  obtain ⟨hTo, hTs⟩ := hTR R hR.invariantOrientation
  obtain ⟨hT2, K, hk1, hKz⟩ := hKT (X × RealCoordinateSpace N) Y L L' G (𝒢.trivialThickening σ O ε) hTv N (trivialThickeningOrientation R N)
    (fun z => z.2.2) hN hTo (fun z hz => hsurj z hz.1)
    ((contDiff_snd.comp contDiff_snd).contDiffOn) (fun _ _ _ _ => rfl)
  have := hT2
  have hKz' : ∀ (z : ℝ × X × RealCoordinateSpace N) (hz : z ∈ (𝒢.trivialThickening σ O ε).zeroSet),
      K.time ⟨_, z, hz, rfl⟩ = z.1 ∧ (∀ i, K.localSection i ⟨_, z, hz, rfl⟩ = z.2.2) ∧
      ∃ v : RealCoordinateSpace N →L[ℝ] X × RealCoordinateSpace N, (𝒢.trivialThickening σ O ε).IsKernelBasisModOrbit z.1 z.2 v ∧
        (𝒢.trivialThickening σ O ε).orientationSign (trivialThickeningOrientation R N) z.1 z.2 v = 1 ∧
        K.sliceDetFDeriv (K.chartIndexAt ⟨_, z, hz, rfl⟩) ⟨_, z, hz, rfl⟩ =
          (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det := by
    intro z hz
    obtain ⟨a, b, v, c, d, e⟩ := hKz z hz
    refine ⟨a, b, v, c, d, ?_⟩
    have hf : fderiv ℝ (fun x : X × RealCoordinateSpace N => (fun z : ℝ × X × RealCoordinateSpace N => z.2.2) (z.1, x)) z.2 =
        ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) := fderiv_snd
    rw [e, hf]
  obtain ⟨K₀, hK₀c, hK₀s, hK₀r⟩ := hK 0 hε
  have hqT := hQT (X × RealCoordinateSpace N) Y L L' G (𝒢.trivialThickening σ O ε) hTv
  have hMc : IsCompact (zeroMultisection K).perturbedZeros := by
    rw [Subtype.isCompact_iff]
    convert hK₀c.image hqT.2.1 using 1
    ext b
    constructor
    · rintro ⟨⟨_, z, hz, rfl⟩, ⟨ht, v, hv, hs⟩, rfl⟩
      obtain ⟨h1, h2, -⟩ := hKz' z hz
      have hv' : v = 0 := Multiset.mem_singleton.1 hv
      subst hv'
      rw [h1] at ht
      rw [h2, add_zero] at hs
      obtain ⟨g, hg⟩ := hK₀r z ⟨hz, ht⟩ (by rw [hs, norm_zero])
      exact ⟨_, hg, ((hqT.2.2.1 z (z.1, 𝒢.action z.1 g z.2.1, z.2.2)).2 ⟨rfl, g, rfl⟩).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨hwz, hwt⟩, hw0⟩ := hK₀s hw
      obtain ⟨h1, h2, -⟩ := hKz' w hwz
      refine ⟨⟨_, w, hwz, rfl⟩, ⟨by rw [h1]; exact hwt, 0, Multiset.mem_singleton_self 0, ?_⟩, rfl⟩
      rw [h2, add_zero]
      exact norm_le_zero_iff.1 hw0
  have e0 := isRegularSlice_and_signedZeroCount_eq_of_trivialThickening hQT hCS 𝒢 R hR σ O hε hOΩ hZO hTv K hKz' hTs ⟨le_rfl, zero_le_one⟩ h0
  have e1 := isRegularSlice_and_signedZeroCount_eq_of_trivialThickening hQT hCS 𝒢 R hR σ O hε hOΩ hZO hTv K hKz' hTs ⟨zero_le_one, le_rfl⟩ h1
  rw [← e0.2, ← e1.2]
  exact hDT N _ K hk1 (zeroMultisection K) hMc (fun _ _ _ v hv => Multiset.mem_singleton.1 hv) e0.1 e1.1

end SignedZeroCountInvariance

theorem signedZeroCountCobordismInvariant_holds [Fact ExistsTransverseTrivialThickening] [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitZeroSetIsFibredBundleSection] [Fact BranchedDegreeInvarianceTrivialBundle] [Fact SignedZeroCountEqSumSigns]
    [Fact OrbitMapOpenSeparated] : SignedZeroCountCobordismInvariant := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hR hc h0 h1
  exact SignedZeroCountInvariance.signedZeroCount_zero_eq_signedZeroCount_one Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out 𝒢 R hR hc h0 h1

instance instFactSignedZeroCountCobordismInvariant
    [Fact ExistsTransverseTrivialThickening] [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitZeroSetIsFibredBundleSection] [Fact BranchedDegreeInvarianceTrivialBundle] [Fact SignedZeroCountEqSumSigns]
    [Fact OrbitMapOpenSeparated] : Fact SignedZeroCountCobordismInvariant := ⟨signedZeroCountCobordismInvariant_holds⟩

end MonopoleEquations
