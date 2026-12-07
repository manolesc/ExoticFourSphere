import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.APrioriEstimates.ExoticSmoothStructureComparisonPath
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DegreeParityCount

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isEquivariantPointwisePerturbation_const {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) :
    IsEquivariantPointwisePerturbation B (fun _ => N t) := by
  refine ⟨⟨fun a => ?_, fun t' a b x hx v => hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v⟩,
    fun t' a x hx g hg v => hN.apply_groupAction_eq t a x hx g hg v⟩
  exact (hN.isSmoothFibreMapFamily.contDiffOn a).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun z hz => ⟨trivial, hz.2⟩)

theorem isSmoothFamily_const (M : CompatibleMetric B) : CompatibleMetric.IsSmoothFamily (fun _ : ℝ => M) := by
  intro a
  exact (M.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2)

theorem isAdmissibleDomain_biUnion (M : CompatibleMetric B) {I : Type} (U : I → Set (Configuration 𝒜 r s V)) (S : Finset I)
    (h : ∀ i, M.IsAdmissibleDomain (U i)) : M.IsAdmissibleDomain {c | ∃ i ∈ S, c ∈ U i} := by
  unfold CompatibleMetric.IsAdmissibleDomain at *
  refine ⟨fun t c c' hc hcfg hg => ?_, fun z hz hcfg => ?_⟩
  · obtain ⟨-, i, hi, hci⟩ := hc
    exact ⟨trivial, i, hi, (IsGaugeInvariantC1Open.mem_of_isGaugeEquivalent (h i) t c c' ⟨trivial, hci⟩ hcfg hg).2⟩
  · obtain ⟨-, i, hi, hzi⟩ := hz
    obtain ⟨K, ε, hε, hK⟩ := IsGaugeInvariantC1Open.exists_nhds_subset (h i) z ⟨trivial, hzi⟩ hcfg
    exact ⟨K, ε, hε, fun z' h1 h2 h3 => ⟨trivial, i, hi, (hK z' h1 h2 h3).2⟩⟩

theorem isCompactModuli_of_isCompactModuliFamily {M : CompatibleMetric B} {c : GaugeFactor r s → ℝ} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}
    {N₁ : 𝒜.LocalFamily (V → EquationFibre r s V)} {U : Set (Configuration 𝒜 r s V)} (h0 : N 0 = N₁)
    (hC : IsCompactModuliFamily (fun _ => M) (fun _ => c) N (univ ×ˢ U) (Icc 0 1)) : M.IsCompactModuli c N₁ U := by
  subst h0
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  refine ⟨fun z hz hz1 hs => ?_, fun z hz => ?_⟩
  · have h1 : z.1 = 0 := hz1
    exact hC.isIrreducible_of_isPerturbedSolution z hz (by rw [h1]; exact hI) (by rw [h1]; exact hs)
  · have hz1 : ∀ n, (z n).1 = 0 := fun n => (hz n).2.1
    obtain ⟨φ, g, z₀, hφ, hg, hz₀, -, hs₀, ht, hconv⟩ := hC.exists_subseq_gauge_tendsto z (fun n =>
      ⟨(hz n).1, by rw [hz1 n]; exact hI, by rw [hz1 n]; exact (hz n).2.2⟩)
    have h0 : z₀.1 = 0 := by
      have : Tendsto (fun n => (z (φ n)).1) atTop (𝓝 (0 : ℝ)) := by
        simp only [hz1]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ht this
    refine ⟨φ, g, z₀, hφ, hg, hz₀, h0, ?_, ht, hconv⟩
    show (M).IsPerturbedSolution c 0 (N 0) z₀.2
    rw [← h0]; exact hs₀

theorem relativeSign_eq_one_or_neg_one (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (z z' : Configuration 𝒜 r s V) :
    M.configurationRelativeSign c N z z' = 1 ∨ M.configurationRelativeSign c N z z' = -1 := by
  unfold CompatibleMetric.configurationRelativeSign
  split_ifs <;> simp
end

end DegreeParityCount
end MonopoleEquations

namespace MonopoleEquations
namespace DegreeParityCount
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

instance instNontrivialModelSpace : Nontrivial RepresentationSpace := by
  unfold RepresentationSpace QuaternionInnerProductSpace
  infer_instance

theorem setOf_prod_mem_univ_prod_eq (U : Set (Configuration 𝒜 2 2 RepresentationSpace)) (t : ℝ) :
    {z | (t, z) ∈ (univ ×ˢ U : Set (ℝ × Configuration 𝒜 2 2 RepresentationSpace))} = U := by
  ext z; simp

theorem exists_hasEquationDegree_odd_of_unique_regular_solution (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hO : bifundamentalDoubletFirstRep.PreservesSpinorOrientation) (hGF : EquationDegreeBasicProperties) (hGH : EquationDegreeHomotopyInvariant) (hDI : EquationDegreeUniqueUpToSign)
    (hne : Nonempty X) (M : CompatibleMetric B) (N₁ : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) (U : Set (Configuration 𝒜 2 2 RepresentationSpace))
    (hind : B.deformationPair.index M.frameGeometry = 0) (hN₁ : IsEquivariantPointwisePerturbation B (fun _ => N₁)) (hU : M.IsAdmissibleDomain U)
    (N : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) (hN : IsEquivariantPointwisePerturbation B N) (h0 : N 0 = N₁)
    (hC : IsCompactModuliFamily (fun _ => M) (fun _ => firstRepCouplings) N (univ ×ˢ U) (Icc 0 1)) (z : Configuration 𝒜 2 2 RepresentationSpace) (hz : z ∈ U)
    (hs : M.IsPerturbedSolution firstRepCouplings 0 (N 1) z) (hirr : M.HasTrivialStabilizer z) (hreg : M.IsRegular firstRepCouplings (N 1) z)
    (huniq : ∀ c ∈ U, M.IsPerturbedSolution firstRepCouplings 0 (N 1) c → M.IsGaugeEquivalent z c) :
    ∃ n, HasEquationDegree M firstRepCouplings N₁ U n ∧ n % 2 = 1 := by
  obtain ⟨n, hn⟩ := (hGF X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hne inferInstance hO M firstRepCouplings N₁ hind hN₁ U hU).1
    (isCompactModuli_of_isCompactModuliFamily h0 hC)
  have hn' : HasEquationDegree ((fun _ : ℝ => M) 0) ((fun _ : ℝ => firstRepCouplings) 0) (N 0)
      {z | (0, z) ∈ (univ ×ˢ U : Set (ℝ × Configuration 𝒜 2 2 RepresentationSpace))} n := by
    show HasEquationDegree M firstRepCouplings (N 0) _ n
    rw [setOf_prod_mem_univ_prod_eq, h0]; exact hn
  obtain ⟨m, hm, hm1⟩ := hGH X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hO (fun _ => M) (fun _ => firstRepCouplings) N (univ ×ˢ U)
    (isSmoothFamily_const M) contDiff_const hind hN hU hC n hn'
  have hm1' : HasEquationDegree M firstRepCouplings (N 1) U m := by
    have := hm1; simp only [setOf_prod_mem_univ_prod_eq] at this; exact this
  have hr := (hGF X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hne inferInstance hO M firstRepCouplings (N 1) hind (isEquivariantPointwisePerturbation_const hN 1) U
    hU).2.2.2.1 0 (fun _ => z) (fun _ => ⟨hz, hs, hirr, hreg⟩) (fun i j _ => Fin.ext (by have := i.2; have := j.2; omega))
    (fun z' hz' hs' => ⟨0, huniq z' hz' hs'⟩)
  replace hr : HasEquationDegree M firstRepCouplings (N 1) U (M.configurationRelativeSign firstRepCouplings (N 1) z z) := by
    simpa [Fin.sum_univ_succ] using hr
  have hmr := hDI X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B M firstRepCouplings (N 1) U m _ hm1' hr
  refine ⟨n, hn, ?_⟩
  rcases relativeSign_eq_one_or_neg_one M firstRepCouplings (N 1) z z with h | h <;> rw [h] at hmr <;> omega

end
end DegreeParityCount
end MonopoleEquations

namespace MonopoleEquations
namespace DegreeParityCount
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem exists_hasEquationDegree_biUnion_emod_two_eq_card (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hO : bifundamentalDoubletFirstRep.PreservesSpinorOrientation) (hGF : EquationDegreeBasicProperties) (hne : Nonempty X) (M : CompatibleMetric B)
    (N₁ : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) {I : Type} (U : I → Set (Configuration 𝒜 2 2 RepresentationSpace)) (P : Finset I)
    (hind : B.deformationPair.index M.frameGeometry = 0) (hN₁ : IsEquivariantPointwisePerturbation B (fun _ => N₁)) (hU : ∀ i, M.IsAdmissibleDomain (U i))
    (hdis : ∀ i j c, M.IsSmoothConfiguration c → c ∈ U i → c ∈ U j → i = j)
    (hodd : ∀ i ∈ P, ∃ n, HasEquationDegree M firstRepCouplings N₁ (U i) n ∧ n % 2 = 1) :
    ∀ S : Finset I, S ⊆ P →
      ∃ d, HasEquationDegree M firstRepCouplings N₁ {c | ∃ i ∈ S, c ∈ U i} d ∧ d % 2 = (S.card : ℤ) % 2 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, (hGF X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hne inferInstance hO M firstRepCouplings N₁ hind hN₁ _
      (isAdmissibleDomain_biUnion M U ∅ hU)).2.1 ?_, by simp⟩
    rintro z ⟨i, hi, -⟩; simp at hi
  | @insert j S hj ih =>
    intro hsub
    obtain ⟨d, hd, hd2⟩ := ih (fun i hi => hsub (Finset.mem_insert_of_mem hi))
    obtain ⟨n, hn, hn2⟩ := hodd j (hsub (Finset.mem_insert_self j S))
    have h1 : {c | ∃ i ∈ S, c ∈ U i} ⊆ {c | ∃ i ∈ insert j S, c ∈ U i} := by
      rintro c ⟨i, hi, hc⟩; exact ⟨i, Finset.mem_insert_of_mem hi, hc⟩
    have h2 : U j ⊆ {c | ∃ i ∈ insert j S, c ∈ U i} := fun c hc => ⟨j, Finset.mem_insert_self j S, hc⟩
    have hdj : ∀ z ∈ {c | ∃ i ∈ S, c ∈ U i}, M.IsSmoothConfiguration z → z ∉ U j := by
      rintro z ⟨i, hi, hzi⟩ hcfg hzj
      exact hj (hdis i j z hcfg hzi hzj ▸ hi)
    have hcv : ∀ z ∈ {c | ∃ i ∈ insert j S, c ∈ U i}, M.IsPerturbedSolution firstRepCouplings 0 N₁ z →
        z ∈ {c | ∃ i ∈ S, c ∈ U i} ∪ U j := by
      rintro z ⟨i, hi, hzi⟩ -
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Or.inr hzi
      · exact Or.inl ⟨i, hi, hzi⟩
    have hadd := ((hGF X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hne inferInstance hO M firstRepCouplings N₁ hind hN₁ _
      (isAdmissibleDomain_biUnion M U (insert j S) hU)).2.2.2.2 {c | ∃ i ∈ S, c ∈ U i} (U j) d n
      (isAdmissibleDomain_biUnion M U S hU) (hU j) h1 h2).2 hdj hcv hd hn
    have hc : ((insert j S).card : ℤ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    rw [hc]
    rcases hadd with h | h
    · exact ⟨d + n, h, by omega⟩
    · exact ⟨d - n, h, by omega⟩

end
end DegreeParityCount

open DegreeParityCount in
theorem degreeParityByLocalCount_holds [Fact EquationDegreeBasicProperties] [Fact EquationDegreeHomotopyInvariant] [Fact EquationDegreeUniqueUpToSign] [Fact BifundamentalRepsPreserveOrientation] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    DegreeParityByLocalCount := by
  intro X _ _ _ _ _ _ _ 𝒜 B hne M N₁ O I _ U P hind hN₁ hO hU hdis hcov hP m hm
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hOr : bifundamentalDoubletFirstRep.PreservesSpinorOrientation := (Fact.out : BifundamentalRepsPreserveOrientation).2.1
  have hGF : EquationDegreeBasicProperties := Fact.out
  have hDI : EquationDegreeUniqueUpToSign := Fact.out
  have hodd : ∀ i ∈ P, ∃ n, HasEquationDegree M firstRepCouplings N₁ (U i) n ∧ n % 2 = 1 := by
    intro i hi
    obtain ⟨N, hN, h0, hC, z, hz, hs, hirr, hreg, huniq⟩ := hP i hi
    exact exists_hasEquationDegree_odd_of_unique_regular_solution hV hOr hGF Fact.out hDI hne M N₁ (U i) hind hN₁ (hU i).1 N hN h0 hC z hz hs hirr hreg
      huniq
  obtain ⟨d, hd, hd2⟩ := exists_hasEquationDegree_biUnion_emod_two_eq_card hV hOr hGF hne M N₁ U P hind hN₁ (fun i => (hU i).1) hdis hodd P
    subset_rfl
  have hD := isAdmissibleDomain_biUnion M U P (fun i => (hU i).1)
  have hsub : {c | ∃ i ∈ P, c ∈ U i} ⊆ O := by
    rintro c ⟨i, -, hc⟩; exact (hU i).2 hc
  have hcv : ∀ z ∈ O, M.IsPerturbedSolution firstRepCouplings 0 N₁ z → z ∈ {c | ∃ i ∈ P, c ∈ U i} := fun z hz hs => hcov z hz hs
  have hexc := (((hGF X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hne inferInstance hOr M firstRepCouplings N₁ hind hN₁ O hO).2.2.2.2
    _ _ m m hD hD hsub hsub).1 hcv).1 hm
  have := hDI X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B M firstRepCouplings N₁ _ m d hexc hd
  omega

instance instFactDegreeCount
    [Fact EquationDegreeBasicProperties] [Fact EquationDegreeHomotopyInvariant] [Fact EquationDegreeUniqueUpToSign] [Fact BifundamentalRepsPreserveOrientation] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact DegreeParityByLocalCount :=
  ⟨degreeParityByLocalCount_holds⟩

end MonopoleEquations
