import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationIsometries
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace SeedDomainDegree

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isEquivariantPointwisePerturbation_const {N : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) :
    IsEquivariantPointwisePerturbation B (fun _ => N t) := by
  refine ⟨⟨fun a => ?_, fun t' a b x hx v => hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v⟩,
    fun t' a x hx g hg v => hN.apply_groupAction_eq t a x hx g hg v⟩
  exact (hN.isSmoothFibreMapFamily.contDiffOn a).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun z hz => ⟨trivial, hz.2⟩)

theorem smoothPath_const (M : CompatibleMetric B) : CompatibleMetric.IsSmoothFamily (fun _ : ℝ => M) := by
  intro a
  exact (M.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2)

theorem isGaugeNearModel_mono {J r r' : ℝ} {c : RealFourSpace → FieldSpace} {z : ℂ → FieldSpace} (h : IsGaugeNearModel J r c z) (hr : r ≤ r') :
    IsGaugeNearModel J r' c z := by
  obtain ⟨g, hg, r'', h1, h2⟩ := h
  exact ⟨g, hg, r'', lt_of_lt_of_le h1 hr, h2⟩

theorem conj_transition_eq_of_isDiag (hd : B.HasDiagonalTransitions) :
    ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor 0 (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x := by
  intro a a' x hx
  show GaugeAmbientAlgebra.conjFactor 0 (B.liftedTransition a a' x).2.2 = (B.liftedTransition a a' x).2.2
  rw [hd a a' x hx]
  refine Prod.ext rfl (funext fun c => ?_)
  simp [diagonalGaugeElement, GaugeAmbientAlgebra.conjFactor]

theorem nontrivial_representationSpace : Nontrivial RepresentationSpace := by
  infer_instance

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B}

theorem isCompactModuli_of_isCompactModuliFamily {N Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {O : Set (Configuration 𝒜 2 2 RepresentationSpace)}
    (h : IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun t => N + t • Xe) (univ ×ˢ O) (Icc 0 1)) :
    S.metric.IsCompactModuli firstRepCouplings N O := by
  refine ⟨fun w hw h0 hs => ?_, fun w hw => ?_⟩
  · have h0' : w.1 = 0 := h0
    refine h.isIrreducible_of_isPerturbedSolution w hw (by rw [h0']; exact ⟨le_rfl, zero_le_one⟩) ?_
    show S.metric.IsPerturbedSolution firstRepCouplings 0 (N + w.1 • Xe) w.2
    rw [h0', zero_smul, add_zero]; exact hs
  · have hw' : ∀ n, w n ∈ univ ×ˢ O ∧ (w n).1 ∈ Icc (0 : ℝ) 1 ∧
        S.metric.IsPerturbedSolution firstRepCouplings 0 (N + (w n).1 • Xe) (w n).2 := by
      intro n
      have h0' : (w n).1 = 0 := (hw n).2.1
      refine ⟨(hw n).1, by rw [h0']; exact ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [h0', zero_smul, add_zero]; exact (hw n).2.2
    obtain ⟨φ, g, z₀, hφ, hg, hz₀, hz₀S, hz₀s, ht, hconv⟩ := h.exists_subseq_gauge_tendsto w hw'
    have h1 : z₀.1 = 0 := by
      have hc : Tendsto (fun n => (w (φ n)).1) atTop (𝓝 0) := by
        have : (fun n => (w (φ n)).1) = fun _ => (0 : ℝ) := funext fun n => (hw (φ n)).2.1
        rw [this]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ht hc
    refine ⟨φ, g, z₀, hφ, hg, hz₀, h1, ?_, ht, hconv⟩
    have : S.metric.IsPerturbedSolution firstRepCouplings 0 (N + z₀.1 • Xe) z₀.2 := hz₀s
    rw [h1, zero_smul, add_zero] at this; exact this
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}

theorem degree_positiveClassDomain_ne_zero [Fact DegreeParityByLocalCount] [Fact AdmissibleDomainProperties] [Fact ExistsOrbitTubularNeighborhood]
    {N Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {δ δ₂ J r : ℝ} {I : Type} [Fintype I] {z : I → ℂ → FieldSpace}
    {Xw : I → 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {Re : I → Prop} (hK : T.SolutionCountHypotheses N Xe δ δ₂ J r I z Xw Re)
    (hptNX : IsEquivariantPointwisePerturbation B (fun _ => N + Xe)) (m : ℤ) (hm : HasEquationDegree S.metric firstRepCouplings (N + Xe) (T.positiveClassDomain δ δ₂) m) : m ≠ 0 := by
  classical
  obtain ⟨δ₀, n0, -, htube⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  obtain ⟨δ₃, -, Kc, -, hD⟩ := (Fact.out : AdmissibleDomainProperties) δ₀ n0 htube
  have hD' := hD X 𝒜 B S Ω L ρ T hK.isAdapted
  have hr := hK.radius_lt_and_pos.2
  let U : I → Set (Configuration 𝒜 2 2 RepresentationSpace) := fun i => T.positiveClassDomain δ δ₂ ∩ {c | S.metric.IsSmoothConfiguration c ∧ IsGaugeNearModel J r (T.pullbackConfig c) (z i)}
  let Pf : Finset I := Finset.univ.filter Re
  have hcard : Pf.card = Nat.card {i // Re i} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU : ∀ i, S.metric.IsAdmissibleDomain (U i) ∧ U i ⊆ T.positiveClassDomain δ δ₂ := fun i =>
    ⟨hD'.1 _ _ hK.isAdmissibleDomain_nearSeed_positiveClass.2 (hD'.2.2.1 J r (z i) hK.radius_lt_and_pos.1 (hK.contDiff_model i)), inter_subset_left⟩
  have hsep : ∀ i j c, S.metric.IsSmoothConfiguration c → c ∈ U i → c ∈ U j → i = j := fun i j c hc hi hj =>
    hK.index_eq_of_isGaugeNearModel c i j hc hi.2.2 hj.2.2
  have hcov : ∀ c ∈ T.positiveClassDomain δ δ₂, S.metric.IsPerturbedSolution firstRepCouplings 0 (N + Xe) c → ∃ i ∈ Pf, c ∈ U i := by
    intro c hc hs
    obtain ⟨⟨i0, -⟩⟩ := (Nat.card_pos_iff.mp hK.odd_card_realizable.pos).1
    obtain ⟨i', hRe, hN⟩ := hK.isGaugeNearModel_of_isPerturbedSolution i0 0 ⟨le_rfl, zero_le_one⟩ c hc (by rw [zero_smul, add_zero]; exact hs)
    exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRe⟩, hc, hs.1, isGaugeNearModel_mono hN (by linarith)⟩
  have hcpt : ∀ i, IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun t => N + Xe + t • Xw i) (univ ×ˢ U i) (Icc 0 1) := by
    intro i
    refine ⟨fun w hw ht hs => (hK.isCompactModuliFamily_indexedPath i).isIrreducible_of_isPerturbedSolution w ⟨trivial, hw.2.1⟩ ht hs, fun w hw => ?_⟩
    obtain ⟨φ, g, z₀, hφ, hg, hz₀, hz₀S, hz₀s, ht, hconv⟩ :=
      (hK.isCompactModuliFamily_indexedPath i).exists_subseq_gauge_tendsto w (fun n => ⟨⟨trivial, (hw n).1.2.1⟩, (hw n).2.1, (hw n).2.2⟩)
    have hnear : ∀ k, IsGaugeNearModel J (r / 2) (T.pullbackConfig (w (φ k)).2) (z i) := fun k => by
      obtain ⟨i', -, hN'⟩ := hK.isGaugeNearModel_of_isPerturbedSolution i (w (φ k)).1 (hw (φ k)).2.1 (w (φ k)).2 (hw (φ k)).1.2.1 (hw (φ k)).2.2
      have := hK.index_eq_of_isGaugeNearModel (w (φ k)).2 i' i (hw (φ k)).1.2.2.1 (isGaugeNearModel_mono hN' (by linarith)) (hw (φ k)).1.2.2.2
      subst this; exact hN'
    have hlim := (hD'.2.2.2.2 (fun k => (w (φ k)).2) g z₀.2 (fun k => ⟨(hw (φ k)).1.2.2.1, hg k⟩)
      hz₀s.1 hconv).2.2 J r (r / 2) (z i) hK.radius_lt_and_pos.1 (by linarith) (hK.contDiff_model i) hnear
    exact ⟨φ, g, z₀, hφ, hg, ⟨trivial, hz₀.2, hz₀s.1, hlim⟩, hz₀S, hz₀s, ht, hconv⟩
  have hloc : ∀ i ∈ Pf, ∃ N' : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationSpace), IsEquivariantPointwisePerturbation B N' ∧ N' 0 = N + Xe ∧
      IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) N' (univ ×ˢ U i) (Icc 0 1) ∧ ∃ z₁ ∈ U i, S.metric.IsPerturbedSolution firstRepCouplings 0 (N' 1) z₁ ∧
        S.metric.HasTrivialStabilizer z₁ ∧ S.metric.IsRegular firstRepCouplings (N' 1) z₁ ∧ ∀ c ∈ U i, S.metric.IsPerturbedSolution firstRepCouplings 0 (N' 1) c → S.metric.IsGaugeEquivalent z₁ c := by
    intro i hi
    have hRe : Re i := (Finset.mem_filter.mp hi).2
    obtain ⟨z₁, hz₁, hn₁, hs₁, hirr, hreg, huni⟩ := hK.exists_irreducible_solution_near_model i hRe
    have e1 : N + Xe + (1 : ℝ) • Xw i = N + Xe + Xw i := by rw [one_smul]
    refine ⟨fun t => N + Xe + t • Xw i, hK.isEquivariantPointwisePerturbation_indexedPath i, by simp only [zero_smul, add_zero], hcpt i,
      z₁, ⟨hz₁, hs₁.1, hn₁⟩, ?_, hirr, ?_, fun c hc hs => huni c hc.1 hc.2.2 ?_⟩
    · show S.metric.IsPerturbedSolution firstRepCouplings 0 (N + Xe + (1 : ℝ) • Xw i) z₁
      rw [e1]; exact hs₁
    · show S.metric.IsRegular firstRepCouplings (N + Xe + (1 : ℝ) • Xw i) z₁
      rw [e1]; exact hreg
    · have : S.metric.IsPerturbedSolution firstRepCouplings 0 (N + Xe + (1 : ℝ) • Xw i) c := hs
      rw [e1] at this; exact this
  have hmod := (Fact.out : DegreeParityByLocalCount) X 𝒜 B hK.nonempty S.metric (N + Xe) (T.positiveClassDomain δ δ₂) I U Pf hK.index_eq_zero hptNX hK.isAdmissibleDomain_nearSeed_positiveClass.2
    hU hsep hcov hloc m hm
  obtain ⟨j, hj⟩ := hK.odd_card_realizable
  have hj' : (Pf.card : ℤ) = 2 * j + 1 := by rw [hcard, hj]; push_cast; ring
  rw [hj'] at hmod
  omega
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}

theorem degree_nearSeedDomain_ne_zero [Fact DegreeParityByLocalCount] [Fact AdmissibleDomainProperties] [Fact ExistsOrbitTubularNeighborhood] [Fact EquationDegreeBasicProperties] [Fact EquationDegreeHomotopyInvariant] [Fact EquationDegreeChargeConjDoubling]
    [Fact EquationDegreeUniqueUpToSign] [Fact BifundamentalRepsPreserveOrientation] [Fact RepsHaveConjFactorLift] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    {N Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {δ δ₂ J r : ℝ} {I : Type} [Fintype I] {z : I → ℂ → FieldSpace}
    {Xw : I → 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {Re : I → Prop} (hK : T.SolutionCountHypotheses N Xe δ δ₂ J r I z Xw Re)
    (k : ℤ) (hk : HasEquationDegree S.metric firstRepCouplings N (S.nearSeedDomain δ) k) : k ≠ 0 := by
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hori : bifundamentalDoubletFirstRep.PreservesSpinorOrientation := (Fact.out : BifundamentalRepsPreserveOrientation).2.1
  have hnt : Nontrivial RepresentationSpace := nontrivial_representationSpace
  have hptN : IsEquivariantPointwisePerturbation B (fun _ => N) := by
    have h := isEquivariantPointwisePerturbation_const hK.perturbation_isEquivariant 0
    simp only [zero_smul, add_zero] at h; exact h
  have hptNX : IsEquivariantPointwisePerturbation B (fun _ => N + Xe) := by
    have h := isEquivariantPointwisePerturbation_const hK.perturbation_isEquivariant 1
    simp only [one_smul] at h; exact h
  have eO : ∀ t : ℝ, {c : Configuration 𝒜 2 2 RepresentationSpace | (t, c) ∈ (univ ×ˢ T.positiveClassDomain δ δ₂ : Set (ℝ × Configuration 𝒜 2 2 RepresentationSpace))} = T.positiveClassDomain δ δ₂ := by
    intro t; ext c; simp
  obtain ⟨n, hn⟩ := ((Fact.out : EquationDegreeBasicProperties) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hv B hK.nonempty hnt hori S.metric firstRepCouplings N hK.index_eq_zero hptN
    (T.positiveClassDomain δ δ₂) hK.isAdmissibleDomain_nearSeed_positiveClass.2).1 (isCompactModuli_of_isCompactModuliFamily hK.isCompactModuliFamily_modelPath)
  have hn0 : HasEquationDegree S.metric firstRepCouplings (N + (0 : ℝ) • Xe) {c | ((0 : ℝ), c) ∈ (univ ×ˢ T.positiveClassDomain δ δ₂ : Set (ℝ × Configuration 𝒜 2 2 RepresentationSpace))} n := by
    rw [eO, zero_smul, add_zero]; exact hn
  obtain ⟨m, hmn, hm⟩ := (Fact.out : EquationDegreeHomotopyInvariant) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hv B hori (fun _ => S.metric) (fun _ => firstRepCouplings)
    (fun t => N + t • Xe) (univ ×ˢ T.positiveClassDomain δ δ₂) (smoothPath_const _) contDiff_const hK.index_eq_zero hK.perturbation_isEquivariant hK.isAdmissibleDomain_nearSeed_positiveClass.2 hK.isCompactModuliFamily_modelPath n hn0
  have hm' : HasEquationDegree S.metric firstRepCouplings (N + Xe) (T.positiveClassDomain δ δ₂) m := by
    have h : HasEquationDegree S.metric firstRepCouplings (N + (1 : ℝ) • Xe) {c | ((1 : ℝ), c) ∈ (univ ×ˢ T.positiveClassDomain δ δ₂ : Set (ℝ × Configuration 𝒜 2 2 RepresentationSpace))} m := hm
    rw [eO, one_smul] at h; exact h
  have hm0 := degree_positiveClassDomain_ne_zero hK hptNX m hm'
  obtain ⟨-, hC⟩ := (Fact.out : EquationDegreeChargeConjDoubling) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hv B hK.nonempty hnt hori S.metric firstRepCouplings N hK.index_eq_zero hptN 0 bifundamentalSumConj
    (Fact.out : RepsHaveConjFactorLift).2.1 (conj_transition_eq_of_isDiag hK.isAdapted.admissible.hasDiagonalTransitions) hK.conjPreservesOrientation (fun a x _ v => hK.perturbation_map_bifundamentalSumConj a x v)
  obtain ⟨-, hC2⟩ := hC (S.nearSeedDomain δ) (T.positiveClassDomain δ δ₂) hK.isAdmissibleDomain_nearSeed_positiveClass.1 hK.isAdmissibleDomain_nearSeed_positiveClass.2
  have hsub : T.positiveClassDomain δ δ₂ ⊆ S.nearSeedDomain δ := fun c hc => hc.1
  have hsub2 : {c : Configuration 𝒜 2 2 RepresentationSpace | c.chargeConj 0 bifundamentalSumConj ∈ T.positiveClassDomain δ δ₂} ⊆ S.nearSeedDomain δ := by
    intro c hc
    have h := (hK.chargeConj_swaps_positiveClassDomain _ (hsub hc)).1
    rwa [ChargeConjugationSymmetry.chargeConj_chargeConj (Fact.out : RepsHaveConjFactorLift).2.1] at h
  have hdisj : ∀ c ∈ T.positiveClassDomain δ δ₂, S.metric.IsSmoothConfiguration c → c.chargeConj 0 bifundamentalSumConj ∉ T.positiveClassDomain δ δ₂ := fun c hc _ =>
    ((hK.chargeConj_swaps_positiveClassDomain c (hsub hc)).2.mp hc)
  have hcov : ∀ c ∈ S.nearSeedDomain δ, S.metric.IsPerturbedSolution firstRepCouplings 0 N c → c ∈ T.positiveClassDomain δ δ₂ ∨ c.chargeConj 0 bifundamentalSumConj ∈ T.positiveClassDomain δ δ₂ := by
    intro c hc _
    by_cases h : c ∈ T.positiveClassDomain δ δ₂
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => h ((hK.chargeConj_swaps_positiveClassDomain c hc).2.mpr h'))
  have h2n := hC2 hsub hsub2 hdisj hcov n hn
  rcases (Fact.out : EquationDegreeUniqueUpToSign) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hv B S.metric firstRepCouplings N (S.nearSeedDomain δ) k (2 * n) hk h2n with h | h <;>
    rcases hmn with h' | h' <;> omega
end

end SeedDomainDegree

theorem nearSeedDomain_degree_ne_zero_of_hypotheses [Fact DegreeParityByLocalCount] [Fact AdmissibleDomainProperties] [Fact ExistsOrbitTubularNeighborhood] [Fact EquationDegreeBasicProperties] [Fact EquationDegreeHomotopyInvariant] [Fact EquationDegreeChargeConjDoubling]
    [Fact EquationDegreeUniqueUpToSign] [Fact BifundamentalRepsPreserveOrientation] [Fact RepsHaveConjFactorLift] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : GaugeDegreeNeZero := by
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T N Xe δ δ₂ J r I _ z Xw Re hK k hk
  exact SeedDomainDegree.degree_nearSeedDomain_ne_zero hK k hk

instance instFactSolutionCount
    [Fact DegreeParityByLocalCount] [Fact AdmissibleDomainProperties] [Fact ExistsOrbitTubularNeighborhood] [Fact EquationDegreeBasicProperties] [Fact EquationDegreeHomotopyInvariant] [Fact EquationDegreeChargeConjDoubling]
    [Fact EquationDegreeUniqueUpToSign] [Fact BifundamentalRepsPreserveOrientation] [Fact RepsHaveConjFactorLift] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact GaugeDegreeNeZero := ⟨nearSeedDomain_degree_ne_zero_of_hypotheses⟩

end MonopoleEquations
