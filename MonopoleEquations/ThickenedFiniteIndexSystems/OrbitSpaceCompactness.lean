import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace OrbitSpaceCompactness
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem domain_restrictDomain_empty : (𝒢.restrictDomain ∅).domain = ∅ := by simp [ParametrizedGaugeSystem.restrictDomain]

theorem isAdmissible_restrictDomain_empty (h : 𝒢.IsWeaklyAdmissible) : (𝒢.restrictDomain ∅).IsAdmissible where
  act_one := h.action_one
  act_mul := h.action_mul
  act_sub_act := h.action_sub_action
  contDiff_act_zero := h.contDiff_action_zero
  exp_zero := h.expMap_zero
  contDiff_act_exp := h.contDiff_action_expMap
  contDiff_equationAction_exp := h.contDiff_equationAction_expMap
  isOpen_domain := by rw [domain_restrictDomain_empty]; exact isOpen_empty
  act_mem_domain := fun t x g hx => by rw [domain_restrictDomain_empty] at hx; simp at hx
  contDiffOn_equation := fun z hz => by rw [domain_restrictDomain_empty] at hz; simp at hz
  equation_act := fun t x g hx => by rw [domain_restrictDomain_empty] at hx; simp at hx
  continuousOn_gaugeFixing := fun z hz => by rw [domain_restrictDomain_empty] at hz; simp at hz
  gaugeFixing_act := fun t x g v hx => by rw [domain_restrictDomain_empty] at hx; simp at hx
  isInvertible_gaugeFixing_comp_infinitesimalAction := fun t x hx => by rw [domain_restrictDomain_empty] at hx; simp at hx
  isFiniteIndex_deformationOperator := fun t x hx => by rw [domain_restrictDomain_empty] at hx; simp at hx
  actsTrivially_of_act_eq_self := fun t x g hx => by rw [domain_restrictDomain_empty] at hx; simp at hx
  exists_subseq_eq_mul_exp_of_tendsto_act := fun z g z₀ y hz₀ => by rw [domain_restrictDomain_empty] at hz₀; simp at hz₀

theorem isOpenMap_continuous_toOrbitSpace_and_fibers [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] (hQ : OrbitMapOpenSeparated)
    (h : 𝒢.IsWeaklyAdmissible) :
    IsOpenMap 𝒢.toOrbitSpace ∧ Continuous 𝒢.toOrbitSpace ∧
    (∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2) ∧
    (SecondCountableTopology X → SecondCountableTopology 𝒢.OrbitSpace) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hQ X Y L L' G (𝒢.restrictDomain ∅) (isAdmissible_restrictDomain_empty 𝒢 h)
  exact ⟨h1, h2, h3, h5⟩

theorem toOrbitSpace_action (z : ℝ × X) (g : G) : 𝒢.toOrbitSpace (z.1, 𝒢.action z.1 g z.2) = 𝒢.toOrbitSpace z :=
  (Quot.sound ⟨rfl, g, rfl⟩).symm

theorem isCompact_zeroSetOn_inter_of_isClosed (h : 𝒢.IsWeaklyAdmissible) {S : Set ℝ} (hS : IsClosed S) {C : Set (ℝ × X)} (hC : IsClosed C)
    (hCΩ : C ⊆ 𝒢.domain)
    (hseq : ∀ (z : ℕ → ℝ × X) (y : Y), (∀ n, z n ∈ C) →
      Tendsto (fun n => 𝒢.fieldEquation (z n).1 (z n).2) atTop (𝓝 y) →
      ∃ (φ : ℕ → ℕ) (z' : ℝ × X), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z')) :
    IsCompact (𝒢.zeroSetOn S ∩ C) := by
  apply IsSeqCompact.isCompact
  intro z hz
  have hz0 : ∀ n, 𝒢.fieldEquation (z n).1 (z n).2 = 0 := fun n => (hz n).1.1.2
  obtain ⟨φ, z', hφ, hlim⟩ := hseq z 0 (fun n => (hz n).2) (by
    simp only [hz0]; exact tendsto_const_nhds)
  have hz'C : z' ∈ C := hC.mem_of_tendsto hlim (Eventually.of_forall fun n => (hz (φ n)).2)
  have hz'Ω := hCΩ hz'C
  have hcont : ContinuousAt (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z' :=
    h.contDiffOn_fieldEquation.continuousOn.continuousAt (h.isOpen_invariant_domain.1.mem_nhds hz'Ω)
  have hF : 𝒢.fieldEquation z'.1 z'.2 = 0 := by
    have h1 := hcont.tendsto.comp hlim
    have h2 : Tendsto ((fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) ∘ z ∘ φ) atTop (𝓝 0) := by
      have : ((fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) ∘ z ∘ φ) = fun _ => 0 :=
        funext fun n => hz0 (φ n)
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hS' : z'.1 ∈ S := hS.mem_of_tendsto ((continuous_fst.tendsto z').comp hlim)
    (Eventually.of_forall fun n => (hz (φ n)).1.2)
  exact ⟨z', ⟨⟨⟨hz'Ω, hF⟩, hS'⟩, hz'C⟩, φ, hφ, hlim⟩

theorem exists_isCompact_representatives (hL : LocallyProperModGauge) [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L']
    (hQ : OrbitMapOpenSeparated) (h : 𝒢.IsWeaklyAdmissible) {S : Set ℝ} (hS : IsCompact S) (hc : IsCompact (𝒢.orbitZeroSetOn S)) :
    ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ 𝒢.zeroSetOn S ∧
      ∀ z ∈ 𝒢.zeroSetOn S, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K := by
  obtain ⟨hopen, -, hrel, -⟩ := isOpenMap_continuous_toOrbitSpace_and_fibers 𝒢 hQ h
  have hL' := hL X Y L L' G 𝒢 h
  choose N C Kc hN using fun z : 𝒢.zeroSetOn S => hL' z.1 z.2.1.1 univ univ_mem
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun i => 𝒢.toOrbitSpace '' N i) (fun i => hopen _ (hN i).1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.2 ⟨⟨z, hz⟩, mem_image_of_mem _ (hN ⟨z, hz⟩).2.1⟩)
  refine ⟨⋃ i ∈ t, (𝒢.zeroSetOn S ∩ C i), t.isCompact_biUnion fun i _ =>
      isCompact_zeroSetOn_inter_of_isClosed 𝒢 h hS.isClosed (hN i).2.2.2.1 (fun _ hx => ((hN i).2.2.2.2.1 hx).2)
        (hN i).2.2.2.2.2.2.2,
    iUnion₂_subset fun i _ => inter_subset_left, ?_⟩
  intro z hz
  obtain ⟨i, hi, w, hwN, hwz⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem 𝒢.toOrbitSpace hz))
  obtain ⟨hw1, k, hw2⟩ := (hrel z w).1 hwz.symm
  obtain ⟨g', hg'C, -⟩ := (hN i).2.2.2.2.2.1 w hwN
  refine ⟨g' * k, mem_iUnion₂.2 ⟨i, hi, ?_, ?_⟩⟩
  · refine ⟨⟨h.isOpen_invariant_domain.2 _ _ _ hz.1.1, ?_⟩, hz.2⟩
    show 𝒢.fieldEquation z.1 (𝒢.action z.1 (g' * k) z.2) = 0
    rw [h.fieldEquation_action _ _ _ hz.1.1, hz.1.2, map_zero]
  · have : (z.1, 𝒢.action z.1 (g' * k) z.2) = (w.1, 𝒢.action w.1 g' w.2) := by
      rw [hw1, hw2, h.action_mul]
    rw [this]; exact hg'C

theorem isCompact_orbitZeroSetOn_of_isCompact_representatives (hπ : Continuous 𝒢.toOrbitSpace) {S : Set ℝ} (K : Set (ℝ × X)) (hK : IsCompact K)
    (hKZ : K ⊆ 𝒢.zeroSetOn S) (hg : ∀ z ∈ 𝒢.zeroSetOn S, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K) :
    IsCompact (𝒢.orbitZeroSetOn S) := by
  have : 𝒢.orbitZeroSetOn S = 𝒢.toOrbitSpace '' K := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨g, hgK⟩ := hg z hz
      exact ⟨_, hgK, toOrbitSpace_action 𝒢 z g⟩
    · exact image_mono hKZ
  rw [this]; exact hK.image hπ

theorem isCompact_orbitZeroSetOn_of_exists_tendsto_subseq (hπ : Continuous 𝒢.toOrbitSpace) [SecondCountableTopology 𝒢.OrbitSpace] {S : Set ℝ}
    (hP : ∀ z : ℕ → ℝ × X, (∀ n, z n ∈ 𝒢.zeroSetOn S) → ∃ (φ : ℕ → ℕ) (g : ℕ → G), ∃ z' ∈ 𝒢.zeroSetOn S,
      StrictMono φ ∧ Tendsto (fun n => ((z (φ n)).1, 𝒢.action (z (φ n)).1 (g n) (z (φ n)).2)) atTop (𝓝 z')) :
    IsCompact (𝒢.orbitZeroSetOn S) := by
  have hsc : IsSeqCompact (𝒢.orbitZeroSetOn S) := by
    intro q hq
    choose z hz hzq using hq
    obtain ⟨φ, g, z', hz', hφ, hlim⟩ := hP z hz
    refine ⟨𝒢.toOrbitSpace z', ⟨z', hz', rfl⟩, φ, hφ, ?_⟩
    have h1 := (hπ.tendsto z').comp hlim
    convert h1 using 1
    funext n
    simp only [Function.comp]
    rw [← hzq (φ n)]
    exact (toOrbitSpace_action 𝒢 (z (φ n)) (g n)).symm
  exact IsLindelof.isCompact hsc.isCountablyCompact (HereditarilyLindelofSpace.isLindelof _)

theorem exists_tendsto_subseq_of_isCompact_representatives {S : Set ℝ} (K : Set (ℝ × X)) (hK : IsCompact K) (hKZ : K ⊆ 𝒢.zeroSetOn S)
    (hg : ∀ z ∈ 𝒢.zeroSetOn S, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K) :
    ∀ z : ℕ → ℝ × X, (∀ n, z n ∈ 𝒢.zeroSetOn S) → ∃ (φ : ℕ → ℕ) (g : ℕ → G), ∃ z' ∈ 𝒢.zeroSetOn S,
      StrictMono φ ∧ Tendsto (fun n => ((z (φ n)).1, 𝒢.action (z (φ n)).1 (g n) (z (φ n)).2)) atTop (𝓝 z') := by
  intro z hz
  choose g hgK using fun n => hg (z n) (hz n)
  obtain ⟨z', hz'K, φ, hφ, hlim⟩ :=
    hK.isSeqCompact (x := fun n => ((z n).1, 𝒢.action (z n).1 (g n) (z n).2)) hgK
  exact ⟨φ, g ∘ φ, z', hKZ hz'K, hφ, hlim⟩

end OrbitSpaceCompactness

theorem orbitZeroSetCompactIffCompactLift [Fact LocallyProperModGauge] [Fact OrbitMapOpenSeparated] : OrbitZeroSetCompactIffCompactLift := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h S hS
  obtain ⟨-, hπ, -, hsc⟩ := OrbitSpaceCompactness.isOpenMap_continuous_toOrbitSpace_and_fibers 𝒢 (Fact.out : OrbitMapOpenSeparated) h
  refine ⟨⟨OrbitSpaceCompactness.exists_isCompact_representatives 𝒢 (Fact.out : LocallyProperModGauge) (Fact.out : OrbitMapOpenSeparated) h hS,
    fun ⟨K, hK, hKZ, hg⟩ => OrbitSpaceCompactness.isCompact_orbitZeroSetOn_of_isCompact_representatives 𝒢 hπ K hK hKZ hg⟩, fun hX => ⟨fun hP => ?_, fun hc => ?_⟩⟩
  · have := hsc hX
    exact OrbitSpaceCompactness.isCompact_orbitZeroSetOn_of_exists_tendsto_subseq 𝒢 hπ hP
  · obtain ⟨K, hK, hKZ, hg⟩ := OrbitSpaceCompactness.exists_isCompact_representatives 𝒢 (Fact.out : LocallyProperModGauge) (Fact.out : OrbitMapOpenSeparated) h hS hc
    exact OrbitSpaceCompactness.exists_tendsto_subseq_of_isCompact_representatives 𝒢 K hK hKZ hg

instance instFactOrbitZeroSetCompactIffCompactLift [Fact LocallyProperModGauge] [Fact OrbitMapOpenSeparated] : Fact OrbitZeroSetCompactIffCompactLift :=
  ⟨orbitZeroSetCompactIffCompactLift⟩

end MonopoleEquations
