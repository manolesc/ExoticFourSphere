import MonopoleEquations.QuotientGluingModel.SwapLabelGluing
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

structure ChartInjectivityEtaleHypotheses (g : GluingData) : Prop where
  chartInjectivityHypotheses : ChartInjectivityHypotheses g
  coverCoordsProperties : g.CoverCoordsProperties
  exists_hasCoverCoords_of_isReflection : ∀ y a, g.HasCoverCoords y a → (∃ z', g.IsReflection y.2 z') ∧
    ∀ z', g.IsReflection y.2 z' → ∃ a', g.HasCoverCoords ((conj y.1)⁻¹, z') a' ∧ g.RelAfterFolds (swapLabel a.1, a.2) a'
  isEtaleEquivalence_relAfterSectors : IsEtaleEquivalence g.pieceDomain g.RelAfterSectors

theorem norm_eq_one_of_inv_conj_eq {z : ℂ} (hz : z ≠ 0) (h : (conj z)⁻¹ = z) : ‖z‖ = 1 := by
  have hc : conj z ≠ 0 := by simpa using hz
  have h2 : z * conj z = 1 := by
    have := congrArg (· * conj z) h
    rw [inv_mul_cancel₀ hc] at this
    exact this.symm
  rw [Complex.mul_conj] at h2
  have h3 : normSq z = 1 := by exact_mod_cast h2
  rw [Complex.normSq_eq_norm_sq] at h3
  nlinarith [norm_nonneg z]

theorem exists_hasCoverCoords_of_mem_tubeStrip_horizontalNeg (hZ : g.CoverCoordsProperties) {c : LabeledPiece × ComplexTwoSpace} (hc : c.1.1 = .middle) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalNeg 1)
    (hpc : g.normalizedTubeChart .horizontalNeg p = c.2) : ∃ y, g.HasCoverCoords y c ∨ g.HasCoverCoords y (swapIndex c) := by
  obtain ⟨⟨cc, l⟩, u⟩ := c
  simp only at hc hpc; subst hc; subst hpc
  cases l
  · obtain ⟨y, hy⟩ := (hZ.surjective false).2 p hp rfl; exact ⟨y, Or.inl hy⟩
  · obtain ⟨y, hy⟩ := (hZ.surjective false).2 p hp rfl; exact ⟨y, Or.inr hy⟩

theorem exists_hasCoverCoords_of_mem_tubeStrip_horizontalDeck (hZ : g.CoverCoordsProperties) {c : LabeledPiece × ComplexTwoSpace} (hc : c.1.1 = .middle) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1)
    (hpc : g.normalizedTubeChart .horizontalDeck p = c.2) : ∃ y, g.HasCoverCoords y c ∨ g.HasCoverCoords y (swapIndex c) := by
  obtain ⟨⟨cc, l⟩, u⟩ := c
  simp only at hc hpc; subst hc; subst hpc
  cases l
  · obtain ⟨y, hy⟩ := (hZ.surjective true).1 p hp rfl; exact ⟨y, Or.inr hy⟩
  · obtain ⟨y, hy⟩ := (hZ.surjective true).1 p hp rfl; exact ⟨y, Or.inl hy⟩

theorem exists_fixed_hasCoverCoords_of_relAfterSectors (hf : ChartInjectivityEtaleHypotheses g) {a c : LabeledPiece × ComplexTwoSpace} {y : ComplexTwoSpace} (hac : g.RelAfterSectors a c) (hR : g.RelAfterSectors a (swapIndex a))
    (hy : g.HasCoverCoords y c) : ∃ y a', g.HasCoverCoords y a' ∧ g.RelAfterSectors a a' ∧ ‖y.1‖ = 1 ∧ g.IsReflection y.2 y.2 := by
  have E := hf.isEtaleEquivalence_relAfterSectors
  have hcsc : g.RelAfterSectors c (swapIndex c) := E.trans _ _ _ (E.symm _ _ hac) (E.trans _ _ _ hR (relAfterSectors_swapLabel g hac))
  obtain ⟨⟨z', hz'⟩, hall⟩ := hf.exists_hasCoverCoords_of_isReflection y c hy
  obtain ⟨a', ha', hR2⟩ := hall z' hz'
  have hca' : g.RelAfterSectors c a' := E.trans _ _ _ hcsc (Or.inl hR2)
  obtain ⟨h1, j, k, hjk⟩ := eq_add_torusLattice_of_relAfterSectors g hf.chartInjectivityHypotheses hy ha' hca'
  simp only at h1 hjk
  have hy0 := (hf.coverCoordsProperties.mem_middleDomain y c hy).2.1
  have hn := norm_eq_one_of_inv_conj_eq hy0 h1
  obtain ⟨hzi, hzr⟩ := hz'
  rw [hjk] at hzi hzr
  have hre : (y.2 + g.torusLattice j k).re = y.2.re + j * g.depth := by simp [GluingData.torusLattice]
  have him : (y.2 + g.torusLattice j k).im = y.2.im + k * (2 * π) := by simp [GluingData.torusLattice]
  rw [hre, areaCoord_add_int_mul_depth] at hzr
  have hre0 : (y.2 + g.torusLattice 0 j).re = y.2.re := by simp [GluingData.torusLattice]
  have him0 : (y.2 + g.torusLattice 0 j).im = y.2.im + j * (2 * π) := by simp [GluingData.torusLattice]
  refine ⟨(y.1, y.2 + g.torusLattice 0 j), c, hf.coverCoordsProperties.add_torusLattice y c 0 j hy, hac, hn, rfl, ?_⟩
  simp only
  rw [hre0, him0, angularTwist_add_int_mul_two_pi]
  linarith

theorem exists_fixed_hasCoverCoords_of_relAfterSectors_swapLabel (hf : ChartInjectivityEtaleHypotheses g) (a : LabeledPiece × ComplexTwoSpace) (hR : g.RelAfterSectors a (swapIndex a)) :
    ∃ y a', g.HasCoverCoords y a' ∧ g.RelAfterSectors a a' ∧ ‖y.1‖ = 1 ∧ g.IsReflection y.2 y.2 := by
  have E := hf.isEtaleEquivalence_relAfterSectors
  have hh := hf.chartInjectivityHypotheses
  by_cases hM : a.1.1 = .middle
  swap
  · exact (self_ne_swapLabel a (eq_of_relAfterSectors_of_ne_middle g hR hM hM)).elim
  have hR2 := relAfterFolds_of_relAfterSectors_of_middle g hR hM hM
  unfold GluingData.RelAfterFolds FoldedRel at hR2
  rcases hR2 with hR1 | ⟨c, d, hac, hcd, hdsa⟩
  · exfalso
    rcases (relAfterWalls_iff g).1 hR1 with ⟨_, he⟩ | hp1
    · exact self_ne_swapLabel a he
    · exact not_pairGluingSymm_swapLabel g hh hp1
  have hsc : g.RelAfterWalls (swapIndex a) (swapIndex c) := relAfterWalls_swapLabel g hac
  have hdsc : g.RelAfterWalls d (swapIndex c) := relAfterWalls_trans g hh.foldData_identity hdsa hsc
  have hac3 : g.RelAfterSectors a c := relAfterSectors_of_relAfterWalls g hac
  have hasc3 : g.RelAfterSectors a (swapIndex c) := E.trans _ _ _ hR (relAfterSectors_of_relAfterWalls g hsc)
  rcases hcd with hG | hG | hG | hG
  · exact (not_relAfterWalls_swapLabel_of_verticalFold g hh (Or.inl rfl) hG hdsc).elim
  · exact (not_relAfterWalls_swapLabel_of_verticalFold g hh (Or.inr rfl) hG hdsc).elim
  · obtain ⟨hcM, -, -, hcm, -, p, hp, p', -, hpc, -, hlr, -⟩ := hG
    have hpS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hh.middle_domain_properties hp (by rw [hpc]; exact hcm) hlr
    obtain ⟨y, hy | hy⟩ := exists_hasCoverCoords_of_mem_tubeStrip_horizontalNeg g hf.coverCoordsProperties hcM hpS hpc
    · exact exists_fixed_hasCoverCoords_of_relAfterSectors g hf hac3 hR hy
    · exact exists_fixed_hasCoverCoords_of_relAfterSectors g hf hasc3 hR hy
  · obtain ⟨hcM, -, -, hcm, -, p, hp, p', -, hpc, -, hlr, -⟩ := hG
    have hpS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hh.middle_domain_properties hp (by rw [hpc]; exact hcm) hlr
    obtain ⟨y, hy | hy⟩ := exists_hasCoverCoords_of_mem_tubeStrip_horizontalDeck g hf.coverCoordsProperties hcM hpS hpc
    · exact exists_fixed_hasCoverCoords_of_relAfterSectors g hf hac3 hR hy
    · exact exists_fixed_hasCoverCoords_of_relAfterSectors g hf hasc3 hR hy

end MonopoleEquations.ChartInjectivity
