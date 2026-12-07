import MonopoleEquations.ThinTubeGluing.CubeRootOfUnityRotation
open scoped ContDiff Topology
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ModelTubeGeometry
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable (L : DeckLattice)

theorem deckTransform_zero_zero (x : RealFourSpace) : L.deckTransform 0 0 x = x := by
  simp [DeckLattice.deckTransform, ofCoords_complexCoord]

theorem deckTransform_deckTransform (a b a' b' : ℤ) (x : RealFourSpace) : L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x := by
  simp only [DeckLattice.deckTransform, complexCoord_ofCoords, ofCoords_apply_one, ofCoords_apply_three]
  rw [zpow_add₀ cubeRootOfUnity_ne_zero, mul_assoc]
  congr 1 <;> push_cast <;> ring

theorem deckTransform_three_zero (x : RealFourSpace) : L.deckTransform 3 0 x = ofCoords (planeComplexCoord x) (x 1 + 3 * L.screwShift) (x 3) := by
  have h : cubeRootOfUnity ^ (3 : ℤ) = 1 := by rw [zpow_ofNat, cubeRootOfUnity_pow_three]
  simp [DeckLattice.deckTransform, h]

theorem contDiff_deckTransform (a b : ℤ) : ContDiff ℝ ∞ (L.deckTransform a b) := by
  have : L.deckTransform a b = fun x => (fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2)
      (cubeRootOfUnity ^ a * planeComplexCoord x, x 1 + a * L.screwShift, x 3 + b * L.translationPeriod) := rfl
  rw [this]
  exact contDiff_ofCoords.comp ((contDiff_const.mul contDiff_complexCoord).prodMk
    (((contDiff_piLp_apply 2).add contDiff_const).prodMk ((contDiff_piLp_apply 2).add contDiff_const)))

theorem measurePreserving_deckTransform (a b : ℤ) : MeasurePreserving (L.deckTransform a b) volume volume := by
  rw [deckTransform_eq]
  exact (measurePreserving_add_right volume _).comp (complexPlaneRotationIsometry _ _).measurePreserving

theorem isometry_deckTransform (a b : ℤ) : Isometry (L.deckTransform a b) := by
  rw [deckTransform_eq]
  exact Isometry.of_dist_eq fun x y => by rw [dist_add_right]; exact (complexPlaneRotationIsometry _ _).isometry.dist_eq x y

theorem existsUnique_deckTransform_mem_fundamentalCell (x : RealFourSpace) : ∃! p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell := by
  have h1 : ∀ a : ℤ, (x 1 + a * L.screwShift) / L.screwShift = x 1 / L.screwShift + a := fun a => by
    field_simp [L.screwShift_ne_zero]
  have h3 : ∀ b : ℤ, (x 3 + b * L.translationPeriod) / L.translationPeriod = x 3 / L.translationPeriod + b := fun b => by
    field_simp [L.translationPeriod_pos.ne']
  have hm : ∀ p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell ↔ p.1 = -⌊x 1 / L.screwShift⌋ ∧ p.2 = -⌊x 3 / L.translationPeriod⌋ := by
    intro p
    simp only [DeckLattice.fundamentalCell, DeckLattice.deckTransform, mem_setOf_eq, ofCoords_apply_one, ofCoords_apply_three, h1, h3, add_intCast_mem_Ico_iff_eq_neg_floor]
  refine ⟨(-⌊x 1 / L.screwShift⌋, -⌊x 3 / L.translationPeriod⌋), (hm _).2 ⟨rfl, rfl⟩, fun p hp => ?_⟩
  obtain ⟨e1, e3⟩ := (hm p).1 hp
  exact Prod.ext e1 e3

theorem measurableSet_fundamentalCell : MeasurableSet L.fundamentalCell :=
  (((continuous_apply_coord 1).div_const _).measurable measurableSet_Ico).inter
    (((continuous_apply_coord 3).div_const _).measurable measurableSet_Ico)

theorem abs_coord_le_mesh_of_mem_fundamentalCell (x : RealFourSpace) (hx : x ∈ L.fundamentalCell) : |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hx
  constructor
  · have : x 1 = x 1 / L.screwShift * L.screwShift := (div_mul_cancel₀ _ L.screwShift_ne_zero).symm
    rw [this, abs_mul, abs_of_nonneg a0]
    exact (mul_le_of_le_one_left (abs_nonneg _) a1.le).trans (le_max_left _ _)
  · have : x 3 = x 3 / L.translationPeriod * L.translationPeriod := (div_mul_cancel₀ _ L.translationPeriod_pos.ne').symm
    rw [this, abs_mul, abs_of_nonneg b0, abs_of_pos L.translationPeriod_pos]
    exact (mul_le_of_le_one_left L.translationPeriod_pos.le b1.le).trans (le_max_right _ _)

end

theorem deckLattice_properties (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ))
    (hC : ConformalCoordChange univ branchedCoverMetric univ branchedCoverMetric (fun u => cubeRootOfUnity * u) (fun _ => 2 * Real.pi / 3)) (L : DeckLattice) :
    0 < L.area ∧ 0 < L.mesh ∧ (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x ∧ branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform a b x)) = branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
    (∀ a b, ContDiff ℝ ∞ (L.deckTransform a b) ∧ MeasurePreserving (L.deckTransform a b) volume volume ∧ Isometry (L.deckTransform a b)) ∧
    (∀ x, L.deckTransform 3 0 x = ofCoords (planeComplexCoord x) (x 1 + 3 * L.screwShift) (x 3)) ∧
    (∀ x, ∃! p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell) ∧ MeasurableSet L.fundamentalCell ∧
    ∀ x ∈ L.fundamentalCell, |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh := by
  refine ⟨mul_pos (abs_pos.2 L.screwShift_ne_zero) L.translationPeriod_pos, lt_max_of_lt_right L.translationPeriod_pos, deckTransform_zero_zero L, deckTransform_deckTransform L,
    fun a b x => ⟨?_, ?_⟩, fun a b => ⟨contDiff_deckTransform L a b, measurePreserving_deckTransform L a b, isometry_deckTransform L a b⟩, deckTransform_three_zero L, existsUnique_deckTransform_mem_fundamentalCell L,
    measurableSet_fundamentalCell L, abs_coord_le_mesh_of_mem_fundamentalCell L⟩
  · rw [threeHalvesRadius_apply hZ, threeHalvesRadius_apply hZ]
    simp only [DeckLattice.deckTransform, complexCoord_ofCoords, norm_mul, norm_cubeRootOfUnity_zpow, one_mul]
  · simp only [DeckLattice.deckTransform, complexCoord_ofCoords]
    exact branchedCoverMetric_volumeDensity_cubeRootOfUnity_zpow_mul hC a (planeComplexCoord x)

end ModelTubeGeometry
end MonopoleEquations
