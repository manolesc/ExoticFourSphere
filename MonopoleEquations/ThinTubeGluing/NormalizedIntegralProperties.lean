import MonopoleEquations.ThinTubeGluing.NormalizedIntegralChangeOfVariables
import MonopoleEquations.ThinTubeGluing.ShellBoxTranslateCount
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FundamentalCellBoxIntegral

theorem ten_le_one_div_abs_of_mesh_le {L : DeckLattice} (hm : L.mesh ≤ 1 / 10) :
    10 ≤ 1 / |L.screwShift| ∧ 10 ≤ 1 / |L.translationPeriod| ∧ 0 < |L.screwShift| ∧ 0 < |L.translationPeriod| := by
  have hs : 0 < |L.screwShift| := abs_pos.2 L.screwShift_ne_zero
  have hq : 0 < |L.translationPeriod| := abs_pos.2 L.translationPeriod_pos.ne'
  have h1 : |L.screwShift| ≤ 1 / 10 := (le_max_left _ _).trans hm
  have h2 : |L.translationPeriod| ≤ 1 / 10 := by rw [abs_of_pos L.translationPeriod_pos]; exact (le_max_right _ _).trans hm
  refine ⟨?_, ?_, hs, hq⟩
  · rw [le_div_iff₀ hs]; linarith
  · rw [le_div_iff₀ hq]; linarith

theorem area_inv_eq (L : DeckLattice) : L.area⁻¹ = (1 / |L.screwShift|) * (1 / |L.translationPeriod|) := by
  show (|L.screwShift| * L.translationPeriod)⁻¹ = _
  rw [abs_of_pos L.translationPeriod_pos, mul_inv, one_div, one_div]

theorem one_div_le_two_mul_div_sub_two {s a : ℝ} (hs : 0 < s) (ha : 1 ≤ a) (h10 : 10 ≤ 1 / s) : 1 / s ≤ 2 * (a / s) - 2 := by
  have : 1 / s ≤ a / s := div_le_div_of_nonneg_right ha hs.le
  linarith

theorem two_mul_div_add_two_le_ten_mul_one_div {s a : ℝ} (hs : 0 < s) (ha : a ≤ 4) (h10 : 10 ≤ 1 / s) : 2 * (a / s) + 2 ≤ 10 * (1 / s) := by
  have : a / s ≤ 4 * (1 / s) := by
    rw [div_eq_mul_one_div a s]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  linarith

theorem two_mul_div_add_two_le_mul_one_div {s a m : ℝ} (hs : 0 < s) (hsm : s ≤ m) : 2 * (a / s) + 2 ≤ 2 * (a + m) * (1 / s) := by
  have e : 2 * (a / s) + 2 = 2 * (a + s) * (1 / s) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end FundamentalCellBoxIntegral

open FundamentalCellBoxIntegral

theorem normalizedIntegralProperties [Fact CoverCoordinateDeckProperties] : NormalizedIntegralProperties := by
  have h : CoverCoordinateDeckProperties := Fact.out
  intro L ρ u hu hu0 ρ₁ ρ₂ hρ
  have hcm : MeasurableSet L.fundamentalCell := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.2.2.2.1
  have harea : 0 < L.area := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).1
  have hmS : ∀ r₁ r₂, MeasurableSet (L.fundamentalCell ∩ {x | r₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < r₂}) := fun r₁ r₂ => hcm.inter (measurableSet_threeHalvesRadius_Ico h _ _)
  have hint : ∀ v : RealFourSpace → ℝ, ContinuousOn v (tube ρ) → ∀ r₁ r₂, r₂ ≤ ρ₂ →
      IntegrableOn (fun x => v x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (L.fundamentalCell ∩ {x | r₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < r₂}) :=
    fun v hv r₁ r₂ hr => integrableOn_mul_volumeDensity h hv (lt_of_le_of_lt hr hρ) (fundamentalCell_inter_radius_subset_box h L r₁ r₂)
  have hI0 : 0 ≤ ∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) :=
    setIntegral_nonneg (hmS _ _) fun x hx => mul_volumeDensity_nonneg h hu0 (lt_trans hx.2.2 hρ)
  refine ⟨mul_nonneg (inv_nonneg.2 harea.le) hI0, hint u hu ρ₁ ρ₂ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ' h1 h2
    have hun : L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂} =
        (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ'}) ∪ (L.fundamentalCell ∩ {x | ρ' ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hc, k1, k2⟩
        rcases lt_or_ge (threeHalvesRadius x) ρ' with k3 | k3
        · exact Or.inl ⟨hc, k1, k3⟩
        · exact Or.inr ⟨hc, k3, k2⟩
      · rintro (⟨hc, k1, k2⟩ | ⟨hc, k1, k2⟩)
        · exact ⟨hc, k1, by linarith⟩
        · exact ⟨hc, by linarith, k2⟩
    have hdis : Disjoint (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ'}) (L.fundamentalCell ∩ {x | ρ' ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) :=
      Set.disjoint_left.2 fun x hx hx' => absurd hx'.2.1 (not_le.2 hx.2.2)
    simp only [DeckLattice.normalizedIntegral]
    rw [hun, setIntegral_union hdis (hmS _ _) (hint u hu _ _ h2) (hint u hu _ _ le_rfl), mul_add]
  · intro u' hu' hle
    simp only [DeckLattice.normalizedIntegral]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint u hu _ _ le_rfl) (hint u' hu' _ _ le_rfl)
      (hmS _ _) fun x hx => mul_le_mul_of_nonneg_right (hle x hx.2.1 hx.2.2) (volumeDensity_complexCoord_pos h x).le)
      (inv_nonneg.2 harea.le)
  · intro u' c hu'
    simp only [DeckLattice.normalizedIntegral]
    have e : (fun x => (c * u x + u' x) * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
        fun x => c * (u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) + u' x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
      funext x; ring
    rw [e, integral_add ((hint u hu _ _ le_rfl).const_mul c) (hint u' hu' _ _ le_rfl), integral_const_mul]
    ring
  · intro w hw
    exact normalizedIntegral_eq_integral_of_eq_comp_complexCoord h L ρ u ρ₁ ρ₂ hρ w hw
  · intro hD hm a ha1 ha4
    obtain ⟨hs10, hq10, hs, hq⟩ := ten_le_one_div_abs_of_mesh_le hm
    have hI : (∫ x in L.fundamentalCell ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
        ∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := setIntegral_inter_closedShell_eq_Ico h L.fundamentalCell _ ρ₁ ρ₂
    have hbx : annularBox a ρ₁ ρ₂ = shellBox 0 0 a a ρ₁ ρ₂ := by
      ext x; simp only [annularBox, shellBox, sub_zero, mem_ofPred_eq]
    obtain ⟨-, hlo, hup⟩ := integrableOn_and_setIntegral_shellBox_bounds h hu hu0 hD hρ (ρ₁ := ρ₁) (ρ₂ := ρ₂) 0 0 a a
    rw [hI] at hlo hup
    rw [hbx]
    simp only [DeckLattice.normalizedIntegral]
    rw [area_inv_eq]
    have k1 := le_card_containedTranslateIndices L.screwShift 0 a
    have k2 := le_card_containedTranslateIndices L.translationPeriod 0 a
    have k3 := card_meetingTranslateIndices_le L.screwShift 0 a (by linarith)
    have k4 := card_meetingTranslateIndices_le L.translationPeriod 0 a (by linarith)
    have l1 := one_div_le_two_mul_div_sub_two hs ha1 hs10
    have l2 := one_div_le_two_mul_div_sub_two hq ha1 hq10
    have g1 := two_mul_div_add_two_le_ten_mul_one_div hs ha4 hs10
    have g2 := two_mul_div_add_two_le_ten_mul_one_div hq ha4 hq10
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hI0) hlo
      exact mul_le_mul (l1.trans k1) (l2.trans k2) (by positivity) (by positivity)
    · refine hup.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hI0
      have := mul_le_mul (k3.trans g1) (k4.trans g2) (by positivity) (by positivity)
      linarith
  · intro hD δ μ a b ha hb
    have hs : 0 < |L.screwShift| := abs_pos.2 L.screwShift_ne_zero
    have hq : 0 < |L.translationPeriod| := abs_pos.2 L.translationPeriod_pos.ne'
    have hsm : |L.screwShift| ≤ L.mesh := le_max_left _ _
    have hqm : |L.translationPeriod| ≤ L.mesh := by rw [abs_of_pos L.translationPeriod_pos]; exact le_max_right _ _
    have hI : (∫ x in L.fundamentalCell ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
        ∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := setIntegral_inter_closedShell_eq_Ico h L.fundamentalCell _ ρ₁ ρ₂
    obtain ⟨-, -, hup⟩ := integrableOn_and_setIntegral_shellBox_bounds h hu hu0 hD hρ (ρ₁ := ρ₁) (ρ₂ := ρ₂) δ μ a b
    rw [hI] at hup
    show (∫ x in shellBox δ μ a b ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ _
    refine hup.trans ?_
    simp only [DeckLattice.normalizedIntegral]
    rw [area_inv_eq]
    have k3 := card_meetingTranslateIndices_le L.screwShift δ a ha.le
    have k4 := card_meetingTranslateIndices_le L.translationPeriod μ b hb.le
    have m1 := two_mul_div_add_two_le_mul_one_div (a := a) hs hsm
    have m2 := two_mul_div_add_two_le_mul_one_div (a := b) hq hqm
    have hme : 0 < L.mesh := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.1
    have := mul_le_mul (k3.trans m1) (k4.trans m2) (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
    have e : 4 * (a + L.mesh) * (b + L.mesh) * (1 / |L.screwShift| * (1 / |L.translationPeriod|) *
        ∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
        (2 * (a + L.mesh) * (1 / |L.screwShift|) * (2 * (b + L.mesh) * (1 / |L.translationPeriod|))) *
        ∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this hI0

instance instFactNormalizedIntegralProperties [Fact CoverCoordinateDeckProperties] : Fact NormalizedIntegralProperties := ⟨normalizedIntegralProperties⟩

end MonopoleEquations
