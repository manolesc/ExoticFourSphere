import MonopoleEquations.ThinTubeGluing.FundamentalCellTranslates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FundamentalCellBoxIntegral

def meetingTranslateIndices (s c a : ℝ) : Finset ℤ := Finset.Icc ⌊c / s - a / |s|⌋ ⌊c / s + a / |s|⌋
def containedTranslateIndices (s c a : ℝ) : Finset ℤ := Finset.Icc ⌈c / s - a / |s|⌉ (⌊c / s + a / |s|⌋ - 1)

theorem abs_div_sub_div (s y c : ℝ) : |y / s - c / s| = |y - c| / |s| := by
  rw [← sub_div, abs_div]

theorem floor_div_mem_meetingTranslateIndices {s c a y : ℝ} (hy : |y - c| ≤ a) : ⌊y / s⌋ ∈ meetingTranslateIndices s c a := by
  have h1 : |y / s - c / s| ≤ a / |s| := by
    rw [abs_div_sub_div s y c]; exact div_le_div_of_nonneg_right hy (abs_nonneg _)
  rw [abs_sub_le_iff] at h1
  simp only [meetingTranslateIndices, Finset.mem_Icc]
  exact ⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩

theorem abs_sub_le_of_mem_containedTranslateIndices {s c a y : ℝ} (hs : s ≠ 0) {k : ℤ} (hk : k ∈ containedTranslateIndices s c a) (hy : y / s - k ∈ Ico (0 : ℝ) 1) :
    |y - c| ≤ a := by
  simp only [containedTranslateIndices, Finset.mem_Icc] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have e1 : c / s - a / |s| ≤ k := (Int.le_ceil _).trans (by exact_mod_cast hk1)
  have e2 : (k : ℝ) + 1 ≤ c / s + a / |s| := by
    have : ((k : ℤ) : ℝ) + 1 ≤ (⌊c / s + a / |s|⌋ : ℝ) := by
      exact_mod_cast (by linarith : k + 1 ≤ ⌊c / s + a / |s|⌋)
    exact this.trans (Int.floor_le _)
  have h1 : |y / s - c / s| ≤ a / |s| := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hy.1, hy.2]
  rw [abs_div_sub_div s y c, div_le_div_iff_of_pos_right (abs_pos.2 hs)] at h1
  exact h1

theorem card_meetingTranslateIndices_le (s c a : ℝ) (ha : 0 ≤ a) : ((meetingTranslateIndices s c a).card : ℝ) ≤ 2 * (a / |s|) + 2 := by
  rw [meetingTranslateIndices, Int.card_Icc]
  have h1 := Int.floor_le (c / s + a / |s|)
  have h2 := Int.lt_floor_add_one (c / s - a / |s|)
  have hr : 0 ≤ a / |s| := div_nonneg ha (abs_nonneg _)
  rcases le_or_gt 0 (⌊c / s + a / |s|⌋ + 1 - ⌊c / s - a / |s|⌋) with hn | hn
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    push_cast; linarith
  · rw [Int.toNat_of_nonpos hn.le]
    simp only [CharP.cast_eq_zero]
    linarith

theorem le_card_containedTranslateIndices (s c a : ℝ) : 2 * (a / |s|) - 2 ≤ ((containedTranslateIndices s c a).card : ℝ) := by
  rw [containedTranslateIndices, Int.card_Icc]
  have h1 := Int.lt_floor_add_one (c / s + a / |s|)
  have h2 := Int.ceil_lt_add_one (c / s - a / |s|)
  have : ((⌊c / s + a / |s|⌋ - 1 + 1 - ⌈c / s - a / |s|⌉ : ℤ) : ℝ) ≤
      (((⌊c / s + a / |s|⌋ - 1 + 1 - ⌈c / s - a / |s|⌉).toNat : ℤ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  rw [Int.cast_natCast] at this
  push_cast at this
  linarith

def shellBox (δ μ a b ρ₁ ρ₂ : ℝ) : Set RealFourSpace := {x | |x 1 - δ| ≤ a ∧ |x 3 - μ| ≤ b ∧ ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ ρ₂}

theorem integrableOn_and_setIntegral_shellBox_bounds (h : CoverCoordinateDeckProperties) {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hu : ContinuousOn u (tube ρ))
    (hu0 : ∀ x ∈ tube ρ, 0 ≤ u x) (hD : IsDeckInvariant L ρ u) {ρ₁ ρ₂ : ℝ} (hρ : ρ₂ < ρ) (δ μ a b : ℝ) :
    IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (shellBox δ μ a b ρ₁ ρ₂) ∧
    ((containedTranslateIndices L.screwShift δ a).card * (containedTranslateIndices L.translationPeriod μ b).card : ℝ) * (∫ x in L.fundamentalCell ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤
      (∫ x in shellBox δ μ a b ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
    (∫ x in shellBox δ μ a b ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤
      ((meetingTranslateIndices L.screwShift δ a).card * (meetingTranslateIndices L.translationPeriod μ b).card : ℝ) * (∫ x in L.fundamentalCell ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  have hBm : MeasurableSet (shellBox δ μ a b ρ₁ ρ₂) :=
    (measurableSet_le (by fun_prop : Continuous fun x : RealFourSpace => |x 1 - δ|).measurable measurable_const).inter
      ((measurableSet_le (by fun_prop : Continuous fun x : RealFourSpace => |x 3 - μ|).measurable measurable_const).inter
        (measurableSet_threeHalvesRadius_Icc h ρ₁ ρ₂))
  have hBT : shellBox δ μ a b ρ₁ ρ₂ ⊆ tube ρ := fun x hx => lt_of_le_of_lt hx.2.2.2 hρ
  have hiB : IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (shellBox δ μ a b ρ₁ ρ₂) := by
    refine integrableOn_mul_volumeDensity h hu hρ (A := |δ| + |a| + |μ| + |b|) fun x hx => ⟨?_, ?_, hx.2.2.2⟩
    · have := abs_sub_abs_le_abs_sub (x 1) δ
      have := le_abs_self a
      linarith [hx.1, abs_nonneg μ, abs_nonneg b]
    · have := abs_sub_abs_le_abs_sub (x 3) μ
      have := le_abs_self b
      linarith [hx.2.1, abs_nonneg δ, abs_nonneg a]
  refine ⟨hiB, ?_, ?_⟩
  · obtain ⟨-, -, he⟩ := setIntegral_iUnion_translates_eq_card_mul h hu hD hρ (ρ₁ := ρ₁) (ρ₂ := ρ₂) (containedTranslateIndices L.screwShift δ a ×ˢ containedTranslateIndices L.translationPeriod μ b)
    rw [Finset.card_product, Nat.cast_mul] at he
    rw [← he]
    refine setIntegral_mono_set hiB (ae_restrict_of_forall_mem hBm fun x hx => mul_volumeDensity_nonneg h hu0 (hBT hx))
      (HasSubset.Subset.eventuallyLE ?_)
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, hxD, hxR⟩ := hx
    rw [Finset.mem_product] at hp
    exact ⟨abs_sub_le_of_mem_containedTranslateIndices L.screwShift_ne_zero hp.1 hxD.1, abs_sub_le_of_mem_containedTranslateIndices L.translationPeriod_pos.ne' hp.2 hxD.2, hxR⟩
  · obtain ⟨hm, hi, he⟩ := setIntegral_iUnion_translates_eq_card_mul h hu hD hρ (ρ₁ := ρ₁) (ρ₂ := ρ₂) (meetingTranslateIndices L.screwShift δ a ×ˢ meetingTranslateIndices L.translationPeriod μ b)
    rw [Finset.card_product, Nat.cast_mul] at he
    rw [← he]
    refine setIntegral_mono_set hi (ae_restrict_of_forall_mem hm fun x hx => ?_)
      (HasSubset.Subset.eventuallyLE ?_)
    · simp only [mem_iUnion] at hx
      obtain ⟨p, -, -, hxR⟩ := hx
      exact mul_volumeDensity_nonneg h hu0 (lt_of_le_of_lt hxR.2 hρ)
    · intro x hx
      simp only [mem_iUnion]
      exact ⟨(⌊x 1 / L.screwShift⌋, ⌊x 3 / L.translationPeriod⌋),
        Finset.mem_product.2 ⟨floor_div_mem_meetingTranslateIndices hx.1, floor_div_mem_meetingTranslateIndices hx.2.1⟩, mem_fundamentalCellTranslate_floor L x, hx.2.2⟩

end FundamentalCellBoxIntegral
end MonopoleEquations
