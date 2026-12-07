import MonopoleEquations.ThinTubeGluing.ComplexCoordinatesThreeHalvesRadius
open scoped ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace ModelTubeGeometry
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ))
include hZ

theorem isOpen_tube (ρ : ℝ) : IsOpen (tube ρ) := isOpen_lt (continuous_threeHalvesRadius hZ) continuous_const

theorem convex_tube (ρ : ℝ) : Convex ℝ (tube ρ) := convex_setOf_lt_of_quasiconvex threeHalvesRadius (threeHalvesRadius_smul_add_smul_le_max hZ) ρ

theorem box_eq_inter (a ρ : ℝ) : box a ρ = {x | |x 1| ≤ a} ∩ {x | |x 3| ≤ a} ∩ {x | threeHalvesRadius x ≤ ρ} := by
  ext x; simp [box, and_assoc]

theorem isClosed_box (a ρ : ℝ) : IsClosed (box a ρ) := by
  rw [box_eq_inter hZ]
  exact ((isClosed_le (continuous_apply_coord 1).abs continuous_const).inter (isClosed_le (continuous_apply_coord 3).abs continuous_const)).inter
    (isClosed_le (continuous_threeHalvesRadius hZ) continuous_const)

theorem isCompact_box (a ρ : ℝ) : IsCompact (box a ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_box hZ a ρ)
    (isBounded_iff_forall_norm_le.2 ⟨max 1 ρ + |a| + |a|, fun x hx => ?_⟩)
  obtain ⟨h1, h3, hs⟩ := hx
  refine (norm_le_complexCoord_add_abs x).trans ?_
  have := norm_complexCoord_le_max_of_threeHalvesRadius_le hZ x ρ hs
  have := le_abs_self a
  linarith

theorem convex_box (a ρ : ℝ) : Convex ℝ (box a ρ) := by
  rw [box_eq_inter hZ]
  exact ((convex_setOf_le_of_quasiconvex _ (fun x y a b ha hb hab => abs_smul_add_smul_apply_le_max 1 x y a b ha hb hab) a).inter
    (convex_setOf_le_of_quasiconvex _ (fun x y a b ha hb hab => abs_smul_add_smul_apply_le_max 3 x y a b ha hb hab) a)).inter
    (convex_setOf_le_of_quasiconvex threeHalvesRadius (threeHalvesRadius_smul_add_smul_le_max hZ) ρ)

theorem compactNesting_box_box_tube (a ρ a' ρ' ρ'' : ℝ) (ha : a < a') (hρ : ρ < ρ') (hρ' : ρ' < ρ'') :
    CompactNesting (box a ρ) (box a' ρ') (tube ρ'') := by
  refine ⟨isCompact_box hZ a ρ, isCompact_box hZ a' ρ', isOpen_tube hZ ρ'', ?_, ?_⟩
  · have ho : IsOpen {x : RealFourSpace | |x 1| < a' ∧ |x 3| < a' ∧ threeHalvesRadius x < ρ'} :=
      (isOpen_lt (continuous_apply_coord 1).abs continuous_const).inter
        ((isOpen_lt (continuous_apply_coord 3).abs continuous_const).inter (isOpen_lt (continuous_threeHalvesRadius hZ) continuous_const))
    have hsub : {x : RealFourSpace | |x 1| < a' ∧ |x 3| < a' ∧ threeHalvesRadius x < ρ'} ⊆ box a' ρ' :=
      fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    refine fun x hx => interior_maximal hsub ho ?_
    exact ⟨hx.1.trans_lt ha, hx.2.1.trans_lt ha, hx.2.2.trans_lt hρ⟩
  · exact fun x hx => hx.2.2.trans_lt hρ'

theorem isClosed_annularBox (a ρ₁ ρ₂ : ℝ) : IsClosed (annularBox a ρ₁ ρ₂) := by
  have : annularBox a ρ₁ ρ₂ = {x | |x 1| ≤ a} ∩ {x | |x 3| ≤ a} ∩ {x | ρ₁ ≤ threeHalvesRadius x} ∩ {x | threeHalvesRadius x ≤ ρ₂} := by
    ext x; simp [annularBox, and_assoc]
  rw [this]
  exact (((isClosed_le (continuous_apply_coord 1).abs continuous_const).inter
    (isClosed_le (continuous_apply_coord 3).abs continuous_const)).inter
    (isClosed_le continuous_const (continuous_threeHalvesRadius hZ))).inter (isClosed_le (continuous_threeHalvesRadius hZ) continuous_const)

theorem isCompact_annularBox (a ρ₁ ρ₂ : ℝ) : IsCompact (annularBox a ρ₁ ρ₂) :=
  (isCompact_box hZ a ρ₂).of_isClosed_subset (isClosed_annularBox hZ a ρ₁ ρ₂) fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩

theorem compactNesting_annularBox (a ρ₁ ρ₂ a' ρ₁' ρ₂' : ℝ) (U : Set RealFourSpace) (ha : a < a') (h1 : ρ₁' < ρ₁) (h2 : ρ₂ < ρ₂')
    (hU : IsOpen U) (hs : annularBox a' ρ₁' ρ₂' ⊆ U) : CompactNesting (annularBox a ρ₁ ρ₂) (annularBox a' ρ₁' ρ₂') U := by
  refine ⟨isCompact_annularBox hZ a ρ₁ ρ₂, isCompact_annularBox hZ a' ρ₁' ρ₂', hU, ?_, hs⟩
  have ho : IsOpen {x : RealFourSpace | |x 1| < a' ∧ |x 3| < a' ∧ ρ₁' < threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂'} :=
    (isOpen_lt (continuous_apply_coord 1).abs continuous_const).inter
      ((isOpen_lt (continuous_apply_coord 3).abs continuous_const).inter
        ((isOpen_lt continuous_const (continuous_threeHalvesRadius hZ)).inter (isOpen_lt (continuous_threeHalvesRadius hZ) continuous_const)))
  have hsub : {x : RealFourSpace | |x 1| < a' ∧ |x 3| < a' ∧ ρ₁' < threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂'} ⊆ annularBox a' ρ₁' ρ₂' :=
    fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩
  refine fun x hx => interior_maximal hsub ho ?_
  exact ⟨hx.1.trans_lt ha, hx.2.1.trans_lt ha, h1.trans_le hx.2.2.1, hx.2.2.2.trans_lt h2⟩

end

end ModelTubeGeometry
end MonopoleEquations
