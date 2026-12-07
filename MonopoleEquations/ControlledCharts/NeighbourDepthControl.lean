import MonopoleEquations.ControlledCharts.HorizontalTubeDepthAtCorners
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthComparison

lemma isCornerIndexTwo_symm {k : Parameters} {p p' : ComplexTwoSpace} (h : IsCornerIndexTwo k p p') : IsCornerIndexTwo k p' p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [mul_comm, h.2.2.2, h.2.2.1]⟩

def cornerRelationAtEnd (k : Parameters) : Bool → Fin 3 → ComplexTwoSpace → ComplexTwoSpace → Prop
  | true, 0 => fun p p' => IsCornerInfinityZero p' p
  | true, 1 => fun p p' => IsCornerZeroInfinity p' p
  | true, 2 => fun p p' => IsCornerIndexTwo k p p'
  | false, 0 => IsCornerZeroInfinity
  | false, 1 => IsCornerInfinityZero
  | false, 2 => IsNodeCorner k

lemma isNodeCorner_symm {k : Parameters} {p p' : ComplexTwoSpace} (h : IsNodeCorner k p p') : IsNodeCorner k p' p :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma isCornerGluing_or_iff_cornerRelationAtEnd (k : Parameters) (D : TubeFace) (j : Fin 3) (p p' : ComplexTwoSpace) :
    (IsCornerGluing k D (neighborFace D j) p p' ∨ IsCornerGluing k (neighborFace D j) D p' p) ↔ cornerRelationAtEnd k (isVertical D) j p p' := by
  cases D <;> fin_cases j <;> simp [IsCornerGluing, neighborFace, cornerRelationAtEnd, isVertical] <;>
    first | exact ⟨isCornerIndexTwo_symm, isCornerIndexTwo_symm⟩ | exact ⟨isNodeCorner_symm, isNodeCorner_symm⟩

lemma ne_neighborFace (D : TubeFace) (j : Fin 3) : D ≠ neighborFace D j := by
  cases D <;> fin_cases j <;> decide

lemma isVertical_neighborFace (D : TubeFace) (j : Fin 3) : isVertical (neighborFace D j) = (if j = 2 then isVertical D else !isVertical D) := by
  cases D <;> fin_cases j <;> rfl

def EndDepthControlsNeighbourDepth (k : Parameters) (s1 : ℝ) (D : TubeFace) (j : Fin 3) (p : ComplexTwoSpace) : Prop :=
  (∀ p' ∈ tubeDomain k (neighborFace D j), cornerRelationAtEnd k (isVertical D) j p p' → ∀ a, 3 ≤ a →
    endDepth D j p.2 ≤ tubeLogWeight a (neighborFace D j) p' ∧ tubeLogWeight a (neighborFace D j) p' ≤ endDepth D j p.2 + (a + 1)) ∧
  (s1 < endDepth D j p.2 → ∃ p' ∈ tubeDomain k (neighborFace D j), cornerRelationAtEnd k (isVertical D) j p p')

section
variable {k : Parameters} {s1 : ℝ} (N : ConstantBounds k s1) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D)
include N hp

lemma endDepthControlsNeighbourDepth_vertical_zero (hD : isVertical D = true) : EndDepthControlsNeighbourDepth k s1 D 0 p := by
  rw [tubeDomain_of_isVertical hD] at hp
  have hE : isVertical (neighborFace D 0) = false := by rw [isVertical_neighborFace, hD]; rfl
  unfold EndDepthControlsNeighbourDepth; rw [tubeDomain_of_not_isVertical hE, (endDepth_of_isVertical hD p.2).1, hD]
  refine ⟨fun p' hp' hR a ha => ?_, exists_mem_horizontalTubeDomain_isCornerInfinityZero N hp⟩
  rw [tubeLogWeight_of_not_isVertical hE, horizontalTubeDepth_eq_of_isCornerInfinityZero N hp hp' hR a]
  have g := sub_smoothRamp_nonneg_and_le (a := a) (s := -2 * logNorm p.1) (by linarith) (by linarith [logNorm_fst_nonpos N hp])
  constructor <;> linarith

lemma endDepthControlsNeighbourDepth_vertical_one (hD : isVertical D = true) : EndDepthControlsNeighbourDepth k s1 D 1 p := by
  rw [tubeDomain_of_isVertical hD] at hp
  have hE : isVertical (neighborFace D 1) = false := by rw [isVertical_neighborFace, hD]; rfl
  unfold EndDepthControlsNeighbourDepth; rw [tubeDomain_of_not_isVertical hE, (endDepth_of_isVertical hD p.2).2.1, hD]
  refine ⟨fun p' hp' hR a ha => ?_, exists_mem_horizontalTubeDomain_isCornerZeroInfinity N hp⟩
  rw [tubeLogWeight_of_not_isVertical hE, horizontalTubeDepth_eq_of_isCornerZeroInfinity N hp hR (by linarith)]
  constructor <;> linarith

lemma endDepthControlsNeighbourDepth_vertical_two (hD : isVertical D = true) : EndDepthControlsNeighbourDepth k s1 D 2 p := by
  rw [tubeDomain_of_isVertical hD] at hp
  have hE : isVertical (neighborFace D 2) = true := by rw [isVertical_neighborFace, hD]; rfl
  unfold EndDepthControlsNeighbourDepth; rw [tubeDomain_of_isVertical hE, (endDepth_of_isVertical hD p.2).2.2, hD]
  refine ⟨fun p' hp' hR a ha => ?_, exists_mem_verticalTubeDomain_isCornerIndexTwo N hp⟩
  obtain ⟨e, hs⟩ := verticalTubeDepth_eq_of_isCornerIndexTwo N hp hR a
  rw [tubeLogWeight_of_isVertical hE, e]
  have g := sub_smoothRamp_nonneg_and_le (a := a) (by linarith) hs
  constructor <;> linarith

lemma endDepthControlsNeighbourDepth_horizontal_zero (hD : isVertical D = false) : EndDepthControlsNeighbourDepth k s1 D 0 p := by
  rw [tubeDomain_of_not_isVertical hD] at hp
  have hE : isVertical (neighborFace D 0) = true := by rw [isVertical_neighborFace, hD]; rfl
  unfold EndDepthControlsNeighbourDepth; rw [tubeDomain_of_isVertical hE, (endDepth_of_not_isVertical hD p.2).1, hD]
  refine ⟨fun p' hp' hR a ha => ?_, exists_mem_verticalTubeDomain_isCornerZeroInfinity N hp⟩
  rw [tubeLogWeight_of_isVertical hE, verticalTubeDepth_eq_of_isCornerZeroInfinity N hp hR ha]
  constructor <;> linarith

lemma endDepthControlsNeighbourDepth_horizontal_one (hD : isVertical D = false) : EndDepthControlsNeighbourDepth k s1 D 1 p := by
  rw [tubeDomain_of_not_isVertical hD] at hp
  have hE : isVertical (neighborFace D 1) = true := by rw [isVertical_neighborFace, hD]; rfl
  unfold EndDepthControlsNeighbourDepth; rw [tubeDomain_of_isVertical hE, (endDepth_of_not_isVertical hD p.2).2.1, hD]
  refine ⟨fun p' hp' hR a ha => ?_, exists_mem_verticalTubeDomain_isCornerInfinityZero N hp⟩
  rw [tubeLogWeight_of_isVertical hE, verticalTubeDepth_eq_of_isCornerInfinityZero N hp hR ha]
  constructor <;> linarith

lemma endDepthControlsNeighbourDepth_horizontal_two (hD : isVertical D = false) : EndDepthControlsNeighbourDepth k s1 D 2 p := by
  rw [tubeDomain_of_not_isVertical hD] at hp
  have hE : isVertical (neighborFace D 2) = false := by rw [isVertical_neighborFace, hD]; rfl
  unfold EndDepthControlsNeighbourDepth; rw [tubeDomain_of_not_isVertical hE, (endDepth_of_not_isVertical hD p.2).2.2, hD]
  refine ⟨fun p' hp' hR a ha => ?_, exists_mem_horizontalTubeDomain_isNodeCorner N hp⟩
  rw [tubeLogWeight_of_not_isVertical hE, horizontalTubeDepth_eq_of_isNodeCorner N hp hR ha]
  constructor <;> linarith

lemma endDepthControlsNeighbourDepth (j : Fin 3) : EndDepthControlsNeighbourDepth k s1 D j p := by
  rcases Bool.eq_false_or_eq_true (isVertical D) with hD | hD <;> fin_cases j
  · exact endDepthControlsNeighbourDepth_vertical_zero N hp hD
  · exact endDepthControlsNeighbourDepth_vertical_one N hp hD
  · exact endDepthControlsNeighbourDepth_vertical_two N hp hD
  · exact endDepthControlsNeighbourDepth_horizontal_zero N hp hD
  · exact endDepthControlsNeighbourDepth_horizontal_one N hp hD
  · exact endDepthControlsNeighbourDepth_horizontal_two N hp hD
end

section
variable {c : ConstantChoice} (G : TubeDepthHypotheses c) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ tubeDomain c.parameters D)
include G hp

lemma abs_depth_neighborFace_sub_neighbourDepth_le (j : Fin 3) : |c.depth (neighborFace D j) (tubeChart c.parameters D p) - c.neighbourDepth D j p.2| ≤ 2 * c.initialDepth + 2 := by
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  have hK := endDepthControlsNeighbourDepth N hp j
  unfold ConstantChoice.depth ConstantChoice.neighbourDepth BubbleGluing.extendByZero
  split_ifs with h
  · obtain ⟨hq, hq'⟩ := h.choose_spec
    have hR := (isCornerGluing_or_iff_cornerRelationAtEnd c.parameters D j p _).1 ((G.tubeAtlas.tubeOverlapsAtCorners D (neighborFace D j) (ne_neighborFace D j) p hp _ hq).1 hq'.symm)
    obtain ⟨l0, u0⟩ := hK.1 _ hq hR (depthThreshold c.parameters) h03
    obtain ⟨l1, u1⟩ := hK.1 _ hq hR c.initialDepth (by linarith)
    rcases le_or_gt (c.initialDepth + 1) (endDepth D j p.2) with hb | hb
    · rw [smoothRamp_of_add_one_le hb, tubeDepth_eq_of_add_one_le (by linarith)]
      rw [abs_le]; constructor <;> linarith
    · have t0 := smoothRamp_nonneg (a := c.initialDepth) (s := endDepth D j p.2) (by linarith)
      have t1 := smoothRamp_le_max (a := c.initialDepth) (s := endDepth D j p.2) (by linarith)
      have t2 : max (endDepth D j p.2) 0 ≤ c.initialDepth + 1 := max_le hb.le (by linarith)
      have m0 := tubeDepth_nonneg G (neighborFace D j) h.choose
      have m1 := tubeDepth_le_max_of_tubeDepthHypotheses G (neighborFace D j) h.choose
      have m2 : max 0 (tubeLogWeight c.initialDepth (neighborFace D j) h.choose) ≤ 2 * c.initialDepth + 2 := max_le (by linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith
  · rcases le_or_gt (endDepth D j p.2) c.initialDepth with hb | hb
    · rw [smoothRamp_of_le hb]; simp; linarith
    · obtain ⟨p', hp', hR⟩ := hK.2 hb
      exact absurd ⟨p', hp', ((G.tubeAtlas.tubeOverlapsAtCorners D (neighborFace D j) (ne_neighborFace D j) p hp p' hp').2
        ((isCornerGluing_or_iff_cornerRelationAtEnd c.parameters D j p p').2 hR)).symm⟩ h

lemma abs_depth_sub_max_tubeLogWeight_le : |c.depth D (tubeChart c.parameters D p) - max (tubeLogWeight c.initialDepth D p) 0| ≤ 2 * c.initialDepth + 2 := by
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  unfold ConstantChoice.depth; rw [G.extendByZero_tubeChart D _ p hp]
  have hm := tubeLogWeight_depthThreshold_le G D p
  have hg : tubeLogWeight c.initialDepth D p - tubeLogWeight (depthThreshold c.parameters) D p ≤ c.initialDepth + 1 := by
    rcases tubeLogWeight_sub_le_or_neg D p (s0' := depthThreshold c.parameters) (s1 := c.initialDepth) (by linarith) with h | h
    · exact h
    · linarith
  rcases le_or_gt (c.initialDepth + 1) (tubeLogWeight (depthThreshold c.parameters) D p) with hb | hb
  · rw [tubeDepth_eq_of_add_one_le hb, max_eq_left (by linarith)]; simp; linarith
  · have m0 := tubeDepth_nonneg G D p
    have m1 := tubeDepth_le_max_of_tubeDepthHypotheses G D p
    have m2 : max 0 (tubeLogWeight c.initialDepth D p) ≤ 2 * c.initialDepth + 2 := max_le (by linarith) (by linarith)
    have m3 : max (tubeLogWeight c.initialDepth D p) 0 ≤ 2 * c.initialDepth + 2 := max_le (by linarith) (by linarith)
    have m4 : 0 ≤ max (tubeLogWeight c.initialDepth D p) 0 := le_max_right _ _
    rw [abs_le]; constructor <;> linarith
end

end MonopoleEquations.TubeDepthComparison
