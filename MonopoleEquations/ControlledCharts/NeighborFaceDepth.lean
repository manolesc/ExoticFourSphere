import MonopoleEquations.ControlledCharts.CornerTubeDepth
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthCorners

def endCornerRelation (k : Parameters) : Bool → Fin 3 → ComplexTwoSpace → ComplexTwoSpace → Prop
  | true, 0 => fun p p' => IsCornerInfinityZero p' p
  | true, 1 => fun p p' => IsCornerZeroInfinity p' p
  | true, 2 => fun p p' => IsCornerIndexTwo k p p'
  | false, 0 => IsCornerZeroInfinity
  | false, 1 => IsCornerInfinityZero
  | false, 2 => IsNodeCorner k

lemma isNodeCorner_symm {k : Parameters} {p p' : ComplexTwoSpace} (h : IsNodeCorner k p p') : IsNodeCorner k p' p :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma isCornerGluing_neighborFace_iff_endCornerRelation (k : Parameters) (D : TubeFace) (j : Fin 3) (p p' : ComplexTwoSpace) :
    (IsCornerGluing k D (neighborFace D j) p p' ∨ IsCornerGluing k (neighborFace D j) D p' p) ↔ endCornerRelation k (isVertical D) j p p' := by
  cases D <;> fin_cases j <;> simp [IsCornerGluing, neighborFace, endCornerRelation, isVertical] <;>
    first | exact ⟨isCornerIndexTwo_symm, isCornerIndexTwo_symm⟩ | exact ⟨isNodeCorner_symm, isNodeCorner_symm⟩

lemma ne_neighborFace (D : TubeFace) (j : Fin 3) : D ≠ neighborFace D j := by
  cases D <;> fin_cases j <;> decide

lemma isVertical_neighborFace (D : TubeFace) (j : Fin 3) : isVertical (neighborFace D j) = (if j = 2 then isVertical D else !isVertical D) := by
  cases D <;> fin_cases j <;> rfl

lemma not_isCornerGluing_of_ne_neighborFace (k : Parameters) (D E : TubeFace) (hne : E ≠ D) (hn : ∀ j, E ≠ neighborFace D j) (p p' : ComplexTwoSpace) :
    ¬ (IsCornerGluing k D E p p' ∨ IsCornerGluing k E D p' p) := by
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  cases D <;> cases E <;> simp_all [neighborFace, IsCornerGluing]

def NeighborDepthMatches (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (p : ComplexTwoSpace) : Prop :=
  (∀ p' ∈ tubeDomain c.parameters (neighborFace D j), endCornerRelation c.parameters (isVertical D) j p p' → c.tubeDepth (neighborFace D j) p' = smoothRamp c.initialDepth (endDepth D j p.2)) ∧
  (c.initialDepth < endDepth D j p.2 → ∃ p' ∈ tubeDomain c.parameters (neighborFace D j), endCornerRelation c.parameters (isVertical D) j p p')

section
variable {c : ConstantChoice} (G : TubeChartFacts c) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ c.deepLocus D)
include G hp

lemma neighborDepthMatches_zero_of_isVertical (hD : isVertical D = true) : NeighborDepthMatches c D 0 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hdom, -⟩ := G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  rw [tubeLogWeight_of_isVertical hD] at h4; rw [tubeDomain_of_isVertical hD] at hdom
  have hE : isVertical (neighborFace D 0) = false := by rw [isVertical_neighborFace, hD]; rfl
  unfold NeighborDepthMatches; rw [tubeDomain_of_not_isVertical hE, (endDepth_of_isVertical hD p.2).1, hD]
  refine ⟨fun p' hp' hR => tubeDepth_eq_smoothRamp ?_ ?_, exists_mem_horizontalTubeDomain_isCornerInfinityZero N hdom h4⟩
  · rw [tubeLogWeight_of_not_isVertical hE]; exact horizontalTubeDepth_eq_of_isCornerInfinityZero N hdom h4 hp' hR (by linarith)
  · intro _; rw [tubeLogWeight_of_not_isVertical hE]; exact horizontalTubeDepth_eq_of_isCornerInfinityZero N hdom h4 hp' hR le_rfl

lemma neighborDepthMatches_one_of_isVertical (hD : isVertical D = true) : NeighborDepthMatches c D 1 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hdom, -⟩ := G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  rw [tubeLogWeight_of_isVertical hD] at h4; rw [tubeDomain_of_isVertical hD] at hdom
  have hE : isVertical (neighborFace D 1) = false := by rw [isVertical_neighborFace, hD]; rfl
  unfold NeighborDepthMatches; rw [tubeDomain_of_not_isVertical hE, (endDepth_of_isVertical hD p.2).2.1, hD]
  refine ⟨fun p' hp' hR => tubeDepth_eq_smoothRamp ?_ ?_, exists_mem_horizontalTubeDomain_isCornerZeroInfinity N hdom h4⟩
  · rw [tubeLogWeight_of_not_isVertical hE]; exact horizontalTubeDepth_eq_of_isCornerZeroInfinity N hdom h4 hR h03
  · intro _; rw [tubeLogWeight_of_not_isVertical hE]; exact horizontalTubeDepth_eq_of_isCornerZeroInfinity N hdom h4 hR (by linarith)

lemma neighborDepthMatches_two_of_isVertical (hD : isVertical D = true) : NeighborDepthMatches c D 2 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hdom, -⟩ := G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)
  have N := G.constantBounds
  rw [tubeLogWeight_of_isVertical hD] at h4; rw [tubeDomain_of_isVertical hD] at hdom
  have hE : isVertical (neighborFace D 2) = true := by rw [isVertical_neighborFace, hD]; rfl
  unfold NeighborDepthMatches; rw [tubeDomain_of_isVertical hE, (endDepth_of_isVertical hD p.2).2.2, hD]
  refine ⟨fun p' hp' hR => tubeDepth_eq_smoothRamp ?_ ?_, exists_mem_verticalTubeDomain_isCornerIndexTwo N hdom h4⟩
  · rw [tubeLogWeight_of_isVertical hE]; exact (verticalTubeDepth_eq_of_isCornerIndexTwo N hdom h4 hR).1
  · intro h; rw [tubeLogWeight_of_isVertical hE]; exact (verticalTubeDepth_eq_of_isCornerIndexTwo N hdom h4 hR).2 h

lemma neighborDepthMatches_zero_of_isVertical_eq_false (hD : isVertical D = false) : NeighborDepthMatches c D 0 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hdom, hrel⟩ := G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  rw [tubeDomain_of_not_isVertical hD] at hdom; rw [relativeNormalSize_of_not_isVertical hD] at hrel
  have hE : isVertical (neighborFace D 0) = true := by rw [isVertical_neighborFace, hD]; rfl
  unfold NeighborDepthMatches; rw [tubeDomain_of_isVertical hE, (endDepth_of_not_isVertical hD p.2).1, hD]
  refine ⟨fun p' hp' hR => tubeDepth_eq_smoothRamp ?_ ?_, exists_mem_verticalTubeDomain_isCornerZeroInfinity N hdom hrel⟩
  · rw [tubeLogWeight_of_isVertical hE]; exact verticalTubeDepth_eq_of_isCornerZeroInfinity N hdom hrel hR h03
  · intro _; rw [tubeLogWeight_of_isVertical hE]; exact verticalTubeDepth_eq_of_isCornerZeroInfinity N hdom hrel hR (by linarith)

lemma neighborDepthMatches_one_of_isVertical_eq_false (hD : isVertical D = false) : NeighborDepthMatches c D 1 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hdom, hrel⟩ := G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  rw [tubeDomain_of_not_isVertical hD] at hdom; rw [relativeNormalSize_of_not_isVertical hD] at hrel
  have hE : isVertical (neighborFace D 1) = true := by rw [isVertical_neighborFace, hD]; rfl
  unfold NeighborDepthMatches; rw [tubeDomain_of_isVertical hE, (endDepth_of_not_isVertical hD p.2).2.1, hD]
  refine ⟨fun p' hp' hR => tubeDepth_eq_smoothRamp ?_ ?_, exists_mem_verticalTubeDomain_isCornerInfinityZero N hdom hrel⟩
  · rw [tubeLogWeight_of_isVertical hE]; exact verticalTubeDepth_eq_of_isCornerInfinityZero N hdom hrel hR h03
  · intro _; rw [tubeLogWeight_of_isVertical hE]; exact verticalTubeDepth_eq_of_isCornerInfinityZero N hdom hrel hR (by linarith)

lemma neighborDepthMatches_two_of_isVertical_eq_false (hD : isVertical D = false) : NeighborDepthMatches c D 2 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hdom, hrel⟩ := G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  rw [tubeDomain_of_not_isVertical hD] at hdom; rw [relativeNormalSize_of_not_isVertical hD] at hrel
  have hE : isVertical (neighborFace D 2) = false := by rw [isVertical_neighborFace, hD]; rfl
  unfold NeighborDepthMatches; rw [tubeDomain_of_not_isVertical hE, (endDepth_of_not_isVertical hD p.2).2.2, hD]
  refine ⟨fun p' hp' hR => tubeDepth_eq_smoothRamp ?_ ?_, exists_mem_horizontalTubeDomain_isNodeCorner N hdom hrel⟩
  · rw [tubeLogWeight_of_not_isVertical hE]; exact horizontalTubeDepth_eq_of_isNodeCorner N hdom hrel hR h03
  · intro _; rw [tubeLogWeight_of_not_isVertical hE]; exact horizontalTubeDepth_eq_of_isNodeCorner N hdom hrel hR (by linarith)

lemma neighborDepthMatches_of_mem_deepLocus (j : Fin 3) : NeighborDepthMatches c D j p := by
  rcases Bool.eq_false_or_eq_true (isVertical D) with hD | hD <;> fin_cases j
  · exact neighborDepthMatches_zero_of_isVertical G hp hD
  · exact neighborDepthMatches_one_of_isVertical G hp hD
  · exact neighborDepthMatches_two_of_isVertical G hp hD
  · exact neighborDepthMatches_zero_of_isVertical_eq_false G hp hD
  · exact neighborDepthMatches_one_of_isVertical_eq_false G hp hD
  · exact neighborDepthMatches_two_of_isVertical_eq_false G hp hD

lemma mem_tubeDomain_of_mem_deepLocus : p ∈ tubeDomain c.parameters D := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact (G.mem_tubeDomain_of_le_tubeLogWeight D p h1 h2 h3 (by linarith)).1

lemma depth_neighborFace_tubeChart (j : Fin 3) : c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2 := by
  have hK := neighborDepthMatches_of_mem_deepLocus G hp j
  have hdom := mem_tubeDomain_of_mem_deepLocus G hp
  unfold ConstantChoice.depth ConstantChoice.neighbourDepth BubbleGluing.extendByZero
  split_ifs with h
  · obtain ⟨hq, hq'⟩ := h.choose_spec
    have hR := (isCornerGluing_neighborFace_iff_endCornerRelation c.parameters D j p _).1 ((G.tubeAtlas_parameters.tubeOverlapsAtCorners D (neighborFace D j) (ne_neighborFace D j) p hdom _ hq).1 hq'.symm)
    exact hK.1 _ hq hR
  · rcases le_or_gt (endDepth D j p.2) c.initialDepth with hb | hb
    · rw [smoothRamp_of_le hb]
    · obtain ⟨p', hp', hR⟩ := hK.2 hb
      exact absurd ⟨p', hp', ((G.tubeAtlas_parameters.tubeOverlapsAtCorners D (neighborFace D j) (ne_neighborFace D j) p hdom p' hp').2
        ((isCornerGluing_neighborFace_iff_endCornerRelation c.parameters D j p p').2 hR)).symm⟩ h

lemma depth_tubeChart_eq_zero_of_ne_neighborFace (E : TubeFace) (hne : E ≠ D) (hn : ∀ j, E ≠ neighborFace D j) : c.depth E (tubeChart c.parameters D p) = 0 := by
  have hdom := mem_tubeDomain_of_mem_deepLocus G hp
  unfold ConstantChoice.depth BubbleGluing.extendByZero
  split_ifs with h
  · obtain ⟨hq, hq'⟩ := h.choose_spec
    exact absurd ((G.tubeAtlas_parameters.tubeOverlapsAtCorners D E (Ne.symm hne) p hdom _ hq).1 hq'.symm) (not_isCornerGluing_of_ne_neighborFace c.parameters D E hne hn p _)
  · rfl

lemma depth_tubeChart_eq_tubeLogWeight : c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p := by
  have hdom := mem_tubeDomain_of_mem_deepLocus G hp
  unfold ConstantChoice.depth; rw [G.extendByZero_tubeChart D _ p hdom, tubeDepth_eq_tubeLogWeight_of_add_one_le hp.2.2.2.le]
end

end MonopoleEquations.TubeDepthCorners
