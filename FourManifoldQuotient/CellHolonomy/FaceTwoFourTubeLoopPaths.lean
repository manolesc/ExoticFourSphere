import FourManifoldQuotient.CellHolonomy.FaceTwoFourTubeBasePoints

open Set unitInterval Complex

noncomputable section

namespace FourManifoldQuotient
namespace FaceTwoFourTube

theorem forall_trans_apply_of_forall {X : Type} [TopologicalSpace X] {a b c : X} {P : X → Prop} (γ : Path a b)
    (δ : Path b c) (h1 : ∀ t, P (γ t)) (h2 : ∀ t, P (δ t)) : ∀ t, P (γ.trans δ t) := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact h1 _
  · exact h2 _

def topSegmentLeft := liftPath baseAngle (horizontalSegment 0 (-2) (3 / 10)) (isFarFromPlusMinusOne_horizontalSegment _ _ _ (by norm_num [lt_abs]))
def leftSegmentUpper := liftPath baseAngle (verticalSegment (-2) (3 / 10) 0) (isFarFromPlusMinusOne_verticalSegment _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]))
def leftSegmentLower := liftPath baseAngle (verticalSegment (-2) 0 (-1 / 2)) (isFarFromPlusMinusOne_verticalSegment _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]))
def bottomSegmentLeft := liftPath baseAngle (horizontalSegment (-2) 0 (-1 / 2)) (isFarFromPlusMinusOne_horizontalSegment _ _ _ (by norm_num [lt_abs]))
def centerSegmentUpper := liftPath baseAngle (verticalSegment 0 (3 / 10) 0) (isFarFromPlusMinusOne_verticalSegment _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]))
def centerSegmentLower := liftPath baseAngle (verticalSegment 0 0 (-1 / 2)) (isFarFromPlusMinusOne_verticalSegment _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]))
def bottomSegmentRight := liftPath baseAngle (horizontalSegment 0 2 (-1 / 2)) (isFarFromPlusMinusOne_horizontalSegment _ _ _ (by norm_num [lt_abs]))
def rightSegmentLower := liftPath baseAngle (verticalSegment 2 (-1 / 2) 0) (isFarFromPlusMinusOne_verticalSegment _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]))
def rightSegmentUpper := liftPath baseAngle (verticalSegment 2 0 (3 / 10)) (isFarFromPlusMinusOne_verticalSegment _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]))
def topSegmentRight := liftPath baseAngle (horizontalSegment 2 0 (3 / 10)) (isFarFromPlusMinusOne_horizontalSegment _ _ _ (by norm_num [lt_abs]))

def pathAroundMinusOne : Path basePoint loopBreakPoint := topSegmentLeft.trans (leftSegmentUpper.trans (leftSegmentLower.trans bottomSegmentLeft))
def verticalPath : Path basePoint loopBreakPoint := centerSegmentUpper.trans centerSegmentLower
def pathAroundPlusOne : Path loopBreakPoint basePoint := bottomSegmentRight.trans (rightSegmentLower.trans (rightSegmentUpper.trans topSegmentRight))

theorem faceMap_horizontalSegment_mem_chamberSlitSet (C : Fin 12) (x0 x1 y : ℝ) (hy : 1 / 10 < |y|) (h0 : y ≠ 0) (h1 : y + 1 / 10 ≠ 0)
    (t : I) : continuousFaceMap (tubePoint (horizontalSegment x0 x1 y t) baseAngle (isFarFromPlusMinusOne_horizontalSegment x0 x1 y hy t)) ∈ chamberSlitSet C := by
  apply continuousFaceMap_baseAngle_mem_chamberSlitSet
  · right; rw [horizontalSegment_im]; exact h0
  · right; rw [horizontalSegment_im]; exact h1
  · right; rw [horizontalSegment_im]; exact h1

theorem faceMap_verticalSegment_mem_chamberSlitSet (C : Fin 12) (x y0 y1 : ℝ) (h1 : 1 / 10 < |x - 1|) (h2 : 1 / 10 < |x + 1|)
    (s0 s1 s3 : ℤ) (hs : chamberSignVector C 0 = s0 ∧ chamberSignVector C 1 = s1 ∧ chamberSignVector C 3 = s3)
    (k0 : 0 < (s0 : ℝ) * (x - 1)) (k1 : 0 < (s1 : ℝ) * (x + 1))
    (k3 : 0 < (s3 : ℝ) * (x - 1)) (t : I) :
    continuousFaceMap (tubePoint (verticalSegment x y0 y1 t) baseAngle (isFarFromPlusMinusOne_verticalSegment x y0 y1 h1 h2 t)) ∈ chamberSlitSet C := by
  obtain ⟨e0, e1, e3⟩ := hs
  apply continuousFaceMap_baseAngle_mem_chamberSlitSet
  · left; rw [verticalSegment_re, e0]; exact k0
  · left; rw [verticalSegment_re, e1]; exact k1
  · left; rw [verticalSegment_re, e3]; exact k3

theorem faceMap_pathAroundMinusOne_mem_chamberSlitSet : ∀ t, continuousFaceMap (pathAroundMinusOne t) ∈ chamberSlitSet 9 := by
  refine forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 9) _ _ ?_
    (forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 9) _ _ ?_ (forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 9) _ _ ?_ ?_))
  · exact faceMap_horizontalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num) (by norm_num)
  · exact faceMap_verticalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]) (-1) (-1) (-1) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact faceMap_verticalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]) (-1) (-1) (-1) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact faceMap_horizontalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num) (by norm_num)

theorem faceMap_verticalPath_mem_chamberSlitSet : ∀ t, continuousFaceMap (verticalPath t) ∈ chamberSlitSet 7 := by
  refine forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 7) _ _ ?_ ?_
  · exact faceMap_verticalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]) (-1) 1 (-1) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact faceMap_verticalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]) (-1) 1 (-1) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem faceMap_pathAroundPlusOne_mem_chamberSlitSet : ∀ t, continuousFaceMap (pathAroundPlusOne t) ∈ chamberSlitSet 0 := by
  refine forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 0) _ _ ?_
    (forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 0) _ _ ?_ (forall_trans_apply_of_forall (P := fun x => continuousFaceMap x ∈ chamberSlitSet 0) _ _ ?_ ?_))
  · exact faceMap_horizontalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num) (by norm_num)
  · exact faceMap_verticalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]) 1 1 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact faceMap_verticalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num [lt_abs]) 1 1 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact faceMap_horizontalSegment_mem_chamberSlitSet _ _ _ _ (by norm_num [lt_abs]) (by norm_num) (by norm_num)

def angleArc (θa θb : ℝ) : Path (tubePoint baseCenter (Circle.exp θa) isFarFromPlusMinusOne_baseCenter) (tubePoint baseCenter (Circle.exp θb) isFarFromPlusMinusOne_baseCenter) where
  toFun t := tubePoint baseCenter (Circle.exp (θa + (t : ℝ) * (θb - θa))) isFarFromPlusMinusOne_baseCenter
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by simp
  target' := by simp

@[simp] theorem angleArc_apply (θa θb : ℝ) (t : I) :
    angleArc θa θb t = tubePoint baseCenter (Circle.exp (θa + (t : ℝ) * (θb - θa))) isFarFromPlusMinusOne_baseCenter := rfl

def angleArcToBreakPoint : Path basePoint angleLoopBreakPoint := angleArc (Real.pi / 2) (3 * Real.pi / 2)
def arcThreeHalfPiToFiveHalfPi : Path angleLoopBreakPoint (tubePoint baseCenter (Circle.exp (5 * Real.pi / 2)) isFarFromPlusMinusOne_baseCenter) :=
  angleArc (3 * Real.pi / 2) (5 * Real.pi / 2)

theorem neg_cos_pos_or_sin_ne_zero (θ : ℝ) (h1 : Real.pi / 2 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) :
    0 < -Real.cos θ ∨ Real.sin θ ≠ 0 := by
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · left
      have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
      linarith
    · right; rw [h2, sin_three_pi_div_two]; norm_num
  · right; rw [← h1, Real.sin_pi_div_two]; norm_num

theorem cos_pos_or_sin_ne_zero (θ : ℝ) (h1 : 3 * Real.pi / 2 ≤ θ) (h2 : θ ≤ 5 * Real.pi / 2) :
    0 < Real.cos θ ∨ Real.sin θ ≠ 0 := by
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · left
      have e : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by rw [Real.cos_sub_two_pi]
      rw [e]
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith
    · right
      rw [h2, show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
        Real.sin_pi_div_two]
      norm_num
  · right; rw [← h1, sin_three_pi_div_two]; norm_num

theorem faceMap_angleArcToBreakPoint_mem_chamberSlitSet : ∀ t, continuousFaceMap (angleArcToBreakPoint t) ∈ chamberSlitSet 1 := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hpi := Real.pi_pos
  apply continuousFaceMap_circleExp_mem_chamberSlitSet 1 baseCenter isFarFromPlusMinusOne_baseCenter (by simp [baseCenter]) _ (by simp [chamberSignVector])
  have hs : (chamberSignVector 1 4 : ℝ) = -1 := by simp [chamberSignVector]
  rw [hs, neg_one_mul]
  apply neg_cos_pos_or_sin_ne_zero <;> nlinarith

theorem faceMap_arcThreeHalfPiToFiveHalfPi_mem_chamberSlitSet : ∀ t, continuousFaceMap (arcThreeHalfPiToFiveHalfPi t) ∈ chamberSlitSet 0 := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hpi := Real.pi_pos
  apply continuousFaceMap_circleExp_mem_chamberSlitSet 0 baseCenter isFarFromPlusMinusOne_baseCenter (by simp [baseCenter]) _ (by simp [chamberSignVector])
  have hs : (chamberSignVector 0 4 : ℝ) = 1 := by simp [chamberSignVector]
  rw [hs, one_mul]
  apply cos_pos_or_sin_ne_zero <;> nlinarith

end FaceTwoFourTube
end FourManifoldQuotient

end
