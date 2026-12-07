import MonopoleEquations.BubbleTreeModels.DistControlledTreeFamily
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl

def IsBoundedWithJointDistBound {d : ℕ} {E W : Type} [NormedAddCommGroup E] [NormedAddCommGroup W] (f : StandardInnerSpace d → E → W) (S : Set (StandardInnerSpace d))
    (Q : Set E) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ x ∈ S, ∀ u ∈ Q, ‖f x u‖ ≤ L) ∧
    ∀ x ∈ S, ∀ x' ∈ S, ∀ u ∈ Q, ∀ u' ∈ Q, ‖f x u - f x' u'‖ ≤ L * (dist x x' + ‖u - u'‖)

theorem IsBoundedWithJointDistBound.norm_sub_le_mul_dist_of_mem {d : ℕ} {E W : Type} [NormedAddCommGroup E] [NormedAddCommGroup W] {f : StandardInnerSpace d → E → W}
    {S : Set (StandardInnerSpace d)} {Q : Set E} {L : ℝ} (h : IsBoundedWithJointDistBound f S Q L) {x x' : StandardInnerSpace d} (hx : x ∈ S) (hx' : x' ∈ S) {u : E}
    (hu : u ∈ Q) : ‖f x u - f x' u‖ ≤ L * dist x x' := by
  simpa using h.2.2 x hx x' hx' u hu u hu

theorem norm_sub_le_norm_iteratedFDeriv_zero_sub {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f g : E → W) (u : E) : ‖f u - g u‖ ≤ ‖iteratedFDeriv ℝ 0 f u - iteratedFDeriv ℝ 0 g u‖ := by
  have e := (iteratedFDeriv ℝ 0 f u - iteratedFDeriv ℝ 0 g u).le_opNorm (fun _ => 0)
  simpa using e

theorem norm_fderiv_sub_le_norm_iteratedFDeriv_one_sub {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f g : E → W) (u : E) : ‖fderiv ℝ f u - fderiv ℝ g u‖ ≤ ‖iteratedFDeriv ℝ 1 f u - iteratedFDeriv ℝ 1 g u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have e := (iteratedFDeriv ℝ 1 f u - iteratedFDeriv ℝ 1 g u).le_opNorm (fun _ => v)
  simpa using e

theorem exists_isBoundedWithJointDistBound_of_iteratedFDerivTwo {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : StandardInnerSpace d → RealFourSpace → W}
    {D : Set (StandardInnerSpace d)} {U : Set RealFourSpace} {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D) (hU : IsOpen U)
    (hs : ∀ x ∈ D, ContDiffOn ℝ 1 (F x) U) (h2 : MonopoleEquations.IteratedFDerivTwoDistBoundedOnCompacts D U F) {Q : Set RealFourSpace} (hQ : IsCompact Q)
    (hQc : Convex ℝ Q) (hQU : Q ⊆ U) : ∃ L, IsBoundedWithJointDistBound F (D ∩ closedBall x₀ 1) Q L := by
  obtain ⟨C, hC⟩ := h2 Q hQU hQ
  set C' := max C 0
  have e0 : ∀ ζ ∈ D, ∀ ζ' ∈ D, ∀ u ∈ Q, ‖F ζ u - F ζ' u‖ ≤ C' * dist ζ ζ' := fun ζ hζ ζ' hζ' u hu =>
    ((norm_sub_le_norm_iteratedFDeriv_zero_sub _ _ u).trans (hC ζ hζ ζ' hζ' u hu 0 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have e1 : ∀ ζ ∈ D, ∀ ζ' ∈ D, ∀ u ∈ Q, ‖fderiv ℝ (F ζ) u - fderiv ℝ (F ζ') u‖ ≤ C' * dist ζ ζ' :=
    fun ζ hζ ζ' hζ' u hu => ((norm_fderiv_sub_le_norm_iteratedFDeriv_one_sub _ _ u).trans (hC ζ hζ ζ' hζ' u hu 1 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  obtain ⟨M0, hM0, hb0⟩ := exists_norm_le_of_isCompact_of_continuousOn hQ ((hs x₀ hx₀).continuousOn.mono hQU)
  obtain ⟨M1, hM1, hb1⟩ := exists_norm_le_of_isCompact_of_continuousOn hQ (((hs x₀ hx₀).continuousOn_fderiv_of_isOpen hU le_rfl).mono hQU)
  have hC0 : 0 ≤ C' := le_max_right _ _
  refine ⟨max (M0 + C') (M1 + C'), by positivity, fun x hx u hu => ?_, fun x hx x' hx' u hu u' hu' => ?_⟩
  · have := e0 x hx.1 x₀ hx₀ u hu
    have h1 : dist x x₀ ≤ 1 := hx.2
    have := norm_le_norm_add_norm_sub' (F x u) (F x₀ u)
    nlinarith [hb0 u hu, le_max_left (M0 + C') (M1 + C'), norm_nonneg (F x u - F x₀ u)]
  · have hd : ∀ v ∈ Q, ‖fderiv ℝ (F x') v‖ ≤ M1 + C' := fun v hv => by
      have := e1 x' hx'.1 x₀ hx₀ v hv
      have h1 : dist x' x₀ ≤ 1 := hx'.2
      have := norm_le_norm_add_norm_sub' (fderiv ℝ (F x') v) (fderiv ℝ (F x₀) v)
      nlinarith [hb1 v hv]
    have mv := hQc.norm_image_sub_le_of_norm_fderiv_le (f := F x') (fun v hv =>
      ((hs x' hx'.1).differentiableOn one_ne_zero v (hQU hv)).differentiableAt (hU.mem_nhds (hQU hv))) hd hu' hu
    have e := e0 x hx.1 x' hx'.1 u hu
    calc ‖F x u - F x' u'‖ ≤ ‖F x u - F x' u‖ + ‖F x' u - F x' u'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C' * dist x x' + (M1 + C') * ‖u - u'‖ := add_le_add e mv
      _ ≤ max (M0 + C') (M1 + C') * (dist x x' + ‖u - u'‖) := by
        have h3 : C' ≤ max (M0 + C') (M1 + C') := by
          have := le_max_left (M0 + C') (M1 + C'); linarith
        have h4 := le_max_right (M0 + C') (M1 + C')
        nlinarith [dist_nonneg (x := x) (y := x'), norm_nonneg (u - u')]

end MonopoleEquations.CoordinateDistControl
