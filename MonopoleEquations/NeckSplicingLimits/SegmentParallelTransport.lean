import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransportEstimates
variable {r s : ℕ}

theorem norm_le_one_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ‖g‖ ≤ 1 := by
  have h1 : ‖(1 : GaugeAmbientAlgebra r s)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
  have h2 := CStarRing.norm_star_mul_self (x := g)
  rw [hg.1] at h2
  nlinarith [norm_nonneg g]

theorem segmentParallelTransport_zero (x y : RealFourSpace) : segmentParallelTransport (0 : GaugePotential r s) x y = 1 := by
  have hex : ∃ T, IsSegmentParallelTransport (0 : GaugePotential r s) x y T := by
    refine ⟨fun _ => 1, rfl, fun σ _ => ?_⟩
    have : (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, (y - x) m • (0 : GaugePotential r s) (x + σ • (y - x)) m)) * (1 : GaugeAmbientAlgebra r s)) = 0 := by
      simp
    rw [this]
    exact hasDerivWithinAt_const _ _ _
  have hT := Classical.epsilon_spec hex
  set T := Classical.epsilon (IsSegmentParallelTransport (0 : GaugePotential r s) x y)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0) (fun σ hσ => hT.2 σ hσ)
    (fun σ _ => by simp) 1 (by simp)
  have : T 1 = T 0 := by
    have := hb
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  show T 1 = 1
  rw [this, hT.1]

theorem norm_segmentParallelTransport_sub_le [Fact SegmentTransportProperties] (A A' : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (hA' : ContinuousOn A' (segment ℝ x y)) : ‖segmentParallelTransport A x y - segmentParallelTransport A' x y‖ ≤ 2 * ∫ σ in (0 : ℝ)..1,
      ‖y - x‖ * ‖A (x + σ • (y - x)) - A' (x + σ • (y - x))‖ :=
  (((Fact.out : SegmentTransportProperties) r s ∅ A isOpen_empty convex_empty contDiffOn_empty).2.2.2 A' x y hA hA').1

theorem segmentParallelTransport_gaugeTransform [Fact SegmentTransportProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (O : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (hO : IsOpen O) (hs : segment ℝ x y ⊆ O) (hg : IsSmoothUnitaryOn g O) :
    segmentParallelTransport (gaugeTransform Frame.flat g A) x y = g y * segmentParallelTransport A x y * star (g x) :=
  (((Fact.out : SegmentTransportProperties) r s ∅ A isOpen_empty convex_empty contDiffOn_empty).2.2.2 A x y hA hA).2
    O g hO hs hg

theorem norm_mul_sub_mul_le_of_norm_le_one {a a' b b' : GaugeAmbientAlgebra r s} (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [e]
  calc ‖(a - a') * b + a' * (b - b')‖ ≤ ‖(a - a') * b‖ + ‖a' * (b - b')‖ := norm_add_le _ _
    _ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖a - a'‖ * 1 + 1 * ‖b - b'‖ := by gcongr
    _ = _ := by ring

theorem norm_conj_product_sub_le_sum (gY gY1 sx1 sw sq gQ gY' P1 P₂ P3 P4 b1 b2 b5 b6 V Pi : GaugeAmbientAlgebra r s)
    (u1 : gY ∈ unitary (GaugeAmbientAlgebra r s)) (u2 : gY1 ∈ unitary (GaugeAmbientAlgebra r s)) (u3 : sx1 ∈ unitary (GaugeAmbientAlgebra r s))
    (u4 : sw ∈ unitary (GaugeAmbientAlgebra r s)) (u5 : sq ∈ unitary (GaugeAmbientAlgebra r s)) (u6 : gQ ∈ unitary (GaugeAmbientAlgebra r s))
    (u7 : gY' ∈ unitary (GaugeAmbientAlgebra r s)) (hP₁ : P1 ∈ unitary (GaugeAmbientAlgebra r s)) (hP₂ : P₂ ∈ unitary (GaugeAmbientAlgebra r s))
    (v₃ : P3 ∈ unitary (GaugeAmbientAlgebra r s)) (hP₄ : P4 ∈ unitary (GaugeAmbientAlgebra r s)) (w1 : b1 ∈ unitary (GaugeAmbientAlgebra r s))
    (w2 : b2 ∈ unitary (GaugeAmbientAlgebra r s)) (w5 : b5 ∈ unitary (GaugeAmbientAlgebra r s)) (w6 : b6 ∈ unitary (GaugeAmbientAlgebra r s))
    (e1 e2 e3 e4 e5 e6 e7 e8 : ℝ)
    (h1 : ‖gY * P1 * star gY1 - b1‖ ≤ e1) (h2 : ‖gY1 * star sx1 - b2‖ ≤ e2)
    (h3 : ‖sx1 * P₂ * star sw - 1‖ ≤ e3) (h4 : ‖sw * P3 * star sq - 1‖ ≤ e4)
    (h5 : ‖sq * star gQ - b5‖ ≤ e5) (h6 : ‖gQ * P4 * star gY' - b6‖ ≤ e6)
    (h7 : ‖b1 * b2 - V‖ ≤ e7) (h8 : ‖b6 - Pi‖ ≤ e8) (hV : ‖V‖ ≤ 1) (hb5 : ‖b5‖ ≤ 1) :
    ‖gY * (P1 * P₂) * (P3 * P4) * star gY' - V * b5 * Pi‖ ≤ e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 := by
  have n := fun {x : GaugeAmbientAlgebra r s} (h : x ∈ unitary (GaugeAmbientAlgebra r s)) => norm_le_one_of_mem_unitary h
  have st := fun {x : GaugeAmbientAlgebra r s} (h : x ∈ unitary (GaugeAmbientAlgebra r s)) => Unitary.star_mem h
  have ss := fun {x : GaugeAmbientAlgebra r s} (h : x ∈ unitary (GaugeAmbientAlgebra r s)) => (Unitary.star_mul_self_of_mem h)
  set f1 := gY * P1 * star gY1
  set f2 := gY1 * star sx1
  set f3 := sx1 * P₂ * star sw
  set f4 := sw * P3 * star sq
  set f5 := sq * star gQ
  set f6 := gQ * P4 * star gY'
  have eq : gY * (P1 * P₂) * (P3 * P4) * star gY' = f1 * f2 * f3 * f4 * f5 * f6 := by
    simp only [f1, f2, f3, f4, f5, f6]
    have i1 : ∀ a b : GaugeAmbientAlgebra r s, a * star gY1 * (gY1 * b) = a * b := fun a b => by
      rw [mul_assoc, ← mul_assoc (star gY1), ss u2, one_mul]
    have i2 : ∀ a b : GaugeAmbientAlgebra r s, a * star sx1 * (sx1 * b) = a * b := fun a b => by
      rw [mul_assoc, ← mul_assoc (star sx1), ss u3, one_mul]
    have i3 : ∀ a b : GaugeAmbientAlgebra r s, a * star sw * (sw * b) = a * b := fun a b => by
      rw [mul_assoc, ← mul_assoc (star sw), ss u4, one_mul]
    have i4 : ∀ a b : GaugeAmbientAlgebra r s, a * star sq * (sq * b) = a * b := fun a b => by
      rw [mul_assoc, ← mul_assoc (star sq), ss u5, one_mul]
    have i5 : ∀ a b : GaugeAmbientAlgebra r s, a * star gQ * (gQ * b) = a * b := fun a b => by
      rw [mul_assoc, ← mul_assoc (star gQ), ss u6, one_mul]
    calc gY * (P1 * P₂) * (P3 * P4) * star gY'
        = gY * P1 * (P₂ * (P3 * (P4 * star gY'))) := by noncomm_ring
      _ = gY * P1 * star gY1 * (gY1 * (P₂ * (P3 * (P4 * star gY')))) := (i1 _ _).symm
      _ = gY * P1 * star gY1 * gY1 * (P₂ * (P3 * (P4 * star gY'))) := by noncomm_ring
      _ = gY * P1 * star gY1 * gY1 * star sx1 * (sx1 * (P₂ * (P3 * (P4 * star gY')))) := (i2 _ _).symm
      _ = gY * P1 * star gY1 * gY1 * star sx1 * sx1 * P₂ * (P3 * (P4 * star gY')) := by noncomm_ring
      _ = gY * P1 * star gY1 * gY1 * star sx1 * sx1 * P₂ * star sw * (sw * (P3 * (P4 * star gY'))) :=
          (i3 _ _).symm
      _ = gY * P1 * star gY1 * gY1 * star sx1 * sx1 * P₂ * star sw * sw * P3 * (P4 * star gY') := by
          noncomm_ring
      _ = gY * P1 * star gY1 * gY1 * star sx1 * sx1 * P₂ * star sw * sw * P3 * star sq * (sq * (P4 * star gY')) :=
          (i4 _ _).symm
      _ = gY * P1 * star gY1 * gY1 * star sx1 * sx1 * P₂ * star sw * sw * P3 * star sq * sq * (P4 * star gY') := by
          noncomm_ring
      _ = gY * P1 * star gY1 * gY1 * star sx1 * sx1 * P₂ * star sw * sw * P3 * star sq * sq * star gQ * (gQ * (P4 * star gY')) :=
          (i5 _ _).symm
      _ = _ := by noncomm_ring
  have uf1 : f1 ∈ unitary (GaugeAmbientAlgebra r s) := mul_mem (mul_mem u1 hP₁) (st u2)
  have uf2 : f2 ∈ unitary (GaugeAmbientAlgebra r s) := mul_mem u2 (st u3)
  have uf3 : f3 ∈ unitary (GaugeAmbientAlgebra r s) := mul_mem (mul_mem u3 hP₂) (st u4)
  have uf4 : f4 ∈ unitary (GaugeAmbientAlgebra r s) := mul_mem (mul_mem u4 v₃) (st u5)
  have uf5 : f5 ∈ unitary (GaugeAmbientAlgebra r s) := mul_mem u5 (st u6)
  have uf6 : f6 ∈ unitary (GaugeAmbientAlgebra r s) := mul_mem (mul_mem u6 hP₄) (st u7)
  have k2 := norm_mul_sub_mul_le_of_norm_le_one (a := f1) (b := f2) (a' := b1) (b' := b2) (n w1) (n uf2)
  have k3 := norm_mul_sub_mul_le_of_norm_le_one (a := f1 * f2) (b := f3) (a' := b1 * b2) (b' := 1) (n (mul_mem w1 w2)) (n uf3)
  have k4 := norm_mul_sub_mul_le_of_norm_le_one (a := f1 * f2 * f3) (b := f4) (a' := b1 * b2 * 1) (b' := 1)
    (n (mul_mem (mul_mem w1 w2) (one_mem _))) (n uf4)
  have k5 := norm_mul_sub_mul_le_of_norm_le_one (a := f1 * f2 * f3 * f4) (b := f5) (a' := b1 * b2 * 1 * 1) (b' := b5)
    (n (mul_mem (mul_mem (mul_mem w1 w2) (one_mem _)) (one_mem _))) (n uf5)
  have k6 := norm_mul_sub_mul_le_of_norm_le_one (a := f1 * f2 * f3 * f4 * f5) (b := f6) (a' := b1 * b2 * 1 * 1 * b5) (b' := b6)
    (n (mul_mem (mul_mem (mul_mem (mul_mem w1 w2) (one_mem _)) (one_mem _)) w5)) (n uf6)
  have k7 : ‖b1 * b2 * 1 * 1 * b5 * b6 - V * b5 * Pi‖ ≤ e7 + e8 := by
    have : b1 * b2 * 1 * 1 * b5 * b6 = (b1 * b2) * b5 * b6 := by noncomm_ring
    rw [this]
    have := norm_mul_sub_mul_le_of_norm_le_one (a := b1 * b2 * b5) (b := b6) (a' := V * b5) (b' := Pi)
      (by calc ‖V * b5‖ ≤ ‖V‖ * ‖b5‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := by gcongr
            _ = 1 := by ring) (n w6)
    have h' := norm_mul_sub_mul_le_of_norm_le_one (a := b1 * b2) (b := b5) (a' := V) (b' := b5) hV hb5
    simp only [sub_self, norm_zero, add_zero] at h'
    linarith
  rw [eq]
  calc ‖f1 * f2 * f3 * f4 * f5 * f6 - V * b5 * Pi‖
      ≤ ‖f1 * f2 * f3 * f4 * f5 * f6 - b1 * b2 * 1 * 1 * b5 * b6‖ +
        ‖b1 * b2 * 1 * 1 * b5 * b6 - V * b5 * Pi‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

end NeckTransportEstimates
end MonopoleEquations
