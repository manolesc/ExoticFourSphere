import MonopoleEquations.CuspNeckDensities.TwoLogCosecantProfileDerivBounds
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

def scaledTwoLogCosecant : ℝ × (ℝ × ℝ) → ℝ := fun p =>
  -2 * Real.log p.2.2 - 2 * Real.log (Real.sinc (π * p.1 * p.2.1 * p.2.2))
def scaledTwoLogCosecantDomain : Set (ℝ × (ℝ × ℝ)) := {p | 0 < p.2.2 ∧ |p.1 * p.2.1 * p.2.2| < 1}
def compactParameterBox : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) (1 / 2) ×ˢ closedBall ((1, 1) : ℝ × ℝ) (1 / 4)
abbrev NonnegProductLeHalf := {q : ℝ × ℝ // 0 ≤ q.1 ∧ 0 < q.2 ∧ q.1 * q.2 ≤ 1 / 2}

theorem isOpen_scaledTwoLogCosecantDomain : IsOpen scaledTwoLogCosecantDomain :=
  (isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).abs continuous_const)

theorem contDiffOn_scaledTwoLogCosecant : ContDiffOn ℝ ∞ scaledTwoLogCosecant scaledTwoLogCosecantDomain := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => Real.sinc (π * p.1 * p.2.1 * p.2.2)) :=
    contDiff_sinc.comp (((contDiff_const.mul contDiff_fst).mul contDiff_snd.fst).mul contDiff_snd.snd)
  unfold scaledTwoLogCosecant
  refine ((contDiffOn_const.mul (contDiff_snd.snd.contDiffOn.log ?_)).sub
    (contDiffOn_const.mul (hs.contDiffOn.log ?_)))
  · intro p hp
    obtain ⟨h1, _⟩ : 0 < p.2.2 ∧ |p.1 * p.2.1 * p.2.2| < 1 := hp
    exact h1.ne'
  · intro p hp
    obtain ⟨_, h2⟩ : 0 < p.2.2 ∧ |p.1 * p.2.1 * p.2.2| < 1 := hp
    have h := abs_lt.1 h2
    have e : π * p.1 * p.2.1 * p.2.2 = π * (p.1 * p.2.1 * p.2.2) := by ring
    have hpi := Real.pi_pos
    exact (sinc_pos _ (by rw [e]; nlinarith) (by rw [e]; nlinarith)).ne'

theorem isSmoothNear_scaledTwoLogCosecant_of_mem {y : ℝ × (ℝ × ℝ)} (hy : y ∈ scaledTwoLogCosecantDomain) : IsSmoothNear scaledTwoLogCosecant y := by
  filter_upwards [isOpen_scaledTwoLogCosecantDomain.mem_nhds hy] with z hz
  exact contDiffOn_scaledTwoLogCosecant.contDiffAt (isOpen_scaledTwoLogCosecantDomain.mem_nhds hz)

theorem bounds_of_mem_closedBall_one_one_quarter {t : ℝ × ℝ} (ht : t ∈ closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) :
    3 / 4 ≤ t.1 ∧ t.1 ≤ 5 / 4 ∧ 3 / 4 ≤ t.2 ∧ t.2 ≤ 5 / 4 := by
  simp only [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at ht
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem compactParameterBox_subset_domain : compactParameterBox ⊆ scaledTwoLogCosecantDomain := by
  intro p hp
  obtain ⟨⟨hy0, hy1⟩, ht⟩ := mem_prod.1 hp
  obtain ⟨a1, a2, a3, a4⟩ := bounds_of_mem_closedBall_one_one_quarter ht
  show 0 < p.2.2 ∧ |p.1 * p.2.1 * p.2.2| < 1
  refine ⟨by linarith, abs_lt.2 ⟨?_, ?_⟩⟩
  · have := mul_nonneg (mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ p.2.1)) (by linarith : (0 : ℝ) ≤ p.2.2)
    linarith
  · have h1 : p.1 * p.2.1 ≤ 1 / 2 * (5 / 4) := mul_le_mul hy1 a2 (by linarith) (by norm_num)
    have h2 : p.1 * p.2.1 * p.2.2 ≤ 1 / 2 * (5 / 4) * (5 / 4) :=
      mul_le_mul h1 a4 (by linarith) (by norm_num)
    linarith

theorem isCompact_compactParameterBox : IsCompact compactParameterBox := isCompact_Icc.prod (isCompact_closedBall _ _)

theorem mk_mul_zero_add_inr_eq (q1 q2 : ℝ) (t : ℝ × ℝ) :
    ((q1 * q2, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) + ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) t = (q1 * q2, t) := by
  ext <;> simp

theorem scaledTwoLogCosecant_mk_mul_zero_add_inr (q1 q2 : ℝ) (t : ℝ × ℝ) (hq : 0 < q2) (ht : 0 < t.2) :
    scaledTwoLogCosecant (((q1 * q2, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) + ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) t) =
      twoLogCosecantProfile (q1 * t.1) (q2 * t.2) + 2 * Real.log q2 := by
  rw [mk_mul_zero_add_inr_eq]
  unfold scaledTwoLogCosecant twoLogCosecantProfile
  rw [Real.log_mul hq.ne' ht.ne', show π * (q1 * t.1) * (q2 * t.2) = π * (q1 * q2) * t.1 * t.2 by ring]
  ring

theorem hasUniformDerivBounds_scaledTwoLogCosecantProfile [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) :
    HasUniformDerivBounds k (fun _ : {q : ℝ × ℝ // 0 ≤ q.1 ∧ 0 < q.2 ∧ q.1 * q.2 ≤ 1 / 2} =>
      closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1
    fun q t => twoLogCosecantProfile (q.1.1 * t.1) (q.1.2 * t.2) + 2 * Real.log q.1.2 := by
  obtain ⟨hAlg⟩ := (inferInstance : Fact UniformDerivBoundsClosedUnderAlgebra)
  obtain ⟨hComp⟩ := (inferInstance : Fact UniformDerivBoundsClosedUnderComp)
  have hA := @hAlg NonnegProductLeHalf (ℝ × ℝ) (ℝ × (ℝ × ℝ)) ℝ ℝ _ _ _ _ _ _ _ _ k
    (fun _ => closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1 1
  have hA' := @hAlg NonnegProductLeHalf (ℝ × ℝ) ℝ ℝ ℝ _ _ _ _ _ _ _ _ k
    (fun _ => closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1 1
  have hC := @hComp NonnegProductLeHalf (ℝ × ℝ) (ℝ × (ℝ × ℝ)) ℝ _ _ _ _ _ _ k
    (fun _ => closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1
  have hg : HasUniformDerivBounds k (fun _ : NonnegProductLeHalf => closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) 1
      (fun (q : NonnegProductLeHalf) (x : ℝ × ℝ) => ((q.1.1 * q.1.2, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) +
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) x) := by
    refine hA.2.1 (fun q => ((q.1.1 * q.1.2, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)))
      (fun _ => ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) ⟨2, fun q => ⟨?_, fun x hx => ?_⟩⟩
      (fun _ => zero_le_one)
    · simp only [Pi.one_apply, mul_one]
      exact (ContinuousLinearMap.norm_inr_le_one ..).trans (by norm_num)
    · obtain ⟨a1, a2, a3, a4⟩ := bounds_of_mem_closedBall_one_one_quarter hx
      have hy0 : 0 ≤ q.1.1 * q.1.2 := mul_nonneg q.2.1 q.2.2.1.le
      have hy1 := q.2.2.2
      simp only [Pi.one_apply, mul_one]
      rw [mk_mul_zero_add_inr_eq, norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_le, abs_le, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmaps : ∀ q : NonnegProductLeHalf, MapsTo (fun x : ℝ × ℝ => ((q.1.1 * q.1.2, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) +
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) x) (closedBall ((1, 1) : ℝ × ℝ) (1 / 4)) compactParameterBox := by
    intro q x hx
    simp only
    rw [mk_mul_zero_add_inr_eq]
    exact mem_prod.2 ⟨⟨mul_nonneg q.2.1 q.2.2.1.le, q.2.2.2⟩, hx⟩
  have hF := (hC.2.1 compactParameterBox scaledTwoLogCosecant _ (fun (q : NonnegProductLeHalf) (x : ℝ × ℝ) => ((q.1.1 * q.1.2, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) +
    ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) x) isCompact_compactParameterBox (fun y hy => isSmoothNear_scaledTwoLogCosecant_of_mem (compactParameterBox_subset_domain hy)) hg hmaps).1
  refine hA'.2.2.2.1 _ _ hF ?_
  intro q x hx
  obtain ⟨_, _, a3, _⟩ := bounds_of_mem_closedBall_one_one_quarter hx
  have hpos : 0 < x.2 := by linarith
  filter_upwards [(continuous_snd.tendsto x).eventually (lt_mem_nhds hpos)] with t ht
  exact (scaledTwoLogCosecant_mk_mul_zero_add_inr q.1.1 q.1.2 t q.2.2.1 ht).symm

end LogCosecantProfile

namespace SurfaceDegenerationHypotheses

theorem twoLogCosecantProfileProperties [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsClosedUnderAlgebra] : TwoLogCosecantProfileProperties where
  contDiffOn := LogCosecantProfile.contDiffOn_twoLogCosecantProfile
  eq_two_mul_log := LogCosecantProfile.twoLogCosecantProfile_inv_eq_two_mul_log
  apply_sub_eq := LogCosecantProfile.twoLogCosecantProfile_inv_sub
  deriv_nonpos_and_ge_neg_two_div := LogCosecantProfile.deriv_twoLogCosecantProfile_bounds
  deriv_deriv_eq_two_mul_exp := LogCosecantProfile.deriv_deriv_twoLogCosecantProfile_eq_and_ge
  exp_le_nine_div_sq := LogCosecantProfile.exp_twoLogCosecantProfile_le
  hasUniformDerivBounds := LogCosecantProfile.hasUniformDerivBounds_scaledTwoLogCosecantProfile

instance instFactTwoLogCosecantProfileProperties [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsClosedUnderAlgebra] : Fact TwoLogCosecantProfileProperties :=
  ⟨twoLogCosecantProfileProperties⟩

end SurfaceDegenerationHypotheses
end MonopoleEquations
