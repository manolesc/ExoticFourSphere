import MonopoleEquations.APrioriEstimates.PerturbationAdjointEstimate
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.LocalSupremumBound
open MonopoleEquations

theorem iteratedFDerivBoundedOn_mono {u : RealFourSpace → ℝ} {S T : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : IteratedFDerivBoundedOn u S k K)
    (hT : T ⊆ S) (hk : k' ≤ k) : IteratedFDerivBoundedOn u T k' K :=
  fun x hx j hj => h x (hT hx) j (hj.trans hk)

theorem frameBoundedOn_mono {e : Frame} {S T : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hT : T ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e T k' K :=
  fun x hx => ⟨(h x (hT hx)).1, fun j hj => (h x (hT hx)).2 j (hj.trans hk)⟩

theorem abs_unitSelfDualI_le_one (a : Fin 3) : |unitSelfDualI a| ≤ 1 := by
  fin_cases a <;> simp [unitSelfDualI]

theorem norm_polarizedMomentMap_self_le (a : Fin 3) (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v v‖ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖v‖ ^ 2 := by
  calc ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v v‖ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v‖ * ‖v‖ := (bifundamentalDoubletFirstRep.polarizedMomentMap a v).le_opNorm _
    _ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖v‖ * ‖v‖ := by gcongr; exact (bifundamentalDoubletFirstRep.polarizedMomentMap a).le_opNorm _
    _ = ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖v‖ ^ 2 := by ring

theorem le_of_quartic_le_quadratic_sub_sq {t g M c : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (h : t ^ 4 / 3 ≤ M * t ^ 2 + c * g * t - g ^ 2) : t ≤ 3 * (M + c ^ 2 / 4) + 1 := by
  have h1 : t ^ 4 / 3 ≤ (M + c ^ 2 / 4) * t ^ 2 := by nlinarith [sq_nonneg (g - c * t / 2)]
  by_contra hlt
  push_neg at hlt
  set N := M + c ^ 2 / 4
  have hN : 0 ≤ N := by positivity
  have ht1 : 3 * N + 1 < t := hlt
  have ht2 : 3 * N < t ^ 2 := by nlinarith
  have : 3 * N * t ^ 2 < t ^ 2 * t ^ 2 := by
    have : 0 < t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem le_of_nonpos_second_order_combination {t g s Y Z X S E C₁ C₂ : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hlap : 2 * (s / 4 * t ^ 2 + (Y + Z) - X) + 2 * g ^ 2 ≤ 0) (hmu : t ^ 4 / 3 ≤ Z)
    (hY : -(E * t ^ 2) ≤ Y) (hX : X ≤ (|C₁| * t + |C₂| * g) * t) (hs : -|S| ≤ s) :
    t ≤ 3 * ((|S| / 4 + |E| + |C₁|) + |C₂| ^ 2 / 4) + 1 := by
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hE0 : E ≤ |E| := le_abs_self E
  have key : t ^ 4 / 3 ≤ (|S| / 4 + |E| + |C₁|) * t ^ 2 + |C₂| * g * t - g ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs ht2, mul_le_mul_of_nonneg_right hE0 ht2]
  exact le_of_quartic_le_quadratic_sub_sq ht hg (by positivity) (abs_nonneg _) key

end MonopoleEquations.LocalSupremumBound

namespace MonopoleEquations
open LocalSupremumBound

theorem spinorNormBoundAtLocalMax_holds [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact GaugeConnectionIdentities] [Fact SpinorSecondOrderCurvatureIdentities] [Fact ScalarIdentities] [Fact LocalMaxAndSecondDerivInCoordinates]
    [Fact WeightedMomentMapNormSqLowerBounds] [Fact CurvatureOfInducedConnections] : SpinorNormBoundAtLocalMax := by
  intro K
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨C₁, C₂, hadj⟩ := exists_norm_adjoint_apply_le_of_eq_perturbation (K := K)
  obtain ⟨S, hS⟩ := exists_abs_scalarCurvature_le (K := K)
  obtain ⟨P, hP⟩ := exists_norm_quarterTwistSelfDualCurvature_le (K := K)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * |K| * (|P| + 1) * ∑ a : Fin 3, ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ := ⟨_, rfl⟩
  refine ⟨3 * ((|S| / 4 + |E| + |C₁|) + |C₂| ^ 2 / 4) + 1, ?_⟩
  intro δ₀ n hT D f ρ hU hFr hf hρ hok r hr hr1 hpin hmax
  obtain ⟨U, hUdef⟩ : ∃ U : Set RealFourSpace, U = ball (0 : RealFourSpace) r := ⟨_, rfl⟩
  rw [← hUdef] at hpin
  have h0 : (0 : RealFourSpace) ∈ U := hUdef ▸ mem_ball_self hr
  have hsub : U ⊆ D.domain := by rw [hU, hUdef]; exact ball_subset_ball hr1
  have he : D.frame.IsSmoothOn U := hpin.isSmooth.frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ D.potential U := hpin.isSmooth.potential_contDiffOn
  have hΦ : ContDiffOn ℝ ∞ D.spinor U := hpin.isSmooth.spinor_contDiffOn
  have hB2 : FrameBoundedOn D.frame U 2 K := frameBoundedOn_mono hFr hsub (by norm_num)
  have hf2 : IteratedFDerivBoundedOn f U 2 K := iteratedFDerivBoundedOn_mono hf hsub (by norm_num)
  have hρ2 : IteratedFDerivBoundedOn ρ U 2 K := iteratedFDerivBoundedOn_mono hρ hsub (by norm_num)
  have hSD : LocalSupremumBound.BoundedSecondOrderDataAt K (D.frame, f, ρ) 0 := ⟨U, he, hB2, hf2, hρ2, hpin.contDiffOn_f, hpin.contDiffOn_rho, h0⟩
  have ht0 : 0 ≤ ‖D.spinor 0‖ := norm_nonneg _
  have hg0 : 0 ≤ ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor 0‖ := norm_nonneg _
  have hmax2 : IsLocalMax (fun y => ‖D.spinor y‖ ^ 2) 0 :=
    Filter.Eventually.mono hmax fun y hy => pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hcd : ContDiffAt ℝ 2 (fun y => ‖D.spinor y‖ ^ 2) 0 :=
    ((hΦ.contDiffAt (he.isOpen.mem_nhds h0)).norm_sq ℝ).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | norm_cast)
  have hlap := ((Fact.out : LocalMaxAndSecondDerivInCoordinates).covariantDeriv_eq_zero_and_nonpos_of_isLocalMax he 0 h0 hcd hmax2).2
  have hmet := ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hV he hA).2.1
  rw [(Fact.out : ScalarIdentities).traceSecondCovariantDeriv_normSq he hmet hΦ 0 h0] at hlap
  have hW := (Fact.out : SpinorSecondOrderCurvatureIdentities).chiralOperatorAdjoint_comp_eq hV he hA hΦ 0 h0
  have hlapΦ : divCovariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor 0 = (D.frame.scalarCurvature 0 / 4) • D.spinor 0 +
      bifundamentalDoubletFirstRep.imQuaternionTensorAction (fun a => selfDualFieldStrength D.frame D.potential 0 a) (D.spinor 0) - bifundamentalDoubletFirstRep.chiralOperatorAdjoint D.frame D.potential (bifundamentalDoubletFirstRep.chiralOperator D.frame D.potential D.spinor) 0 := by
    rw [hW]; abel
  have hfP : ∀ a, selfDualFieldStrength D.frame D.potential 0 a = D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0 + InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (D.spinor 0) a) := by
    intro a
    simp [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual, QuaternionicRepresentation.scaledMomentMap, QuaternionicRepresentation.momentMap]
  have hcl : ⟪bifundamentalDoubletFirstRep.imQuaternionTensorAction (fun a => selfDualFieldStrength D.frame D.potential 0 a) (D.spinor 0), D.spinor 0⟫ =
      ∑ a, ⟪D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0, bifundamentalDoubletFirstRep.polarizedMomentMap a (D.spinor 0) (D.spinor 0)⟫ + bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (D.spinor 0) := by
    rw [QuaternionicRepresentation.inner_imQuaternionTensorAction, QuaternionicRepresentation.weightedMomentMapNormSq_eq_sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hfP, inner_add_left]; rfl
  have hmu : ‖D.spinor 0‖ ^ 4 / 3 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (D.spinor 0) := by
    have := ((Fact.out : WeightedMomentMapNormSqLowerBounds) 1 3 le_rfl).1 (by norm_num) (D.spinor 0)
    have e1 : firstRepCouplings = doubletCouplings 1 3 := rfl
    rw [e1]; linarith only [this]
  have hη : ∀ a, ‖D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0‖ ≤ 2 * |K| * (|P| + 1) := by
    intro a
    have heq := hpin.curvatureResidual_eq a 0 h0
    have hη' : D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0 = (ρ 0 * (quarterTwistSelfDualCurvature D.frame f 0 a - unitSelfDualI a)) • n (D.spinor 0) := by
      have : (D.restrict U).curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0 = D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0 := rfl
      rw [← this, heq]; simp [curvatureEquationRhs]; rfl
    rw [hη', norm_smul]
    have hρ0 : |ρ 0| ≤ |K| := by
      have := hρ 0 (by rw [hU]; exact mem_ball_self one_pos) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have hph : |quarterTwistSelfDualCurvature D.frame f 0 a| ≤ |P| := by
      have := (PiLp.norm_apply_le (quarterTwistSelfDualCurvature D.frame f 0) a).trans (hP (D.frame, f, ρ) 0 hSD)
      rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have hn := hT.norm_le_two (D.spinor 0)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |quarterTwistSelfDualCurvature D.frame f 0 a - unitSelfDualI a| ≤ |P| + 1 :=
      (abs_sub _ _).trans (add_le_add hph (abs_unitSelfDualI_le_one a))
    calc |ρ 0| * |quarterTwistSelfDualCurvature D.frame f 0 a - unitSelfDualI a| * ‖n (D.spinor 0)‖ ≤ |K| * (|P| + 1) * 2 := by gcongr
      _ = 2 * |K| * (|P| + 1) := by ring
  have hterm : ∀ a, -(2 * |K| * (|P| + 1) * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖D.spinor 0‖ ^ 2)) ≤
      ⟪D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0, bifundamentalDoubletFirstRep.polarizedMomentMap a (D.spinor 0) (D.spinor 0)⟫ := by
    intro a
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0) (bifundamentalDoubletFirstRep.polarizedMomentMap a (D.spinor 0) (D.spinor 0)))
    have h3 : ‖D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap a (D.spinor 0) (D.spinor 0)‖ ≤
        2 * |K| * (|P| + 1) * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖D.spinor 0‖ ^ 2) :=
      mul_le_mul (hη a) (norm_polarizedMomentMap_self_le a (D.spinor 0)) (norm_nonneg _) (by positivity)
    linarith only [h2, h3]
  have hsum : -(E * ‖D.spinor 0‖ ^ 2) ≤ ∑ a, ⟪D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a 0, bifundamentalDoubletFirstRep.polarizedMomentMap a (D.spinor 0) (D.spinor 0)⟫ := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => hterm a)
    rw [Finset.sum_neg_distrib, hE, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have hD := hadj D.frame D.potential D.spinor f ρ U 0 he hB2 hf2 hρ2 hpin.contDiffOn_f hpin.contDiffOn_rho h0 hA hΦ hpin.chiralOperator_eq
  have hDin : ⟪bifundamentalDoubletFirstRep.chiralOperatorAdjoint D.frame D.potential (bifundamentalDoubletFirstRep.chiralOperator D.frame D.potential D.spinor) 0, D.spinor 0⟫ ≤
      (|C₁| * ‖D.spinor 0‖ + |C₂| * ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor 0‖) * ‖D.spinor 0‖ := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hD.trans ?_) ht0)
    gcongr <;> exact le_abs_self _
  have hs : -|S| ≤ D.frame.scalarCurvature 0 := neg_le_of_abs_le ((hS (D.frame, f, ρ) 0 hSD).trans (le_abs_self S))
  rw [hlapΦ, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hcl]
    at hlap
  exact le_of_nonpos_second_order_combination ht0 hg0 hlap hmu hsum hDin hs

instance instFactSpinorNormBoundAtLocalMax
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact GaugeConnectionIdentities] [Fact SpinorSecondOrderCurvatureIdentities] [Fact ScalarIdentities] [Fact LocalMaxAndSecondDerivInCoordinates]
    [Fact WeightedMomentMapNormSqLowerBounds] [Fact CurvatureOfInducedConnections] : Fact SpinorNormBoundAtLocalMax := ⟨spinorNormBoundAtLocalMax_holds⟩

end MonopoleEquations
