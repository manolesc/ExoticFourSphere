import FourManifoldQuotient.CellHolonomy.TwistedJumpOrderDivisibility

open Set unitInterval

namespace FourManifoldQuotient

open TwistedJump

theorem meridianExponents_holds [Fact HolonomyEqWindingPow] : MeridianExponents := by
  intro X _ _ c S G _ D j hfl hj hcl ha hb hx2 hx3
  have hc : ∀ a b : G, a * b = b * a := by
    intro a b
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hj a)
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hj b)
    rw [← zpow_add, ← zpow_add, add_comm]
  obtain ⟨n, hn⟩ := (Fact.out : HolonomyEqWindingPow) G D.holonomy D.tuple D.isStandardHolonomy ha hb hx2 hx3
  have hw : HolonomyEqPowTurns D n := hn
  have hY := offFixedLocus_subset_genericLocus S
  have ex : ∀ y : G, ∃ k : ℤ, j ^ k = y := fun y => Subgroup.mem_zpowers_iff.mp (hj y)
  obtain ⟨U, hU⟩ := ex (twistedJumpOnFamily D n S.faceGluingTwoFive)
  obtain ⟨Zt, hZ⟩ := ex (twistedJumpOnFamily D n S.faceGluingOneThree)
  obtain ⟨W, hW⟩ := ex (twistedJumpOnFamily D n S.faceGluingTwoThree)
  obtain ⟨T, hT⟩ := ex (twistedJumpOnFamily D n S.faceGluingFourFive)
  obtain ⟨Sx, hS⟩ := ex (twistedJumpOnFamily D n S.faceGluingOneFour)
  obtain ⟨Xe, hX⟩ := ex D.tuple.third
  have r1 := orderOf_dvd_two_mul_add_third_exponent S D n hw hc hU hX
  have r2 := orderOf_dvd_add_mul_windingFace S D n hw hc hfl hU hZ hT hX
  have r3 := orderOf_dvd_add_mul_windingCell S D n hw hc hW hZ hS hX
  have r4 := orderOf_dvd_two_mul_sub_add_mul_windingPiece S D n hw hc hW hT hX
  obtain ⟨k, r5⟩ := exists_orderOf_dvd_add_mul_sub_one S D n hw hc hcl (vertexSubgroup_le_zpowers_third D ha hb hx2 hx3) hU hX
  obtain ⟨N, hNdef, hN01⟩ : ∃ N, N = S.windingFace + S.windingPiece - 2 * S.windingCell ∧ (N = 0 ∨ N = 1) := ⟨_, rfl, S.faceCount_combination_eq_zero_or_one⟩
  have e1 : (orderOf j : ℤ) ∣ Zt - U - N * Xe :=
    (dvd_add (dvd_add (r2.mul_left (-1)) (r3.mul_left 2)) (r4.mul_left (-1))).trans
      (dvd_of_eq (by rw [hNdef]; ring))
  have hed : S.baseMeridianExponent = 2 + 2 * (2 * N - 1) * (S.circleLoopDegree - S.windingPiece + 2 * S.windingCell) := by rw [hNdef]; rfl
  refine ⟨twistedJumpOnFamily D n S.faceGluingOneThree, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨m, rfl⟩ := ex y
    refine Subgroup.mem_zpowers_iff.mpr ⟨m * (1 - 2 * N) * (1 - 2 * k), ?_⟩
    rw [← hZ, ← zpow_mul, zpow_eq_zpow_iff_orderOf_dvd_sub]
    rcases hN01 with rfl | rfl
    · exact (dvd_add (dvd_add (e1.mul_left (-(m * (1 - 2 * 0) * (1 - 2 * k))))
        (r5.mul_left (-m))) (r1.mul_left (m * k))).trans (dvd_of_eq (by ring))
    · exact (dvd_add (dvd_add (e1.mul_left (-(m * (1 - 2 * 1) * (1 - 2 * k))))
        (r1.mul_left (m * (1 - 2 * k) + m * k))) (r5.mul_left (-m))).trans (dvd_of_eq (by ring))
  · intro p p' γ β d hβ hh harg
    rw [holonomy_eq_third_zpow_of_isArgChangePath D n hw γ hβ harg, jump_swap_eq_inv D (p : ComplexTwoSpace) p', jump_eq_twistedJump_mul_third_zpow D n p p' d,
      twistedJump_eq_twistedJumpOnFamily_of_hasPair D n hw hc hY S.faceGluingOneThree hh, mul_inv_rev, mul_inv_cancel_left]
  · intro c1 c2 e1' e2 p15 p45 γ0 γ1 γ2 β0 β1 β2 d1 d2 d3 b0 b1 b2 hβ0 hβ1 hβ2 h1 h2 h3 a0 a1 a2 hs
    rw [holonomy_eq_third_zpow_of_isArgChangePath D n hw γ0 hβ0 a0, holonomy_eq_third_zpow_of_isArgChangePath D n hw γ1 hβ1 a1, holonomy_eq_third_zpow_of_isArgChangePath D n hw γ2 hβ2 a2,
      jump_swap_eq_inv D (c1 : ComplexTwoSpace) e1', jump_swap_eq_inv D (p45 : ComplexTwoSpace) p15, jump_eq_zpow_of_hasPair D n hw hc hY S.faceGluingOneFour hS hX h1,
      jump_eq_zpow_of_hasPair D n hw hc hY S.faceGluingFourFive hT hX h3, jump_eq_zpow_of_hasPair D n hw hc hY S.faceGluingOneFour hS hX h2, ← hX, ← hZ]
    simp only [← zpow_mul, ← zpow_neg, ← zpow_add]
    rw [zpow_eq_zpow_iff_orderOf_dvd_sub]
    have e0 : Circle.exp (Complex.arg (e2 : ComplexTwoSpace).1) = phase (e2 : ComplexTwoSpace).1 := rfl
    have ee1 := exp_add_eq_phase_of_isArgChangePath a0 e0
    have ec1 := exp_sub_argChange_eq_phase_of_hasPair h1 ee1
    have ep15 := exp_add_eq_phase_of_isArgChangePath a1 ec1
    have ep45 := exp_sub_argChange_eq_phase_of_hasPair h3 ep15
    have ec2 := exp_add_eq_phase_of_isArgChangePath a2 ep45
    have hend : Complex.arg (e2 : ComplexTwoSpace).1 + b0 - d1 + b1 - d3 + b2 + d2 =
        Complex.arg (e2 : ComplexTwoSpace).1 + S.circleLoopDegree * (2 * Real.pi) := by linarith
    have hNs : twoPiCrossings e2 b0 - twoPiCrossings c1 d1 + twoPiCrossings c1 b1 - twoPiCrossings p45 d3 + twoPiCrossings p45 b2 + twoPiCrossings c2 d2 = S.circleLoopDegree := by
      rw [twoPiCrossings_eq_of_exp_eq_phase e0 b0, twoPiCrossings_eq_of_exp_eq_phase ec1 d1, twoPiCrossings_eq_of_exp_eq_phase ec1 b1, twoPiCrossings_eq_of_exp_eq_phase ep45 d3, twoPiCrossings_eq_of_exp_eq_phase ep45 b2,
        twoPiCrossings_eq_of_exp_eq_phase ec2 d2, sub_add_cancel, sub_add_cancel, hend, twoPiFloor_add_int_mul]; ring
    rw [hed]
    rcases hN01 with rfl | rfl
    · refine (dvd_add (dvd_add (dvd_add (r4.mul_left (-1)) (r3.mul_left 2))
        (e1.mul_left (-2 * (S.circleLoopDegree - S.windingPiece + 2 * S.windingCell)))) (r1.mul_left (-(S.circleLoopDegree - S.windingPiece + 2 * S.windingCell)))).trans
        (dvd_of_eq ?_)
      linear_combination Xe * hNs
    · refine (dvd_add (dvd_add (dvd_add (r4.mul_left (-1)) (r3.mul_left 2))
        (e1.mul_left (2 * (S.circleLoopDegree - S.windingPiece + 2 * S.windingCell)))) (r1.mul_left (S.circleLoopDegree - S.windingPiece + 2 * S.windingCell))).trans
        (dvd_of_eq ?_)
      linear_combination Xe * hNs

instance instFactExponentOfGenericLocusWinding [Fact HolonomyEqWindingPow] : Fact MeridianExponents := ⟨meridianExponents_holds⟩

end FourManifoldQuotient
