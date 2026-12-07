import MonopoleEquations.QuasiCharts.AdaptedChartLiftFrameChange
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverChartLift
open TubeModelGeometry

theorem sq_eq_sq_of_eq_or_eq_neg {a b : ℂ} (h : a = b ∨ a = -b) : a ^ 2 = b ^ 2 := by rcases h with rfl | rfl <;> ring

theorem circle_exp_eq_of_eq_add_int_mul_two_pi {a b : ℝ} (m : ℤ) (h : a = b + m * (2 * π)) : Circle.exp a = Circle.exp b :=
  Circle.exp_eq_exp.2 ⟨m, h⟩

theorem branchedCoverMap_adaptedChartLift_eq {k : ℤ} {l ε β β' : ℝ} {x x' : RealFourSpace}
    (h3 : Circle.exp (x 3 / ε) = Circle.exp (x' 3 / ε))
    (h1 : Circle.exp (x 1 / l + k * argBranch β x - 2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (threeHalvesPowBranch β x))) =
      Circle.exp (x' 1 / l + k * argBranch β' x' - 2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (threeHalvesPowBranch β' x'))))
    (h2 : modelCoordinateInv (threeHalvesPowBranch β x) ^ 2 = modelCoordinateInv (threeHalvesPowBranch β' x') ^ 2) : branchedCoverMap (adaptedChartLift k l ε β x) = branchedCoverMap (adaptedChartLift k l ε β' x') := by
  rw [branchedCoverMap_adaptedChartLift, branchedCoverMap_adaptedChartLift, div_pow, div_pow, h1, h2, h3]

theorem evenCoordsToComplex_ofCoords (u : ℂ) (δ μ : ℝ) : evenCoordsToComplex (DeckPeriodicTubeSolutions.ofCoords u δ μ) = u := rfl
@[simp] theorem ofCoords_apply_one (u : ℂ) (δ μ : ℝ) : DeckPeriodicTubeSolutions.ofCoords u δ μ 1 = δ := rfl
@[simp] theorem ofCoords_apply_three (u : ℂ) (δ μ : ℝ) : DeckPeriodicTubeSolutions.ofCoords u δ μ 3 = μ := rfl
theorem evenCoordsToComplex_deckTransform (L : DeckPeriodicTubeSolutions.DeckLattice) (a b : ℤ) (x : RealFourSpace) : evenCoordsToComplex (L.deckTransform a b x) = PlanarFieldEquations.cubeRootOfUnity ^ a * evenCoordsToComplex x := rfl
@[simp] theorem deckTransform_apply_one (L : DeckPeriodicTubeSolutions.DeckLattice) (a b : ℤ) (x : RealFourSpace) : L.deckTransform a b x 1 = x 1 + a * L.screwShift := rfl
@[simp] theorem deckTransform_apply_three (L : DeckPeriodicTubeSolutions.DeckLattice) (a b : ℤ) (x : RealFourSpace) : L.deckTransform a b x 3 = x 3 + b * L.translationPeriod := rfl

theorem cubeRootOfUnity_eq_exp : PlanarFieldEquations.cubeRootOfUnity = Complex.exp (2 * π * Complex.I / 3) := by
  unfold PlanarFieldEquations.cubeRootOfUnity; congr 1; push_cast; ring

theorem isPrimitiveRoot_cubeRootOfUnity : IsPrimitiveRoot PlanarFieldEquations.cubeRootOfUnity 3 := by
  rw [cubeRootOfUnity_eq_exp]; exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem cubeRootOfUnity_pow_three : PlanarFieldEquations.cubeRootOfUnity ^ 3 = 1 := isPrimitiveRoot_cubeRootOfUnity.pow_eq_one

theorem cubeRootOfUnity_ne_zero : PlanarFieldEquations.cubeRootOfUnity ≠ 0 := isPrimitiveRoot_cubeRootOfUnity.ne_zero (by norm_num)

theorem cubeRootOfUnity_zpow_pow_three (a : ℤ) : (PlanarFieldEquations.cubeRootOfUnity ^ a) ^ 3 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, cubeRootOfUnity_pow_three, one_zpow]

theorem exists_arg_cubeRootOfUnity_zpow_mul (a : ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∃ j : ℤ, Complex.arg (PlanarFieldEquations.cubeRootOfUnity ^ a * u) = Complex.arg u + a * (2 * π / 3) + 2 * π * j := by
  have he : PlanarFieldEquations.cubeRootOfUnity ^ a = Complex.exp ((a * (2 * π / 3) : ℝ) * Complex.I) := by
    unfold PlanarFieldEquations.cubeRootOfUnity; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hne : PlanarFieldEquations.cubeRootOfUnity ^ a ≠ 0 := zpow_ne_zero _ cubeRootOfUnity_ne_zero
  have h : (Complex.arg (PlanarFieldEquations.cubeRootOfUnity ^ a * u) : Real.Angle) = (Complex.arg u + a * (2 * π / 3) : ℝ) := by
    rw [Complex.arg_mul_coe_angle hne hu, he, coe_arg_exp_mul_I, Real.Angle.coe_add]; abel
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨j, by linarith⟩

section
variable [Fact BranchedCoverMetricProperties] [Fact ModelDataCompatibility] [Fact IsRadialChange] [Fact ArgumentFormProperties]

theorem modelCoordinateInv_eq_or_eq_neg {w w' : ℂ} (hw' : w' ≠ 0) (h : w = w' ∨ w = -w') : modelCoordinateInv w = modelCoordinateInv w' ∨ modelCoordinateInv w = -modelCoordinateInv w' := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (modelCoordinateInv_neg hw')

theorem cutoffArgSubStep_eq_of_eq_or_eq_neg {a b : ℂ} (h : a = b ∨ a = -b) : cutoffArgSubStep a = cutoffArgSubStep b := by
  rcases h with rfl | rfl
  · rfl
  · exact ((Fact.out : ArgumentFormProperties).correction_neg b)

theorem modelCoordinate_neg (z : ℂ) : modelCoordinate (-z) = -modelCoordinate z := ((Fact.out : IsRadialChange).neg_eq z).1

theorem mem_slitSector_and_branchedCoverMap_adaptedChartLift_eq (k : ℤ) (l ε : ℝ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : x ∈ slitSector (Complex.arg (evenCoordsToComplex x)) ∧
    ∀ β β', branchedCoverMap (adaptedChartLift k l ε β x) = branchedCoverMap (adaptedChartLift k l ε β' x) := by
  constructor
  · show evenCoordsToComplex x * Complex.exp (-(Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I) ∈ Complex.slitPlane
    have h := Complex.norm_mul_exp_arg_mul_I (evenCoordsToComplex x)
    have e : evenCoordsToComplex x * Complex.exp (-(Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I) = (‖evenCoordsToComplex x‖ : ℂ) := by
      calc evenCoordsToComplex x * Complex.exp (-(Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I)
          = ((‖evenCoordsToComplex x‖ : ℂ) * Complex.exp ((Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I)) *
            Complex.exp (-(Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I) := by rw [h]
        _ = (‖evenCoordsToComplex x‖ : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add,
            show (Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I + -(Complex.arg (evenCoordsToComplex x) : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero, mul_one]
    rw [e]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hx)
  · intro β β'
    have hζ := modelCoordinateInv_eq_or_eq_neg (threeHalvesPowBranch_ne_zero hx) (threeHalvesPowBranch_eq_or_eq_neg β β' x)
    obtain ⟨m, hm⟩ := exists_argBranch_eq_arg_add_two_pi_mul β hx
    obtain ⟨m', hm'⟩ := exists_argBranch_eq_arg_add_two_pi_mul β' hx
    refine branchedCoverMap_adaptedChartLift_eq rfl ?_ (sq_eq_sq_of_eq_or_eq_neg hζ)
    rw [cutoffArgSubStep_eq_of_eq_or_eq_neg hζ]
    refine circle_exp_eq_of_eq_add_int_mul_two_pi (k * (m - m')) ?_
    rw [hm, hm']; push_cast; ring

theorem threeHalvesPowBranch_zero_deckTransform (L : DeckPeriodicTubeSolutions.DeckLattice) (a b : ℤ) (x : RealFourSpace) : threeHalvesPowBranch 0 (L.deckTransform a b x) = threeHalvesPowBranch 0 x ∨ threeHalvesPowBranch 0 (L.deckTransform a b x) = -threeHalvesPowBranch 0 x :=
  complex_eq_or_eq_neg_of_sq_eq_sq (by rw [threeHalvesPowBranch_sq, threeHalvesPowBranch_sq, evenCoordsToComplex_deckTransform, mul_pow, cubeRootOfUnity_zpow_pow_three, one_mul])

theorem branchedCoverMap_adaptedChartLift_deckTransform {k : ℤ} {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {L : DeckPeriodicTubeSolutions.DeckLattice} (hL : IsDeckLattice k l ε L)
    {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) (a b : ℤ) : branchedCoverMap (adaptedChartLift k l ε 0 x) = branchedCoverMap (adaptedChartLift k l ε 0 (L.deckTransform a b x)) := by
  obtain ⟨j, hj⟩ := exists_arg_cubeRootOfUnity_zpow_mul a hx
  have hz := modelCoordinateInv_eq_or_eq_neg (threeHalvesPowBranch_ne_zero hx) (threeHalvesPowBranch_zero_deckTransform L a b x)
  refine branchedCoverMap_adaptedChartLift_eq ?_ ?_ (sq_eq_sq_of_eq_or_eq_neg hz).symm
  · refine circle_exp_eq_of_eq_add_int_mul_two_pi (-b) ?_
    rw [deckTransform_apply_three, hL.2]; field_simp; push_cast; ring
  · rw [cutoffArgSubStep_eq_of_eq_or_eq_neg hz, argBranch_zero, argBranch_zero, evenCoordsToComplex_deckTransform, hj, deckTransform_apply_one, hL.1]
    refine circle_exp_eq_of_eq_add_int_mul_two_pi (-(k * j)) ?_
    field_simp; push_cast; ring

theorem exists_deckTransform_of_branchedCoverMap_eq {k : ℤ} (hk : k = 1 ∨ k = -1) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {L : DeckPeriodicTubeSolutions.DeckLattice}
    (hL : IsDeckLattice k l ε L) {x x' : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) (hx' : evenCoordsToComplex x' ≠ 0)
    (h : branchedCoverMap (adaptedChartLift k l ε 0 x) = branchedCoverMap (adaptedChartLift k l ε 0 x')) : ∃ a b : ℤ, x' = L.deckTransform a b x := by
  rw [branchedCoverMap_adaptedChartLift, branchedCoverMap_adaptedChartLift, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h3, h1⟩, h2⟩ := h
  have hr0 : (invTubeRadius : ℂ) ≠ 0 := by norm_num [invTubeRadius]
  rw [div_pow, div_pow] at h2
  have hζ := complex_eq_or_eq_neg_of_sq_eq_sq ((div_left_inj' (pow_ne_zero 2 hr0)).1 h2)
  have hzx := threeHalvesPowBranch_ne_zero (β := 0) hx
  have hzx' := threeHalvesPowBranch_ne_zero (β := 0) hx'
  have hzb : threeHalvesPowBranch 0 x = threeHalvesPowBranch 0 x' ∨ threeHalvesPowBranch 0 x = -threeHalvesPowBranch 0 x' := by
    rcases hζ with h | h
    · left; rw [← modelCoordinate_modelCoordinateInv hzx, h, modelCoordinate_modelCoordinateInv hzx']
    · right; rw [← modelCoordinate_modelCoordinateInv hzx, h, modelCoordinate_neg, modelCoordinate_modelCoordinateInv hzx']
  have hU3 : evenCoordsToComplex x' ^ 3 = evenCoordsToComplex x ^ 3 := by rw [← threeHalvesPowBranch_sq 0, ← threeHalvesPowBranch_sq 0]; exact (sq_eq_sq_of_eq_or_eq_neg hzb).symm
  have h1' : (evenCoordsToComplex x' / evenCoordsToComplex x) ^ 3 = 1 := by rw [div_pow, hU3, div_self (pow_ne_zero 3 hx)]
  obtain ⟨i, -, hi⟩ := isPrimitiveRoot_cubeRootOfUnity.eq_pow_of_pow_eq_one h1'
  have hU' : evenCoordsToComplex x' = PlanarFieldEquations.cubeRootOfUnity ^ (i : ℤ) * evenCoordsToComplex x := by rw [zpow_natCast, hi]; field_simp
  obtain ⟨j, hj⟩ := exists_arg_cubeRootOfUnity_zpow_mul (i : ℤ) hx
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨b0, hb0⟩ := Circle.exp_eq_exp.1 h3
  rw [cutoffArgSubStep_eq_of_eq_or_eq_neg hζ, argBranch_zero, argBranch_zero, hU', hj] at hn
  have hk2 : (k : ℝ) ^ 2 = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hx1 : l * (x 1 / l) = x 1 := mul_div_cancel₀ _ hl.ne'
  have hx1' : l * (x' 1 / l) = x' 1 := mul_div_cancel₀ _ hl.ne'
  have hx3 : ε * (x 3 / ε) = x 3 := mul_div_cancel₀ _ hε.ne'
  have hx3' : ε * (x' 3 / ε) = x' 3 := mul_div_cancel₀ _ hε.ne'
  refine ⟨(i : ℤ) + 3 * k * (k * j + n), -b0, realFourSpace_ext_of_evenCoordsToComplex_eq ?_ ?_ ?_⟩
  · have e : PlanarFieldEquations.cubeRootOfUnity ^ ((i : ℤ) + 3 * k * (k * j + n)) = PlanarFieldEquations.cubeRootOfUnity ^ (i : ℤ) := by
      rw [zpow_add₀ cubeRootOfUnity_ne_zero, mul_assoc, zpow_mul, show PlanarFieldEquations.cubeRootOfUnity ^ (3 : ℤ) = 1 by norm_num [cubeRootOfUnity_pow_three],
        one_zpow, mul_one]
    rw [evenCoordsToComplex_deckTransform, e, hU']
  · rw [deckTransform_apply_one, hL.1]
    push_cast at hn ⊢
    linear_combination (-l) * hn - hx1' + hx1 + (2 * π * l * (k * j + n)) * hk2
  · rw [deckTransform_apply_three, hL.2]
    push_cast
    linear_combination (-ε) * hb0 + hx3 - hx3'

theorem exists_branchedCoverMap_adaptedChartLift_eq (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {w : RealFourSpace} (hw : w ∈ adaptedDomain) :
    ∃ x, evenCoordsToComplex x ≠ 0 ∧ branchedCoverMap (adaptedChartLift k l ε 0 x) = branchedCoverMap w ∧ DeckPeriodicTubeSolutions.threeHalvesRadius x = ‖modelCoordinate (evenCoordsToComplex w)‖ := by
  have hw' : evenCoordsToComplex w ≠ 0 := hw
  have ht : modelCoordinate (evenCoordsToComplex w) ≠ 0 := ((Fact.out : IsRadialChange).smooth_of_ne_zero _ hw').2.2.2.2.1
  have hU : (modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => ht h.1
  have hU3 : ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ)) ^ 3 = (modelCoordinate (evenCoordsToComplex w)) ^ 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  have hz : PlanarFieldEquations.threeHalvesPow ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ)) = modelCoordinate (evenCoordsToComplex w) ∨
      PlanarFieldEquations.threeHalvesPow ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ)) = -modelCoordinate (evenCoordsToComplex w) := complex_eq_or_eq_neg_of_sq_eq_sq (by rw [threeHalvesPow_sq, hU3])
  have hζ : modelCoordinateInv (PlanarFieldEquations.threeHalvesPow ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ))) = evenCoordsToComplex w ∨
      modelCoordinateInv (PlanarFieldEquations.threeHalvesPow ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ))) = -evenCoordsToComplex w := by
    have := modelCoordinateInv_eq_or_eq_neg ht hz; rwa [modelCoordinateInv_modelCoordinate hw'] at this
  refine ⟨DeckPeriodicTubeSolutions.ofCoords ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ))
    (l * (w 1 - k * Complex.arg ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ)) +
      2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (PlanarFieldEquations.threeHalvesPow ((modelCoordinate (evenCoordsToComplex w)) ^ (2 / 3 : ℂ)))))) (ε * w 3), ?_, ?_, ?_⟩
  · rw [evenCoordsToComplex_ofCoords]; exact hU
  · rw [branchedCoverMap_adaptedChartLift, argBranch_zero, threeHalvesPowBranch_zero, evenCoordsToComplex_ofCoords, ofCoords_apply_one, ofCoords_apply_three]
    simp only [branchedCoverMap, adaptedChartMap]
    rw [div_pow, div_pow, sq_eq_sq_of_eq_or_eq_neg hζ, mul_div_cancel_left₀ _ hε.ne', mul_div_cancel_left₀ _ hl.ne']
    congr 3; ring
  · show ‖PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex (DeckPeriodicTubeSolutions.ofCoords _ _ _))‖ = _
    rw [evenCoordsToComplex_ofCoords]
    rcases hz with h | h <;> rw [h]; rw [norm_neg]

end

end BranchedCoverChartLift
end MonopoleEquations
