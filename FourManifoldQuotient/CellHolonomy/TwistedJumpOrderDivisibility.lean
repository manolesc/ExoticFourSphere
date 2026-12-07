import FourManifoldQuotient.CellHolonomy.TwistedJumpHolonomy

open Set unitInterval

namespace FourManifoldQuotient
namespace TwistedJump

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X}
  {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} {G : Type} [Group G]

theorem offFixedLocus_subset_genericLocus (S : FundamentalPiece c) : offFixedLocus c S.piece S.map ⊆ genericLocus := fun _ hp => S.subset_genericLocus hp.1

theorem mem_and_mem_and_rel_of_hasPair {f : RelatedPairFamily Y R} {p q : ComplexTwoSpace} {d : ℝ} (h : f.HasPair p q d) : p ∈ Y ∧ q ∈ Y ∧ R p q := by
  obtain ⟨z, rfl, rfl, rfl⟩ := h; exact ⟨(f.fst z).2, (f.snd z).2, f.rel z⟩

noncomputable def pathInGenericLocus (β : C(I, ComplexTwoSpace)) (hβ : ∀ t, β t ∈ genericLocus) {p q : ComplexTwoSpace} (hp : p ∈ genericLocus) (hq : q ∈ genericLocus)
    (h0 : β 0 = p) (h1 : β 1 = q) : Path (⟨p, hp⟩ : ↥genericLocus) ⟨q, hq⟩ where
  toFun t := ⟨β t, hβ t⟩
  continuous_toFun := β.continuous.subtype_mk _
  source' := Subtype.ext h0
  target' := Subtype.ext h1

theorem orderOf_dvd_add_mul_windingFace (S : FundamentalPiece c) (D : S.JumpHolonomy G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n)
    (hc : ∀ a b : G, a * b = b * a) (hfl : ∀ i t, D.IsFlatOn (cellSliceSet c S.map (S.cellChart i) t)) {j : G}
    {U Zt T Xe : ℤ} (hU : j ^ U = twistedJumpOnFamily D n S.faceGluingTwoFive) (hZ : j ^ Zt = twistedJumpOnFamily D n S.faceGluingOneThree)
    (hT : j ^ T = twistedJumpOnFamily D n S.faceGluingFourFive) (hX : j ^ Xe = D.tuple.third) :
    (orderOf j : ℤ) ∣ U + Zt + T + Xe * S.windingFace := by
  obtain ⟨t, p1, p2, p2', p3, p3', p1', d1, d2, d3, b1, b2, b3, β1, β2, β3, h1, h2, h3, a1, a2, a3,
    hsum, hcell⟩ := S.exists_three_path_slice_cycle
  obtain ⟨lam, hlam, hK⟩ := hfl 1 t
  have hY := offFixedLocus_subset_genericLocus S
  have m1 := mem_and_mem_and_rel_of_hasPair h1
  have m2 := mem_and_mem_and_rel_of_hasPair h2
  have m3 := mem_and_mem_and_rel_of_hasPair h3
  let γ1 := pathInGenericLocus β1 (fun s => hY (a1.1 s)) (hY m1.2.1) (hY m2.1) a1.2.1 a1.2.2.1
  let γ2 := pathInGenericLocus β2 (fun s => hY (a2.1 s)) (hY m2.2.1) (hY m3.1) a2.2.1 a2.2.2.1
  let γ3 := pathInGenericLocus β3 (fun s => hY (a3.1 s)) (hY m3.2.1) (hY m1.1) a3.2.1 a3.2.2.1
  have k1 : D.holonomy.toFun γ1 = D.gaugeFn p2 * (lam p2)⁻¹ * (D.gaugeFn p2' * (lam p2')⁻¹)⁻¹ :=
    hK γ1 (fun s => ⟨a1.1 s, (hcell s).1⟩)
  have k2 : D.holonomy.toFun γ2 = D.gaugeFn p3 * (lam p3)⁻¹ * (D.gaugeFn p3' * (lam p3')⁻¹)⁻¹ :=
    hK γ2 (fun s => ⟨a2.1 s, (hcell s).2.1⟩)
  have k3 : D.holonomy.toFun γ3 = D.gaugeFn p1' * (lam p1')⁻¹ * (D.gaugeFn p1 * (lam p1)⁻¹)⁻¹ :=
    hK γ3 (fun s => ⟨a3.1 s, (hcell s).2.2⟩)
  have s1 : p1 ∈ cellSliceSet c S.map (S.cellChart 1) t := a3.2.2.1 ▸ (hcell 1).2.2
  have s2 : p2 ∈ cellSliceSet c S.map (S.cellChart 1) t := a1.2.1 ▸ (hcell 0).1
  have s2' : p2' ∈ cellSliceSet c S.map (S.cellChart 1) t := a1.2.2.1 ▸ (hcell 1).1
  have s3 : p3 ∈ cellSliceSet c S.map (S.cellChart 1) t := a2.2.1 ▸ (hcell 0).2.1
  have s3' : p3' ∈ cellSliceSet c S.map (S.cellChart 1) t := a2.2.2.1 ▸ (hcell 1).2.1
  have s1' : p1' ∈ cellSliceSet c S.map (S.cellChart 1) t := a3.2.1 ▸ (hcell 0).2.2
  have l1 := hlam p1 s1 p2 s2 m1.2.2
  have l2 := hlam p2' s2' p3 s3 m2.2.2
  have l3 := hlam p3' s3' p1' s1' m3.2.2
  have hprod : D.jump p1 p2 * D.holonomy.toFun γ1 * D.jump p2' p3 * D.holonomy.toFun γ2 * D.jump p3' p1' * D.holonomy.toFun γ3 = 1 := by
    rw [k1, k2, k3]; simp only [StandardHolonomyWithJump.jump]; rw [l1, l2, l3]; group
  rw [jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingTwoFive hU hX h1, jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingOneThree hZ hX h2,
    jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingFourFive hT hX h3,
    holonomy_eq_third_zpow_of_isArgChangePath D n hn γ1 (fun _ => rfl) a1, holonomy_eq_third_zpow_of_isArgChangePath D n hn γ2 (fun _ => rfl) a2,
    holonomy_eq_third_zpow_of_isArgChangePath D n hn γ3 (fun _ => rfl) a3, ← hX] at hprod
  simp only [← zpow_mul, ← zpow_add] at hprod
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hprod
  have e0 : Circle.exp (Complex.arg p1.1) = phase p1.1 := rfl
  have e2 := exp_add_argChange_eq_phase_of_hasPair h1 e0
  have e2' := exp_add_eq_phase_of_isArgChangePath a1 e2
  have e3 := exp_add_argChange_eq_phase_of_hasPair h2 e2'
  have e3' := exp_add_eq_phase_of_isArgChangePath a2 e3
  have e1' := exp_add_argChange_eq_phase_of_hasPair h3 e3'
  have hend : Complex.arg p1.1 + d1 + b1 + d2 + b2 + d3 + b3 =
      Complex.arg p1.1 + S.windingFace * (2 * Real.pi) := by linarith
  have hNs : twoPiCrossings p1 d1 + twoPiCrossings p2 b1 + twoPiCrossings p2' d2 + twoPiCrossings p3 b2 + twoPiCrossings p3' d3 + twoPiCrossings p1' b3 = S.windingFace := by
    rw [twoPiCrossings_eq_of_exp_eq_phase e0, twoPiCrossings_eq_of_exp_eq_phase e2, twoPiCrossings_eq_of_exp_eq_phase e2', twoPiCrossings_eq_of_exp_eq_phase e3, twoPiCrossings_eq_of_exp_eq_phase e3', twoPiCrossings_eq_of_exp_eq_phase e1', hend,
      twoPiFloor_add_int_mul]; ring
  convert hd using 1
  linear_combination (-Xe) * hNs

theorem orderOf_dvd_add_mul_windingCell (S : FundamentalPiece c) (D : S.JumpHolonomy G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n)
    (hc : ∀ a b : G, a * b = b * a) {j : G}
    {W Zt Sx Xe : ℤ} (hW : j ^ W = twistedJumpOnFamily D n S.faceGluingTwoThree) (hZ : j ^ Zt = twistedJumpOnFamily D n S.faceGluingOneThree)
    (hS : j ^ Sx = twistedJumpOnFamily D n S.faceGluingOneFour) (hX : j ^ Xe = D.tuple.third) :
    (orderOf j : ℤ) ∣ W + Zt + Xe * S.windingCell := by
  obtain ⟨c1, c2, e1, e2, d, d1, d2, d3, h1, h2, h3, h4, hs⟩ := S.exists_corner_identification_cycle
  have hY := offFixedLocus_subset_genericLocus S
  have hprod : D.jump c1 c2 * D.jump c2 e2 * D.jump e2 e1 * (D.jump c1 e1)⁻¹ = 1 := by
    simp only [StandardHolonomyWithJump.jump]; group
  rw [jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingTwoThree hW hX h1, jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingOneFour hS hX h3,
    jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingOneThree hZ hX h4, jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingOneFour hS hX h2] at hprod
  simp only [← zpow_neg, ← zpow_add] at hprod
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hprod
  have e0 : Circle.exp (Complex.arg c1.1) = phase c1.1 := rfl
  have ec2 := exp_add_argChange_eq_phase_of_hasPair h1 e0
  have ee2 := exp_add_argChange_eq_phase_of_hasPair h3 ec2
  have hend : Complex.arg c1.1 + d + d2 + d3 = Complex.arg c1.1 + d1 + S.windingCell * (2 * Real.pi) := by
    linarith
  have hNs : twoPiCrossings c1 d + twoPiCrossings c2 d2 + twoPiCrossings e2 d3 - twoPiCrossings c1 d1 = S.windingCell := by
    rw [twoPiCrossings_eq_of_exp_eq_phase e0 d, twoPiCrossings_eq_of_exp_eq_phase ec2 d2, twoPiCrossings_eq_of_exp_eq_phase ee2 d3, twoPiCrossings_eq_of_exp_eq_phase e0 d1, hend, twoPiFloor_add_int_mul]; ring
  convert hd using 1
  linear_combination (-Xe) * hNs

theorem orderOf_dvd_two_mul_sub_add_mul_windingPiece (S : FundamentalPiece c) (D : S.JumpHolonomy G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n)
    (hc : ∀ a b : G, a * b = b * a) {j : G}
    {W T Xe : ℤ} (hW : j ^ W = twistedJumpOnFamily D n S.faceGluingTwoThree) (hT : j ^ T = twistedJumpOnFamily D n S.faceGluingFourFive) (hX : j ^ Xe = D.tuple.third) :
    (orderOf j : ℤ) ∣ 2 * W - T + Xe * S.windingPiece := by
  obtain ⟨p, p15, p45, d1, d2, d3, h1, h2, h3, hs⟩ := S.exists_vertex_identification_cycle
  have hY := offFixedLocus_subset_genericLocus S
  have hprod : D.jump p45 p * D.jump p p15 * (D.jump p45 p15)⁻¹ = 1 := by
    simp only [StandardHolonomyWithJump.jump]; group
  rw [jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingTwoThree hW hX h1, jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingTwoThree hW hX h2,
    jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingFourFive hT hX h3] at hprod
  simp only [← zpow_neg, ← zpow_add] at hprod
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hprod
  have e0 : Circle.exp (Complex.arg p45.1) = phase p45.1 := rfl
  have ep := exp_add_argChange_eq_phase_of_hasPair h1 e0
  have hend : Complex.arg p45.1 + d1 + d2 = Complex.arg p45.1 + d3 + S.windingPiece * (2 * Real.pi) := by
    linarith
  have hNs : twoPiCrossings p45 d1 + twoPiCrossings p d2 - twoPiCrossings p45 d3 = S.windingPiece := by
    rw [twoPiCrossings_eq_of_exp_eq_phase e0 d1, twoPiCrossings_eq_of_exp_eq_phase ep d2, twoPiCrossings_eq_of_exp_eq_phase e0 d3, hend, twoPiFloor_add_int_mul]; ring
  convert hd using 1
  linear_combination (-Xe) * hNs

theorem conjFractionalLinear_neg_three : conjFractionalLinear (-3) = -3 := by
  unfold conjFractionalLinear; simp only [map_neg, map_ofNat]; norm_num

theorem neg_three_mem_midFaceBaseRegion : (-3 : ℂ) ∈ midFaceBaseRegion := by
  have a : ‖(-3 : ℂ)‖ = 3 := by simp
  have b : ‖(-3 : ℂ) - 1‖ = 4 := by
    rw [show (-3 : ℂ) - 1 = -4 by norm_num]; simp
  have e : ‖(-3 : ℂ) + 1‖ = 2 := by
    rw [show (-3 : ℂ) + 1 = -2 by norm_num]; simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [a, b, e] <;> norm_num

theorem exists_hasPair_pi_faceGluingTwoFive_symm (S : FundamentalPiece c) : ∃ p p' : ComplexTwoSpace, S.faceGluingTwoFive.HasPair p p' Real.pi ∧ S.faceGluingTwoFive.HasPair p' p Real.pi := by
  refine ⟨tubeNearZeroNegOne S.margin (-3) 1, tubeNearZeroNegOne S.margin (-3) (-1), ?_, ?_⟩
  · have := S.faceGluingTwoFive_has_middle (-3) neg_three_mem_midFaceBaseRegion 1; rwa [conjFractionalLinear_neg_three] at this
  · have := S.faceGluingTwoFive_has_middle (-3) neg_three_mem_midFaceBaseRegion (-1); rwa [conjFractionalLinear_neg_three, neg_neg] at this

theorem orderOf_dvd_two_mul_add_third_exponent (S : FundamentalPiece c) (D : S.JumpHolonomy G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n)
    (hc : ∀ a b : G, a * b = b * a) {j : G}
    {U Xe : ℤ} (hU : j ^ U = twistedJumpOnFamily D n S.faceGluingTwoFive) (hX : j ^ Xe = D.tuple.third) :
    (orderOf j : ℤ) ∣ 2 * U + Xe := by
  obtain ⟨p, p', h1, h2⟩ := exists_hasPair_pi_faceGluingTwoFive_symm S
  have hY := offFixedLocus_subset_genericLocus S
  have hprod : D.jump p p' * D.jump p' p = 1 := by simp only [StandardHolonomyWithJump.jump]; group
  rw [jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingTwoFive hU hX h1, jump_eq_zpow_of_hasPair D n hn hc hY S.faceGluingTwoFive hU hX h2] at hprod
  simp only [← zpow_add] at hprod
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hprod
  have e0 : Circle.exp (Complex.arg p.1) = phase p.1 := rfl
  have ep := exp_add_argChange_eq_phase_of_hasPair h1 e0
  have hend : Complex.arg p.1 + Real.pi + Real.pi = Complex.arg p.1 + (1 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  have hNs : twoPiCrossings p Real.pi + twoPiCrossings p' Real.pi = 1 := by
    rw [twoPiCrossings_eq_of_exp_eq_phase e0, twoPiCrossings_eq_of_exp_eq_phase ep, hend, twoPiFloor_add_int_mul]; ring
  convert hd using 1
  linear_combination (-Xe) * hNs

theorem vertexSubgroup_le_zpowers_third (D : StandardHolonomyWithJump Y R G) (ha : D.tuple.first = D.tuple.third⁻¹) (hb : D.tuple.second = 1) (h2 : D.tuple.fourth = D.tuple.third)
    (h3 : D.tuple.fifth = D.tuple.third⁻¹) : D.tuple.vertexSubgroup ≤ Subgroup.zpowers D.tuple.third := by
  unfold FiveTuple.vertexSubgroup FaceGroupPresentation.vertexSubgroup
  rw [Subgroup.closure_le, ha, hb, h2, h3]
  simp only [insert_subset_iff, singleton_subset_iff, SetLike.mem_coe]
  exact ⟨Subgroup.inv_mem _ (Subgroup.mem_zpowers _), Subgroup.one_mem _, Subgroup.mem_zpowers _,
    Subgroup.mem_zpowers _, Subgroup.inv_mem _ (Subgroup.mem_zpowers _)⟩

theorem exists_orderOf_dvd_add_mul_sub_one (S : FundamentalPiece c) (D : S.JumpHolonomy G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n)
    (hc : ∀ a b : G, a * b = b * a) {j : G} (hcl : D.JumpsInDoubleCoset S.faceGluingTwoFive j)
    (hA : D.tuple.vertexSubgroup ≤ Subgroup.zpowers D.tuple.third)
    {U Xe : ℤ} (hU : j ^ U = twistedJumpOnFamily D n S.faceGluingTwoFive) (hX : j ^ Xe = D.tuple.third) :
    ∃ k : ℤ, (orderOf j : ℤ) ∣ U + Xe * k - 1 := by
  obtain ⟨p, p', h1, -⟩ := exists_hasPair_pi_faceGluingTwoFive_symm S
  obtain ⟨g, hg, g', hg', hJ⟩ := hcl p p' _ h1
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hA hg)
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hA hg')
  rw [jump_eq_zpow_of_hasPair D n hn hc (offFixedLocus_subset_genericLocus S) S.faceGluingTwoFive hU hX h1, ← hX, ← zpow_mul, ← zpow_mul, mul_assoc,
    show j * j ^ (Xe * b) = j ^ (1 + Xe * b) by rw [zpow_add, zpow_one],
    ← zpow_add, zpow_eq_zpow_iff_orderOf_dvd_sub] at hJ
  refine ⟨twoPiCrossings p Real.pi - extendByZero n p + extendByZero n p' - a - b, ?_⟩
  exact (dvd_neg.mpr hJ).trans (dvd_of_eq (by ring))

end TwistedJump
end FourManifoldQuotient
