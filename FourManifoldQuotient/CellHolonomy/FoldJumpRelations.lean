import FourManifoldQuotient.CellHolonomy.GaugedFoldJump

open Set unitInterval

namespace FourManifoldQuotient
namespace FoldJumpHolonomy

variable {G : Type} [Group G]

theorem letterValue_mem_vertexSubgroup (v : FiveTuple G) (n : ℤ) : v.letterValue n ∈ v.vertexSubgroup := by
  have ha : v.first ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have hb : v.second ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have h1 : v.third ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have h2 : v.fourth ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have h3 : v.fifth ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  unfold FiveTuple.letterValue
  split_ifs <;> first
    | exact ha | exact hb | exact h1 | exact h2 | exact h3
    | exact v.vertexSubgroup.inv_mem ha | exact v.vertexSubgroup.inv_mem hb | exact v.vertexSubgroup.inv_mem h1
    | exact v.vertexSubgroup.inv_mem h2 | exact v.vertexSubgroup.inv_mem h3 | exact v.vertexSubgroup.one_mem

theorem evalWord_mem_vertexSubgroup (v : FiveTuple G) (w : List ℤ) : v.evalWord w ∈ v.vertexSubgroup := by
  induction w with
  | nil => exact v.vertexSubgroup.one_mem
  | cons n w ih =>
    have : v.evalWord (n :: w) = v.letterValue n * v.evalWord w := by simp [FiveTuple.evalWord]
    rw [this]; exact v.vertexSubgroup.mul_mem (letterValue_mem_vertexSubgroup v n) ih

theorem holonomy_pantsTubePath_const_eq_pow {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) (ε : ℝ) (w : ℂ) (a b : ℝ)
    (hm : ∀ t, tubePath ε (ContinuousMap.const I w) (realSegment a b) t ∈ pantsTube verticalTubeRadius) :
    K.toFun (pantsTubePath _ hm) = μ ^ angleTurns (realSegment a b) := by
  by_cases him : 0 ≤ w.im
  · exact hK.holonomy_eq_of_upperHalfPlane (pantsTubePath _ hm) (realSegment a b) (fun t => rfl) (fun t => him)
  · rw [hK.holonomy_eq_of_lowerHalfPlane (pantsTubePath _ hm) (realSegment a b) (fun t => rfl) (fun t => le_of_lt (not_le.mp him))]
    show (lowerIntervalCorrection α β w)⁻¹ * lowerIntervalCorrection α β w * _ = _
    rw [inv_mul_cancel, one_mul]

theorem toFun_cast {X : Type} [TopologicalSpace X] (K : Holonomy X G) {x y x' y' : X} (γ : Path x y)
    (hx : x' = x) (hy : y' = y) : K.toFun (γ.cast hx hy) = K.toFun γ := by
  subst hx; subst hy; rfl

end FoldJumpHolonomy

open FoldJumpHolonomy

theorem foldJumpRelations_of_pantsTables [Fact PantsTableFaceTwoFive] [Fact PantsTableFaceThreeFive] [Fact HolonomyAdmitsStandardGauge] : FoldJumpRelations := by
  intro X _ _ c S G _ D s hs
  obtain ⟨⟨fq, hfq⟩, -, -⟩ := (Fact.out : HolonomyAdmitsStandardGauge)
  have hstd := D.isStandardHolonomy.isStandardGauge_comap fq hfq
  obtain ⟨fa, hfa, Ha⟩ := (Fact.out : PantsTableFaceTwoFive)
  obtain ⟨ga, hgaA, hPTa⟩ := Ha G (D.holonomy.comap fq) D.tuple hstd
  obtain ⟨fb, hfb, Hb⟩ := (Fact.out : PantsTableFaceThreeFive)
  obtain ⟨gb, hgbA, hPTb⟩ := Hb G (D.holonomy.comap fq) D.tuple hstd
  obtain ⟨w, w', hw, hw', hw1, hw'1, hW1, hZ25, hZ35⟩ := S.exists_pair_on_circle
  have hY : offFixedLocus c S.piece S.map ⊆ genericLocus := fun p hp => S.subset_genericLocus hp.1
  have hffa : ∀ x : ↥(pantsTube verticalTubeRadius), (fq (fa x)).1 = tubeNearZeroNegOne x.1.2.2 x.1.1 x.1.2.1 := fun x => by
    rw [hfq, hfa]; rfl
  have hffb : ∀ x : ↥(pantsTube verticalTubeRadius), (fq (fb x)).1 = tubeAtInfinityAdd x.1.2.2 x.1.1 x.1.2.1 := fun x => by
    rw [hfq, hfb]; rfl
  have hε0 := S.margin_pos
  have hε := S.margin_lt
  have hJa := foldJumpRule_gaugeTransform_comap D fq fa ga tubeNearZeroNegOne hffa S.faceGluingTwoFive S.margin w.re S.faceGluingTwoFive_has_middle hZ25
  have hJb := foldJumpRule_gaugeTransform_comap D fq fb gb tubeAtInfinityAdd hffb S.faceGluingThreeFive S.margin w'.re S.faceGluingThreeFive_has_middle hZ35
  obtain ⟨hFa, hCa⟩ := foldRelations_of_foldJumpRule hPTa hJa hε0 hε (re_lt_one_of_norm_add_one_eq_two hw hw1)
  obtain ⟨hFb, hCb⟩ := foldRelations_of_foldJumpRule hPTb hJb hε0 hε (re_lt_one_of_norm_add_one_eq_two hw' hw'1)
  have cw : w ∈ midFaceBaseRegion ∨ (‖w + 1‖ = 2 ∧ w ≠ 1) := Or.inr ⟨hw, hw1⟩
  have cw' : w' ∈ midFaceBaseRegion ∨ (‖w' + 1‖ = 2 ∧ w' ≠ 1) := Or.inr ⟨hw', hw'1⟩
  have m3 : (-3 : ℂ) ∈ midFaceBaseRegion ∨ (‖(-3 : ℂ) + 1‖ = 2 ∧ (-3 : ℂ) ≠ 1) := Or.inl neg_three_mem_midFaceBaseRegion
  have mP : ∀ {v : ℂ}, (v ∈ midFaceBaseRegion ∨ (‖v + 1‖ = 2 ∧ v ≠ 1)) → ∀ θ, tubePoint S.margin v θ ∈ pantsTube verticalTubeRadius :=
    fun hv θ => (mem_pantsTube_and_conjFractionalLinear_mem hv (Circle.exp θ) (Circle.exp θ) hε0 hε).1
  have mR : ∀ {v : ℂ}, (v ∈ midFaceBaseRegion ∨ (‖v + 1‖ = 2 ∧ v ≠ 1)) → ∀ θ, tubePoint S.margin (conjFractionalLinear v) θ ∈ pantsTube verticalTubeRadius :=
    fun hv θ => (mem_pantsTube_and_conjFractionalLinear_mem hv (Circle.exp θ) (Circle.exp θ) hε0 hε).2
  set j := foldJump S.margin (gaugedJumpOnPantsTube D fq fa ga) (-3) 0 with hj
  set j' := foldJump S.margin (gaugedJumpOnPantsTube D fq fb gb) (-3) 0 with hj'
  have hCls25 : D.JumpsInDoubleCoset S.faceGluingTwoFive j := by
    have h0 := mP m3 0
    have h1 := mR m3 (0 + Real.pi)
    refine jumpsInDoubleCoset_of_hasPair D hY S.faceGluingTwoFive _ (S.faceGluingTwoFive_has_middle (-3) neg_three_mem_midFaceBaseRegion (Circle.exp 0)) (ga ⟨_, h0⟩)⁻¹
      (D.tuple.vertexSubgroup.inv_mem (hgaA _)) (ga ⟨_, h1⟩) (hgaA _) ?_
    have e0 : gaugedJumpOnPantsTube D fq fa ga (tubePoint S.margin (-3) 0) = ga ⟨_, h0⟩ * D.gaugeFn (fq (fa ⟨_, h0⟩)).1 :=
      gaugedJumpOnPantsTube_apply D fq fa ga ⟨_, h0⟩
    have e1 : gaugedJumpOnPantsTube D fq fa ga (tubePoint S.margin (conjFractionalLinear (-3)) (0 + Real.pi)) =
        ga ⟨_, h1⟩ * D.gaugeFn (fq (fa ⟨_, h1⟩)).1 := gaugedJumpOnPantsTube_apply D fq fa ga ⟨_, h1⟩
    have p0 : tubeNearZeroNegOne S.margin (-3) (Circle.exp 0) = (fq (fa ⟨_, h0⟩)).1 := (hffa ⟨_, h0⟩).symm
    have p1 : tubeNearZeroNegOne S.margin (conjFractionalLinear (-3)) (-Circle.exp 0) = (fq (fa ⟨_, h1⟩)).1 := by
      rw [← circle_exp_add_pi]; exact (hffa ⟨_, h1⟩).symm
    rw [p0, p1, hj]
    unfold StandardHolonomyWithJump.jump foldJump
    rw [e0, e1]
    group
  have hCls35 : D.JumpsInDoubleCoset S.faceGluingThreeFive j' := by
    have h0 := mP m3 0
    have h1 := mR m3 (0 + Real.pi)
    refine jumpsInDoubleCoset_of_hasPair D hY S.faceGluingThreeFive _ (S.faceGluingThreeFive_has_middle (-3) neg_three_mem_midFaceBaseRegion (Circle.exp 0)) (gb ⟨_, h0⟩)⁻¹
      (D.tuple.vertexSubgroup.inv_mem (hgbA _)) (gb ⟨_, h1⟩) (hgbA _) ?_
    have e0 : gaugedJumpOnPantsTube D fq fb gb (tubePoint S.margin (-3) 0) = gb ⟨_, h0⟩ * D.gaugeFn (fq (fb ⟨_, h0⟩)).1 :=
      gaugedJumpOnPantsTube_apply D fq fb gb ⟨_, h0⟩
    have e1 : gaugedJumpOnPantsTube D fq fb gb (tubePoint S.margin (conjFractionalLinear (-3)) (0 + Real.pi)) =
        gb ⟨_, h1⟩ * D.gaugeFn (fq (fb ⟨_, h1⟩)).1 := gaugedJumpOnPantsTube_apply D fq fb gb ⟨_, h1⟩
    have p0 : tubeAtInfinityAdd S.margin (-3) (Circle.exp 0) = (fq (fb ⟨_, h0⟩)).1 := (hffb ⟨_, h0⟩).symm
    have p1 : tubeAtInfinityAdd S.margin (conjFractionalLinear (-3)) (-Circle.exp 0) = (fq (fb ⟨_, h1⟩)).1 := by
      rw [← circle_exp_add_pi]; exact (hffb ⟨_, h1⟩).symm
    rw [p0, p1, hj']
    unfold StandardHolonomyWithJump.jump foldJump
    rw [e0, e1]
    group
  refine ⟨j, j', hCls25, hCls35, hFa, hFb, ?_⟩
  obtain ⟨e, heA, he⟩ : ∃ e ∈ D.tuple.vertexSubgroup, foldJump S.margin (gaugedJumpOnPantsTube D fq fa ga) w 0 = e⁻¹ * j * e := by
    rcases hCa w hw le_rfl with h | h
    · exact ⟨1, D.tuple.vertexSubgroup.one_mem, by rw [h]; group⟩
    · exact ⟨_, evalWord_mem_vertexSubgroup _ _, h⟩
  obtain ⟨e', he'A, hc', he'⟩ : ∃ e' ∈ D.tuple.vertexSubgroup, Commute (D.tuple.evalWord [-5]) e' ∧
      foldJump S.margin (gaugedJumpOnPantsTube D fq fb gb) w' 0 = e'⁻¹ * j' * e' := by
    rcases hCb w' hw' le_rfl with h | h
    · exact ⟨1, D.tuple.vertexSubgroup.one_mem, Commute.one_right _, by rw [h]; group⟩
    · exact ⟨_, evalWord_mem_vertexSubgroup _ _, hPTb.commute_angleLoop_loopMinusOne, h⟩
  set u0 : ↥(pantsTube verticalTubeRadius) := ⟨_, mP cw 0⟩
  set u1 : ↥(pantsTube verticalTubeRadius) := ⟨_, mP cw Real.pi⟩
  set u₀ : ↥(pantsTube verticalTubeRadius) := ⟨_, mP cw' 0⟩
  set u₁ : ↥(pantsTube verticalTubeRadius) := ⟨_, mP cw' Real.pi⟩
  have h1 : ga u0 * D.gaugeFn (fq (fa u0)).1 * (ga u1 * D.gaugeFn (fq (fa u1)).1)⁻¹ = e⁻¹ * j * e := by
    rw [← he]; unfold foldJump; rw [conjFractionalLinear_eq_self_of_norm_add_one_eq_two hw, zero_add]
    rw [show gaugedJumpOnPantsTube D fq fa ga (tubePoint S.margin w 0) = _ from gaugedJumpOnPantsTube_apply D fq fa ga u0,
      show gaugedJumpOnPantsTube D fq fa ga (tubePoint S.margin w Real.pi) = _ from gaugedJumpOnPantsTube_apply D fq fa ga u1]
  have h2 : gb u₀ * D.gaugeFn (fq (fb u₀)).1 * (gb u₁ * D.gaugeFn (fq (fb u₁)).1)⁻¹ = e'⁻¹ * j' * e' := by
    rw [← he']; unfold foldJump; rw [conjFractionalLinear_eq_self_of_norm_add_one_eq_two hw', zero_add]
    rw [show gaugedJumpOnPantsTube D fq fb gb (tubePoint S.margin w' 0) = _ from gaugedJumpOnPantsTube_apply D fq fb gb u₀,
      show gaugedJumpOnPantsTube D fq fb gb (tubePoint S.margin w' Real.pi) = _ from gaugedJumpOnPantsTube_apply D fq fb gb u₁]
  obtain ⟨g, hgA, g', hg'A, hgs⟩ : ∃ g ∈ D.tuple.vertexSubgroup, ∃ g' ∈ D.tuple.vertexSubgroup,
      D.gaugeFn (fq (fa u0)).1 * (D.gaugeFn (fq (fb u₁)).1)⁻¹ = g * s * g' := by
    obtain ⟨d, hd⟩ := hW1 (Circle.exp 0)
    have eu0 : (fq (fa u0)).1 = tubeNearZeroNegOne S.margin w (Circle.exp 0) := hffa u0
    have ev1 : (fq (fb u₁)).1 = tubeAtInfinityAdd S.margin w' (-Circle.exp 0) := by
      rw [← circle_exp_add_pi, zero_add]; exact hffb u₁
    rw [← eu0, ← ev1] at hd
    exact hs _ _ _ hd
  have hmp : ∀ t, tubePath S.margin (ContinuousMap.const I w) (realSegment 0 Real.pi) t ∈ pantsTube verticalTubeRadius :=
    fun t => mP cw (realSegment 0 Real.pi t)
  have hmq : ∀ t, tubePath S.margin (ContinuousMap.const I w') (realSegment (0 + Real.pi) (Real.pi + Real.pi)) t ∈
      pantsTube verticalTubeRadius := fun t => mP cw' _
  have hx0 : u0 = ⟨_, hmp 0⟩ := Subtype.ext (by simp [u0, tubePoint])
  have hx1 : u1 = ⟨_, hmp 1⟩ := Subtype.ext (by simp [u1, tubePoint])
  have hy0 : u₁ = ⟨_, hmq 0⟩ := Subtype.ext (by simp [u₁, tubePoint])
  have hy1 : u₀ = ⟨_, hmq 1⟩ := Subtype.ext (by
    simp only [u₀, tubePoint, tubePath_apply, ContinuousMap.const_apply, realSegment_one]
    rw [show Real.pi + Real.pi = 0 + 2 * Real.pi by ring, Circle.exp_add_two_pi])
  set δp := (pantsTubePath _ hmp).cast hx0 hx1
  set δq := (pantsTubePath _ hmq).cast hy0 hy1
  have hpt : ∀ t, ((δp.map fa.continuous).map fq.continuous t).1 ∈ offFixedLocus c S.piece S.map ∧
      ((δq.map fb.continuous).map fq.continuous t).1 ∈ offFixedLocus c S.piece S.map ∧
      SameQuotientImage c S.map ((δp.map fa.continuous).map fq.continuous t).1
        ((δq.map fb.continuous).map fq.continuous t).1 := by
    intro t
    have e1 : ((δp.map fa.continuous).map fq.continuous t).1 =
        tubeNearZeroNegOne S.margin w (Circle.exp (realSegment 0 Real.pi t)) := hffa _
    have e2 : ((δq.map fb.continuous).map fq.continuous t).1 =
        tubeAtInfinityAdd S.margin w' (-Circle.exp (realSegment 0 Real.pi t)) := by
      rw [← circle_exp_add_pi, ← realSegment_add_pi]; exact hffb _
    rw [e1, e2]
    obtain ⟨d, hd⟩ := hW1 (Circle.exp (realSegment 0 Real.pi t))
    exact mem_and_mem_and_rel_of_hasPair hd
  have key := D.toFun_eq_conj_jump _ _ hpt
  have Kp : ga u0 * D.holonomy.toFun ((δp.map fa.continuous).map fq.continuous) * (ga u1)⁻¹ =
      D.tuple.evalWord [4] ^ angleTurns (realSegment 0 Real.pi) := by
    rw [← holonomy_pantsTubePath_const_eq_pow hPTa S.margin w 0 Real.pi hmp, ← toFun_cast _ _ hx0 hx1]; rfl
  have Kq : gb u₁ * D.holonomy.toFun ((δq.map fb.continuous).map fq.continuous) * (gb u₀)⁻¹ =
      D.tuple.evalWord [-5] ^ angleTurns (realSegment (0 + Real.pi) (Real.pi + Real.pi)) := by
    rw [← holonomy_pantsTubePath_const_eq_pow hPTb S.margin w' _ _ hmq, ← toFun_cast _ _ hy0 hy1]; rfl
  have hp := Real.pi_pos
  rw [angleTurns_realSegment, floor_div_two_pi_eq_of_mem_Ico Real.pi 0 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico 0 0 (by push_cast; linarith) (by push_cast; linarith), sub_zero, zpow_zero] at Kp
  rw [angleTurns_realSegment, floor_div_two_pi_eq_of_mem_Ico (Real.pi + Real.pi) 1 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico (0 + Real.pi) 0 (by push_cast; linarith) (by push_cast; linarith), sub_zero,
    zpow_one] at Kq
  have eKp : D.holonomy.toFun ((δp.map fa.continuous).map fq.continuous) = (ga u0)⁻¹ * ga u1 := by
    calc _ = (ga u0)⁻¹ * (ga u0 * D.holonomy.toFun ((δp.map fa.continuous).map fq.continuous) *
          (ga u1)⁻¹) * ga u1 := by group
      _ = _ := by rw [Kp]; group
  have h3 : (gb u₁)⁻¹ * D.tuple.evalWord [-5] * gb u₀ =
      (D.gaugeFn (fq (fa u0)).1 * (D.gaugeFn (fq (fb u₁)).1)⁻¹)⁻¹ * ((ga u0)⁻¹ * ga u1) *
        (D.gaugeFn (fq (fa u1)).1 * (D.gaugeFn (fq (fb u₀)).1)⁻¹) := by
    rw [← Kq, ← eKp]
    calc _ = D.holonomy.toFun ((δq.map fb.continuous).map fq.continuous) := by group
      _ = _ := key
  refine ⟨e' * gb u₁ * g'⁻¹, D.tuple.vertexSubgroup.mul_mem (D.tuple.vertexSubgroup.mul_mem he'A (hgbA _)) (D.tuple.vertexSubgroup.inv_mem hg'A),
    g⁻¹ * (ga u0)⁻¹ * e⁻¹, D.tuple.vertexSubgroup.mul_mem (D.tuple.vertexSubgroup.mul_mem (D.tuple.vertexSubgroup.inv_mem hgA)
      (D.tuple.vertexSubgroup.inv_mem (hgaA _))) (D.tuple.vertexSubgroup.inv_mem heA), ?_⟩
  exact jump_eq_conj_of_half_orbit_relations j j' (D.tuple.evalWord [-5]) e e' (ga u0) (ga u1) (gb u₀) (gb u₁) _ _ _ _ s g g' h1 h2 h3 hgs
    hc' hFb.2.2.2

instance instFactFoldJumpRelations [Fact PantsTableFaceTwoFive] [Fact PantsTableFaceThreeFive] [Fact HolonomyAdmitsStandardGauge] :
    Fact FoldJumpRelations := ⟨foldJumpRelations_of_pantsTables⟩

end FourManifoldQuotient
