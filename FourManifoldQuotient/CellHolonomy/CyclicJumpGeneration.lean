import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumpProperties
import FourManifoldQuotient.CellHolonomy.FaceSubgroupConjugation

open Set Subgroup FaceGroupPresentation

namespace FourManifoldQuotient

namespace FaceSubgroupRelations

variable {G : Type} [Group G]

theorem evalWord_eq_mul_twist_inv_of_pureMapping (v : FiveTuple G) (h : v.SatisfiesPureMappingClassRelations) : v.evalWord [4, 5, 2, 4, -2, -5, -4, -1, -4, -3, -2, -5, -4] =
    v.fourth * (twistThreeFour v.first v.third v.fourth)⁻¹ * (twistOneFour v.second v.fourth v.fifth)⁻¹ := by
  have hb : v.second * v.fourth = v.fifth⁻¹ * v.fourth * v.fifth * v.second := by rw [← h.conj_b_x2]; group
  simp only [FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_two,
    FiveTuple.letterValue_four, FiveTuple.letterValue_five, FiveTuple.letterValue_neg_one, FiveTuple.letterValue_neg_two, FiveTuple.letterValue_neg_three,
    FiveTuple.letterValue_neg_four, FiveTuple.letterValue_neg_five, mul_one, twistThreeFour, twistOneFour]
  calc _ = v.fourth * v.fifth * (v.second * v.fourth) * v.second⁻¹ * v.fifth⁻¹ * v.fourth⁻¹ * v.first⁻¹ * v.fourth⁻¹ * v.third⁻¹ *
        v.second⁻¹ * v.fifth⁻¹ * v.fourth⁻¹ := by group
    _ = _ := by rw [hb]; group

theorem evalWord_eq_twistOneFour (v : FiveTuple G) : v.evalWord [4, 5, 2] = twistOneFour v.second v.fourth v.fifth := by
  simp [twistOneFour, mul_assoc]

theorem evalWord_eq_twistOneFour_inv_mul (v : FiveTuple G) : v.evalWord [-2, -5, -4, 5, -1] = (twistOneFour v.second v.fourth v.fifth)⁻¹ * v.fifth * v.first⁻¹ := by
  simp [twistOneFour]
  group

theorem jump_mem_of_jumpsInDoubleCoset {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} (D : StandardHolonomyWithJump Y R G) {f : RelatedPairFamily Y R} {x : G}
    (h : D.JumpsInDoubleCoset f x) (L : Subgroup G) (hA : D.tuple.vertexSubgroup ≤ L) (hx : x ∈ L) {p p' : ComplexTwoSpace} {d : ℝ}
    (hp : f.HasPair p p' d) : D.jump p p' ∈ L := by
  obtain ⟨g, hg, g', hg', e⟩ := h p p' d hp
  rw [e]; exact mul_mem (mul_mem (hA hg) hx) (hA hg')

theorem mul_conj_mul_eq_of_mul_eq {s t ζ a1 a2 b1 b2 u1 u2 w1 w2 k k' : G}
    (ht : k * t⁻¹ * k' = u1 * ((a1 * s * a2) * ζ⁻¹ * (b1 * s * b2)⁻¹) * u2 *
      (w1 * ((a1 * s * a2) * ζ⁻¹ * (b1 * s * b2)⁻¹) * w2)) :
    (a2⁻¹ * b2 * ζ) * (a2⁻¹ * s⁻¹ * (a1⁻¹ * (u2 * w1)⁻¹ * b1) * s * a2⁻¹⁻¹) * (a2⁻¹ * b2 * ζ) =
      a2⁻¹ * s⁻¹ * (b1⁻¹ * w2 * k'⁻¹) * t * (k⁻¹ * u1 * a1) * s * a2 := by
  have ht' : t = (k⁻¹ * (u1 * ((a1 * s * a2) * ζ⁻¹ * (b1 * s * b2)⁻¹) * u2 *
      (w1 * ((a1 * s * a2) * ζ⁻¹ * (b1 * s * b2)⁻¹) * w2)) * k'⁻¹)⁻¹ := by
    rw [← ht]; group
  rw [ht']; group

end FaceSubgroupRelations

theorem rel_of_hasPair {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} {f : RelatedPairFamily Y R} {p p' : ComplexTwoSpace} {d : ℝ}
    (h : f.HasPair p p' d) : R p p' := by
  obtain ⟨z, rfl, rfl, -⟩ := h
  exact f.rel z

open FaceSubgroupRelations in
theorem cyclicOfJumpsGenerate_holds [Fact JumpRelationsOneFour] [Fact JumpRelationsFourFive] [Fact FoldJumpRelations] : CyclicOfJumpsGenerate := by
  intro X _ _ c S G _ D hflat hgenL
  have hY : offFixedLocus c S.piece S.map ⊆ genericLocus := fun p hp => S.subset_genericLocus hp.1
  have hPM : D.tuple.SatisfiesPureMappingClassRelations := (D.isStandardHolonomy.isStandardGauge_comap coordChangeMap (fun _ => rfl)).satisfiesPureMappingClassRelations
  have hA : ∀ {g : G}, g ∈ D.tuple.vertexSubgroup → g ∈ vertexSubgroup D.tuple.first D.tuple.second D.tuple.third D.tuple.fourth D.tuple.fifth := fun h => h
  obtain ⟨s, hsW, hs1, hs2, hs3⟩ := (Fact.out : JumpRelationsOneFour) X c S G D
  obtain ⟨t, htW, ht1, ht2, ht3⟩ := (Fact.out : JumpRelationsFourFive) X c S G D
  obtain ⟨j, j', hjZ, hj'Z, hF25, hF35, g1, hg1, g2, hg2, hJ0⟩ :=
    (Fact.out : FoldJumpRelations) X c S G D s hsW
  rw [evalWord_eq_mul_twist_inv_of_pureMapping D.tuple hPM, evalWord_eq_twistOneFour] at hF25
  rw [evalWord_eq_twistOneFour, evalWord_eq_twistOneFour_inv_mul] at hF35
  simp only [FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_four, FiveTuple.letterValue_neg_five, mul_one] at hF25 hF35
  obtain ⟨hj0, hjj, hj2, hj3⟩ := faceSubgroupTwoFive_conj_of_foldRelations hPM.conj_b_x2 hF25
  obtain ⟨hk0, hk1, hk2, hk3⟩ := faceSubgroupThreeFive_conj_of_foldRelations (x1 := D.tuple.third) hF35
  have ht0 := mem_faceSubgroupOneFive_iff_conj_mem_faceSubgroupFourFive ht1 ht2 ht3
  obtain ⟨τ1, p1, p2, p2', p3, p3', p1', d1, d2, d3, b1, b2, b3, β1, β2, β3, e1, e2, e3, A1, A2, A3,
    hsl⟩ := S.exists_argPath_loop
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, E⟩ := D.exists_jump_cycle_eq_one_of_isFlatOn (hflat 0 τ1) hY
    (fun s => ⟨A1.1 s, (hsl s).1⟩) (fun s => ⟨A2.1 s, (hsl s).2.1⟩) (fun s => ⟨A3.1 s, (hsl s).2.2⟩)
    A1.2.1 A1.2.2.1 A2.2.1 A2.2.2.1 A3.2.1 A3.2.2.1 (Or.inl (rel_of_hasPair e1)) (Or.inr (rel_of_hasPair e2))
    (Or.inl (rel_of_hasPair e3))
  obtain ⟨c1, hc1, c2, hc2, E1⟩ := htW p1 p2 d1 e1
  obtain ⟨c3, hc3, c4, hc4, E2⟩ := hsW p3 p2' d2 e2
  obtain ⟨c5, hc5, c6, hc6, E3⟩ := hj'Z p3' p1' d3 e3
  rw [← D.jump_inv p3 p2', E1, E2, E3] at E
  have hK1 : t = (c2 * l1 * c4⁻¹) * s⁻¹ * (c3⁻¹ * l2 * c5) * j' * (c6 * l3 * c1) := by
    calc t = (c2 * l1 * (c3 * s * c4)⁻¹ * l2 * (c5 * j' * c6) * l3) *
          (c1 * t⁻¹ * c2 * l1 * (c3 * s * c4)⁻¹ * l2 * (c5 * j' * c6) * l3)⁻¹ * c1 := by group
      _ = _ := by rw [E]; group
  clear E E1 E2 E3 e1 e2 e3 A1 A2 A3 hsl
  obtain ⟨q1, q2, f1, f2, δ, δ1, δ2, δ3, hq, hf1, hf2, hf, -⟩ := S.exists_corner_identification_cycle
  set ζ := D.jump f2 f1 with hζ
  have hζC : D.JumpsInDoubleCoset S.faceGluingOneThree ζ := D.jumpsInDoubleCoset_jump S.faceGluingOneThree hY hf
  have hhC : D.JumpsInDoubleCoset S.faceGluingTwoThree (D.jump q1 q2) := D.jumpsInDoubleCoset_jump S.faceGluingTwoThree hY hq
  obtain ⟨a1, ha1, a2, ha2, F1⟩ := hsW q1 f1 δ1 hf1
  obtain ⟨b1', hb1, b2', hb2, F2⟩ := hsW q2 f2 δ2 hf2
  have hh : D.jump q1 q2 = (a1 * s * a2) * ζ⁻¹ * (b1' * s * b2')⁻¹ := by
    rw [← F1, ← F2, hζ, D.jump_inv, D.jump_inv, D.jump_mul_jump, D.jump_mul_jump]
  obtain ⟨p, p15, p45, δ1', δ2', δ3', hp1, hp2, hp3, -⟩ := S.exists_vertex_identification_cycle
  obtain ⟨u1, hu1, u2, hu2, G1⟩ := hhC p45 p δ1' hp1
  obtain ⟨w1, hw1, w2, hw2, G2⟩ := hhC p p15 δ2' hp2
  obtain ⟨k, hk, k', hk', G3⟩ := htW p45 p15 δ3' hp3
  have hZ1 := mul_conj_mul_eq_of_mul_eq (s := s) (t := t) (ζ := ζ) (a1 := a1) (a2 := a2) (b1 := b1') (b2 := b2')
    (u1 := u1) (u2 := u2) (w1 := w1) (w2 := w2) (k := k) (k' := k') (by
      rw [← G3, ← D.jump_mul_jump p45 p p15, G1, G2, hh])
  clear G1 G2 G3 hp1 hp2 hp3 F1 F2
  obtain ⟨τ2, p1, p2, p2', p3, p3', p1', d1, d2, d3, b1, b2, b3, β1, β2, β3, e1, e2, e3, A1, A2, A3,
    -, hsl⟩ := S.exists_three_path_slice_cycle
  obtain ⟨n1, hn1, n2, hn2, n3, hn3, E⟩ := D.exists_jump_cycle_eq_one_of_isFlatOn (hflat 1 τ2) hY
    (fun s => ⟨A1.1 s, (hsl s).1⟩) (fun s => ⟨A2.1 s, (hsl s).2.1⟩) (fun s => ⟨A3.1 s, (hsl s).2.2⟩)
    A1.2.1 A1.2.2.1 A2.2.1 A2.2.2.1 A3.2.1 A3.2.2.1 (Or.inl (rel_of_hasPair e1)) (Or.inl (rel_of_hasPair e2))
    (Or.inl (rel_of_hasPair e3))
  obtain ⟨m1, hm1, m2, hm2, E1⟩ := hjZ p1 p2 d1 e1
  obtain ⟨m3, hm3, m4, hm4, E2⟩ := hζC p2' p3 d2 e2
  obtain ⟨m5, hm5, m6, hm6, E3⟩ := htW p3' p1' d3 e3
  rw [E1, E2, E3] at E
  have hK2 : a2⁻¹ * b2' * ζ = (a2⁻¹ * b2' * m3⁻¹ * n1⁻¹ * m2⁻¹) * j⁻¹ * (m1⁻¹ * n3⁻¹ * m6⁻¹) * t *
      (m5⁻¹ * n2⁻¹ * m4⁻¹) := by
    calc a2⁻¹ * b2' * ζ = a2⁻¹ * b2' * ((m1 * j * m2 * n1 * m3)⁻¹ *
          (m1 * j * m2 * n1 * (m3 * ζ * m4) * n2 * (m5 * t⁻¹ * m6) * n3) *
          (m4 * n2 * m5 * t⁻¹ * m6 * n3)⁻¹) := by group
      _ = _ := by rw [E]; group
  clear E E1 E2 E3 e1 e2 e3 A1 A2 A3 hsl
  have hgen : Subgroup.closure ({D.tuple.first, D.tuple.second, D.tuple.third, D.tuple.fourth, D.tuple.fifth, s, t, j, a2⁻¹ * b2' * ζ} : Set G)
      = ⊤ := by
    set L := Subgroup.closure ({D.tuple.first, D.tuple.second, D.tuple.third, D.tuple.fourth, D.tuple.fifth, s, t, j, a2⁻¹ * b2' * ζ} : Set G)
      with hL
    have hAL : D.tuple.vertexSubgroup ≤ L := by
      show Subgroup.closure _ ≤ L
      exact closure_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto)
    have gs : s ∈ L := subset_closure (by simp)
    have gt : t ∈ L := subset_closure (by simp)
    have gj : j ∈ L := subset_closure (by simp)
    have gz : a2⁻¹ * b2' * ζ ∈ L := subset_closure (by simp)
    have xj' : j' ∈ L := by
      rw [hJ0]
      exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hAL hg1) (inv_mem gs))
        (hAL hg2)) gj) (inv_mem (hAL hg2))) gs) (inv_mem (hAL hg1))
    have xζ : ζ ∈ L := by
      have key := mul_mem (inv_mem (mul_mem (inv_mem (hAL ha2)) (hAL hb2))) gz
      rwa [show (a2⁻¹ * b2')⁻¹ * (a2⁻¹ * b2' * ζ) = ζ by group] at key
    have xh : D.jump q1 q2 ∈ L := by
      rw [hh]
      exact mul_mem (mul_mem (mul_mem (mul_mem (hAL ha1) gs) (hAL ha2)) (inv_mem xζ))
        (inv_mem (mul_mem (mul_mem (hAL hb1) gs) (hAL hb2)))
    apply hgenL L hAL
    intro p hp p' hp' hpq
    have hE := S.related_of_sameQuotient p hp p' hp' hpq
    clear hp hp' hpq
    induction hE with
    | rel x y hxy =>
      obtain ⟨d, h | h | h | h | h | h⟩ := hxy
      · exact jump_mem_of_jumpsInDoubleCoset D hsW L hAL gs h
      · exact jump_mem_of_jumpsInDoubleCoset D htW L hAL (inv_mem gt) h
      · exact jump_mem_of_jumpsInDoubleCoset D hjZ L hAL gj h
      · exact jump_mem_of_jumpsInDoubleCoset D hj'Z L hAL xj' h
      · exact jump_mem_of_jumpsInDoubleCoset D hζC L hAL xζ h
      · exact jump_mem_of_jumpsInDoubleCoset D hhC L hAL xh h
    | refl x => rw [D.jump_self]; exact one_mem _
    | symm x y _ ih => rw [← D.jump_inv]; exact inv_mem ih
    | trans x y z _ _ ih1 ih2 => rw [← D.jump_mul_jump x y z]; exact mul_mem ih1 ih2
  have hyp : PresentationHypotheses D.tuple.first D.tuple.second D.tuple.third D.tuple.fourth D.tuple.fifth s t j j' (a2⁻¹ * b2' * ζ) g1 g2
      (c2 * l1 * c4⁻¹) (c3⁻¹ * l2 * c5) (c6 * l3 * c1)
      (a2⁻¹ * b2' * m3⁻¹ * n1⁻¹ * m2⁻¹) (m1⁻¹ * n3⁻¹ * m6⁻¹) (m5⁻¹ * n2⁻¹ * m4⁻¹)
      a2⁻¹ (b1'⁻¹ * w2 * k'⁻¹) (k⁻¹ * u1 * a1) a2 (a1⁻¹ * (u2 * w1)⁻¹ * b1') a2⁻¹ :=
    { conj_a_x1_eq := hPM.conj_a_x1, a_conj_x2 := hPM.conj_a_x2, conj_a_x3_eq := hPM.conj_a_x3, conj_b_x1_eq := hPM.conj_b_x1, conj_b_x2_eq := hPM.conj_b_x2, conj_b_x3_eq := hPM.conj_b_x3
      a_mul_twist_eq_one := D.isStandardHolonomy.first_mul_twist_eq_one
      g1_mem_vertexGroup := hg1, g2_mem_vertexGroup := hg2
      fourthGenerator_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g5_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g6_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g7_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g8_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g9_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g11_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g12_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g13_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g14_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g15_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      g16_mem_vertexGroup := by repeat (first | assumption | apply mul_mem | apply inv_mem)
      isConjBy_s_conj_twist := hs1, isConjBy_s_conj_x2 := hs2, isConjBy_s_conj_x3_mul_twist_inv_sq := hs3
      mem_iff_t_conj_mem := ht0
      isConjBy_t_conj_x1 := isConjBy_of_eq _ ht1, isConjBy_t_conj_b := isConjBy_of_eq _ ht2, isConjBy_t_conj_twist_mul_x1_inv := isConjBy_of_eq _ ht3
      mem_iff_j_conj_mem := hj0, j_sq_eq_x2_or_inv := hjj, isConjBy_j_conj_twist := hj2, isConjBy_j_conj_faceTwist := hj3
      mem_iff_jPrime_conj_mem := hk0, isConjBy_jPrime_conj_x3 := hk1, isConjBy_jPrime_conj_a_inv := hk2, isConjBy_jPrime_conj_twist_inv := hk3
      jPrime_eq_conj_j := hJ0
      t_eq_mul_jPrime_or_inv := Or.inl hK1
      z_eq_mul_j_or_inv := Or.inr hK2
      z_mul_conj_mul_z_eq := hZ1
      closure_generators_eq_top := hgen }
  obtain ⟨cyc, ha, hb, h2, h3⟩ := forall_mem_zpowers_of_presentationHypotheses hyp
  exact ⟨j, cyc, hjZ, ha, hb, h2, h3⟩

instance instFactCyclicOfJumpsGenerate [Fact JumpRelationsOneFour] [Fact JumpRelationsFourFive] [Fact FoldJumpRelations] :
    Fact CyclicOfJumpsGenerate := ⟨cyclicOfJumpsGenerate_holds⟩

end FourManifoldQuotient
