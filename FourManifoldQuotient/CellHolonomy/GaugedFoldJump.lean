import FourManifoldQuotient.CellHolonomy.FoldRelationsOfJumpRule

open Set unitInterval

namespace FourManifoldQuotient
namespace FoldJumpHolonomy

variable {G : Type} [Group G]

theorem jump_eq_conj_of_half_orbit_relations (j j' μ' e e' g0 g1 G0 G1 A0 A1 B0 B1 s g g' : G)
    (h1 : g0 * A0 * (g1 * A1)⁻¹ = e⁻¹ * j * e)
    (h2 : G0 * B1 * (G1 * B0)⁻¹ = e'⁻¹ * j' * e')
    (h3 : G1⁻¹ * μ' * G0 = (A0 * B0⁻¹)⁻¹ * (g0⁻¹ * g1) * (A1 * B1⁻¹))
    (h4 : A0 * B0⁻¹ = g * s * g')
    (hc : Commute μ' e') (hjj : j' * j' = μ'⁻¹) :
    j' = (e' * G1 * g'⁻¹) * s⁻¹ * (g⁻¹ * g0⁻¹ * e⁻¹) * j * (g⁻¹ * g0⁻¹ * e⁻¹)⁻¹ * s *
      (e' * G1 * g'⁻¹)⁻¹ := by
  have eA1 : A1 = g1⁻¹ * (e⁻¹ * j * e)⁻¹ * g0 * A0 := by rw [← h1]; group
  have eB1 : B1 = G0⁻¹ * (e'⁻¹ * j' * e') * G1 * B0 := by rw [← h2]; group
  have eA0 : A0 = g * s * g' * B0 := by rw [← h4]; group
  subst eA1 eB1
  have hμ : μ' = (G1 * B0 * A0⁻¹ * g0⁻¹ * e⁻¹) * j⁻¹ * (G1 * B0 * A0⁻¹ * g0⁻¹ * e⁻¹)⁻¹ *
      (e'⁻¹ * j'⁻¹ * e') := by
    calc μ' = G1 * (G1⁻¹ * μ' * G0) * G0⁻¹ := by group
      _ = _ := by rw [h3]; group
  have hx : j'⁻¹ * j'⁻¹ = (e' * (G1 * B0 * A0⁻¹ * g0⁻¹ * e⁻¹)) * j⁻¹ *
      (e' * (G1 * B0 * A0⁻¹ * g0⁻¹ * e⁻¹))⁻¹ * j'⁻¹ := by
    calc j'⁻¹ * j'⁻¹ = μ' := by rw [← mul_inv_rev, hjj, inv_inv]
      _ = μ' * e' * e'⁻¹ := by group
      _ = e' * μ' * e'⁻¹ := by rw [hc.eq]
      _ = _ := by rw [hμ]; group
  have hi := mul_right_cancel hx
  subst eA0
  calc j' = (j'⁻¹)⁻¹ := by rw [inv_inv]
    _ = _ := by rw [hi]; group

variable {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop}

theorem mem_and_mem_and_rel_of_hasPair {f : RelatedPairFamily Y R} {p p' : ComplexTwoSpace} {d : ℝ} (h : f.HasPair p p' d) : p ∈ Y ∧ p' ∈ Y ∧ R p p' := by
  obtain ⟨z, ha, hb, -⟩ := h
  subst ha hb
  exact ⟨(f.fst z).2, (f.snd z).2, f.rel z⟩

def subsetInclusion (hY : Y ⊆ genericLocus) : C(↥Y, ↥genericLocus) := ⟨fun y => ⟨y.1, hY y.2⟩, by fun_prop⟩

theorem holonomy_snd_eq_jump_conj_holonomy_fst (D : StandardHolonomyWithJump Y R G) (hY : Y ⊆ genericLocus) (f : RelatedPairFamily Y R) {z z' : f.Param} (ζ : Path z z') :
    D.holonomy.toFun ((ζ.map f.snd.continuous).map (subsetInclusion hY).continuous) =
      (D.jump (f.fst z).1 (f.snd z).1)⁻¹ * D.holonomy.toFun ((ζ.map f.fst.continuous).map (subsetInclusion hY).continuous) *
        D.jump (f.fst z').1 (f.snd z').1 := by
  unfold StandardHolonomyWithJump.jump
  exact D.toFun_eq_conj_jump ((ζ.map f.fst.continuous).map (subsetInclusion hY).continuous)
    ((ζ.map f.snd.continuous).map (subsetInclusion hY).continuous)
    (fun t => ⟨(f.fst (ζ t)).2, (f.snd (ζ t)).2, f.rel (ζ t)⟩)

theorem jumpsInDoubleCoset_of_hasPair (D : StandardHolonomyWithJump Y R G) (hY : Y ⊆ genericLocus) (f : RelatedPairFamily Y R) (x : G) {p0 p0' : ComplexTwoSpace} {d0 : ℝ}
    (h0 : f.HasPair p0 p0' d0) (g0 : G) (hg0 : g0 ∈ D.tuple.vertexSubgroup) (g0' : G) (hg0' : g0' ∈ D.tuple.vertexSubgroup)
    (hJ0 : D.jump p0 p0' = g0 * x * g0') : D.JumpsInDoubleCoset f x := by
  rintro p p' d ⟨z, ha, hb, -⟩
  obtain ⟨z0, ha0, hb0, -⟩ := h0
  have key := holonomy_snd_eq_jump_conj_holonomy_fst D hY f (PathConnectedSpace.somePath z0 z)
  rw [ha0, hb0, ha, hb, hJ0] at key
  set KA := D.holonomy.toFun (((PathConnectedSpace.somePath z0 z).map f.fst.continuous).map
    (subsetInclusion hY).continuous)
  set KB := D.holonomy.toFun (((PathConnectedSpace.somePath z0 z).map f.snd.continuous).map
    (subsetInclusion hY).continuous)
  refine ⟨KA⁻¹ * g0, D.tuple.vertexSubgroup.mul_mem (D.tuple.vertexSubgroup.inv_mem (D.isStandardHolonomy.mem_vertexSubgroup _)) hg0, g0' * KB,
    D.tuple.vertexSubgroup.mul_mem hg0' (D.isStandardHolonomy.mem_vertexSubgroup _), ?_⟩
  calc D.jump p p' = KA⁻¹ * ((g0 * x * g0') * ((g0 * x * g0')⁻¹ * KA * D.jump p p')) := by group
    _ = _ := by rw [← key]; group

open Classical in
noncomputable def gaugedJumpOnPantsTube (D : StandardHolonomyWithJump Y R G) (fq : C(↥arrangementComplement, ↥genericLocus)) (fa : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement))
    (ga : ↥(pantsTube verticalTubeRadius) → G) (y : ℂ × Circle × ℝ) : G :=
  if hy : y ∈ pantsTube verticalTubeRadius then ga ⟨y, hy⟩ * D.gaugeFn (fq (fa ⟨y, hy⟩)).1 else 1

theorem gaugedJumpOnPantsTube_apply (D : StandardHolonomyWithJump Y R G) (fq : C(↥arrangementComplement, ↥genericLocus)) (fa : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement))
    (ga : ↥(pantsTube verticalTubeRadius) → G) (u : ↥(pantsTube verticalTubeRadius)) : gaugedJumpOnPantsTube D fq fa ga u.1 = ga u * D.gaugeFn (fq (fa u)).1 := by
  unfold gaugedJumpOnPantsTube; rw [dif_pos u.2]

theorem foldJumpRule_gaugeTransform_comap (D : StandardHolonomyWithJump Y R G) (fq : C(↥arrangementComplement, ↥genericLocus)) (fa : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement))
    (ga : ↥(pantsTube verticalTubeRadius) → G) (ff : ℝ → ℂ → Circle → ComplexTwoSpace)
    (hff : ∀ x : ↥(pantsTube verticalTubeRadius), (fq (fa x)).1 = ff x.1.2.2 x.1.1 x.1.2.1)
    (Z : RelatedPairFamily Y R) (ε c : ℝ)
    (hmid : ∀ w ∈ midFaceBaseRegion, ∀ ϑ, Z.HasPair (ff ε w ϑ) (ff ε (conjFractionalLinear w) (-ϑ)) Real.pi)
    (hcirc : ∀ v, ‖v + 1‖ = 2 → v.re ≤ c → ∀ ϑ, ∃ d, Z.HasPair (ff ε v ϑ) (ff ε v (-ϑ)) d) :
    FoldJumpRule (((D.holonomy.comap fq).comap fa).gaugeTransform ga) ε c (gaugedJumpOnPantsTube D fq fa ga) := by
  intro x y x' y' δ δ' hrel
  rw [gaugedJumpOnPantsTube_apply, gaugedJumpOnPantsTube_apply, gaugedJumpOnPantsTube_apply, gaugedJumpOnPantsTube_apply]
  have hpt : ∀ t, ((δ.map fa.continuous).map fq.continuous t).1 ∈ Y ∧
      ((δ'.map fa.continuous).map fq.continuous t).1 ∈ Y ∧
      R ((δ.map fa.continuous).map fq.continuous t).1
        ((δ'.map fa.continuous).map fq.continuous t).1 := by
    intro t
    obtain ⟨h1, h2, h3⟩ := hrel t
    have e1 : ((δ.map fa.continuous).map fq.continuous t).1 = ff ε (δ t).1.1 (δ t).1.2.1 := by
      show (fq (fa (δ t))).1 = _
      rw [hff, h1]
    have e2 : ((δ'.map fa.continuous).map fq.continuous t).1 =
        ff ε (conjFractionalLinear (δ t).1.1) (-(δ t).1.2.1) := by
      show (fq (fa (δ' t))).1 = _
      rw [hff, h2]
    rw [e1, e2]
    rcases h3 with hm | ⟨hc1, hc2⟩
    · exact mem_and_mem_and_rel_of_hasPair (hmid _ hm _)
    · obtain ⟨d, hd⟩ := hcirc _ hc1 hc2 (δ t).1.2.1
      rw [conjFractionalLinear_eq_self_of_norm_add_one_eq_two hc1]; exact mem_and_mem_and_rel_of_hasPair hd
  have key := D.toFun_eq_conj_jump _ _ hpt
  show ga x' * D.holonomy.toFun ((δ'.map fa.continuous).map fq.continuous) * (ga y')⁻¹ =
    _ * (ga x * D.holonomy.toFun ((δ.map fa.continuous).map fq.continuous) * (ga y)⁻¹) * _
  rw [key]
  group

end FoldJumpHolonomy
end FourManifoldQuotient
