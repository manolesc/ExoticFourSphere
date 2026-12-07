import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps

open Set unitInterval

namespace FourManifoldQuotient

variable {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} {G : Type} [Group G]

namespace StandardHolonomyWithJump

theorem jump_self (D : StandardHolonomyWithJump Y R G) (p : ComplexTwoSpace) : D.jump p p = 1 := by simp [StandardHolonomyWithJump.jump]

theorem jump_mul_jump (D : StandardHolonomyWithJump Y R G) (p q r : ComplexTwoSpace) : D.jump p q * D.jump q r = D.jump p r := by
  simp [StandardHolonomyWithJump.jump, mul_assoc]

theorem jump_inv (D : StandardHolonomyWithJump Y R G) (p q : ComplexTwoSpace) : (D.jump p q)⁻¹ = D.jump q p := by
  simp [StandardHolonomyWithJump.jump]

def inclusionOfSubset (hY : Y ⊆ genericLocus) : C(↥Y, ↥genericLocus) := ⟨fun y => ⟨y.1, hY y.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem jump_eq_conj_of_path (D : StandardHolonomyWithJump Y R G) (f : RelatedPairFamily Y R) (hY : Y ⊆ genericLocus) {z w : f.Param} (ω : Path z w) :
    D.jump (f.fst w).1 (f.snd w).1 = (D.holonomy.toFun (ω.map ((inclusionOfSubset hY).comp f.fst).continuous))⁻¹ *
      D.jump (f.fst z).1 (f.snd z).1 * D.holonomy.toFun (ω.map ((inclusionOfSubset hY).comp f.snd).continuous) := by
  have := D.toFun_eq_conj_jump (ω.map ((inclusionOfSubset hY).comp f.fst).continuous) (ω.map ((inclusionOfSubset hY).comp f.snd).continuous)
    (fun t => ⟨(f.fst (ω t)).2, (f.snd (ω t)).2, f.rel (ω t)⟩)
  rw [this]
  simp only [StandardHolonomyWithJump.jump]
  change _ = (D.holonomy.toFun _)⁻¹ * (D.gaugeFn (f.fst z).1 * (D.gaugeFn (f.snd z).1)⁻¹) *
    ((D.gaugeFn (f.fst z).1 * (D.gaugeFn (f.snd z).1)⁻¹)⁻¹ * D.holonomy.toFun _ * (D.gaugeFn (f.fst w).1 * (D.gaugeFn (f.snd w).1)⁻¹))
  group

theorem jumpsInDoubleCoset_of_hasPair (D : StandardHolonomyWithJump Y R G) (f : RelatedPairFamily Y R) (hY : Y ⊆ genericLocus) {x : G} {p p' : ComplexTwoSpace} {d : ℝ}
    (h : f.HasPair p p' d) (hx : ∃ g ∈ D.tuple.vertexSubgroup, ∃ g' ∈ D.tuple.vertexSubgroup, D.jump p p' = g * x * g') : D.JumpsInDoubleCoset f x := by
  obtain ⟨z, rfl, rfl, -⟩ := h
  obtain ⟨g, hg, g', hg', e⟩ := hx
  rintro q q' d' ⟨w, rfl, rfl, -⟩
  set ω := PathConnectedSpace.somePath z w
  rw [jump_eq_conj_of_path D f hY ω, e]
  refine ⟨(D.holonomy.toFun (ω.map ((inclusionOfSubset hY).comp f.fst).continuous))⁻¹ * g,
    mul_mem (inv_mem (D.isStandardHolonomy.mem_vertexSubgroup _)) hg, g' * D.holonomy.toFun (ω.map ((inclusionOfSubset hY).comp f.snd).continuous),
    mul_mem hg' (D.isStandardHolonomy.mem_vertexSubgroup _), by group⟩

theorem jumpsInDoubleCoset_jump (D : StandardHolonomyWithJump Y R G) (f : RelatedPairFamily Y R) (hY : Y ⊆ genericLocus) {p p' : ComplexTwoSpace} {d : ℝ}
    (h : f.HasPair p p' d) : D.JumpsInDoubleCoset f (D.jump p p') :=
  D.jumpsInDoubleCoset_of_hasPair f hY h ⟨1, one_mem _, 1, one_mem _, by group⟩

noncomputable def pathOfMem (β : C(I, ComplexTwoSpace)) (hβ : ∀ t, β t ∈ genericLocus) : Path (⟨β 0, hβ 0⟩ : ↥genericLocus) ⟨β 1, hβ 1⟩ where
  toFun t := ⟨β t, hβ t⟩
  continuous_toFun := β.continuous.subtype_mk _
  source' := rfl
  target' := rfl

theorem exists_jump_cycle_eq_one_of_isFlatOn (D : StandardHolonomyWithJump Y R G) {Sl : Set ComplexTwoSpace} (hF : D.IsFlatOn Sl) (hY : Y ⊆ genericLocus)
    {p1 p2 p2' p3 p3' p1' : ComplexTwoSpace} {β1 β2 β3 : C(I, ComplexTwoSpace)}
    (hβ1 : ∀ t, β1 t ∈ Y ∧ β1 t ∈ Sl) (hβ2 : ∀ t, β2 t ∈ Y ∧ β2 t ∈ Sl)
    (hβ3 : ∀ t, β3 t ∈ Y ∧ β3 t ∈ Sl)
    (e10 : β1 0 = p2) (e11 : β1 1 = p2') (e20 : β2 0 = p3) (e21 : β2 1 = p3')
    (e30 : β3 0 = p1') (e31 : β3 1 = p1)
    (r1 : R p1 p2 ∨ R p2 p1) (r2 : R p2' p3 ∨ R p3 p2') (r3 : R p3' p1' ∨ R p1' p3') :
    ∃ k1 ∈ D.tuple.vertexSubgroup, ∃ k2 ∈ D.tuple.vertexSubgroup, ∃ k3 ∈ D.tuple.vertexSubgroup,
      D.jump p1 p2 * k1 * D.jump p2' p3 * k2 * D.jump p3' p1' * k3 = 1 := by
  obtain ⟨lam, hlam, hK⟩ := hF
  have eq : ∀ {p p'}, p ∈ Sl → p' ∈ Sl → (R p p' ∨ R p' p) → lam p = lam p' := by
    intro p p' hp hp' h
    rcases h with h | h
    · exact hlam p hp p' hp' h
    · exact (hlam p' hp' p hp h).symm
  have K : ∀ (β : C(I, ComplexTwoSpace)) (hβ : ∀ t, β t ∈ Y ∧ β t ∈ Sl),
      D.holonomy.toFun (pathOfMem β fun t => hY (hβ t).1) =
        D.gaugeFn (β 0) * (lam (β 0))⁻¹ * (D.gaugeFn (β 1) * (lam (β 1))⁻¹)⁻¹ :=
    fun β hβ => hK _ fun t => hβ t
  refine ⟨_, D.isStandardHolonomy.mem_vertexSubgroup (pathOfMem β1 fun t => hY (hβ1 t).1), _,
    D.isStandardHolonomy.mem_vertexSubgroup (pathOfMem β2 fun t => hY (hβ2 t).1), _,
    D.isStandardHolonomy.mem_vertexSubgroup (pathOfMem β3 fun t => hY (hβ3 t).1), ?_⟩
  rw [K β1 hβ1, K β2 hβ2, K β3 hβ3]
  have l1 := eq (hβ3 1).2 (hβ1 0).2 (by rw [e31, e10]; exact r1)
  have l2 := eq (hβ1 1).2 (hβ2 0).2 (by rw [e11, e20]; exact r2)
  have l3 := eq (hβ2 1).2 (hβ3 0).2 (by rw [e21, e30]; exact r3)
  subst e10 e11 e20 e21 e30 e31
  simp only [StandardHolonomyWithJump.jump]
  rw [l1, l2, l3]
  group

end StandardHolonomyWithJump

end FourManifoldQuotient
