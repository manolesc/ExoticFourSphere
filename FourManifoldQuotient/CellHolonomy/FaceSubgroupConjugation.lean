import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import FourManifoldQuotient.CellHolonomy.WordNormalForm

open Set Subgroup FaceGroupPresentation

namespace FourManifoldQuotient

namespace FaceSubgroupRelations

variable {G : Type} [Group G]

theorem mem_closure_iff_conj_mem_closure {S S' : Set G} (t : G) (h1 : ∀ y ∈ S, t⁻¹ * y * t ∈ closure S')
    (h2 : ∀ y ∈ S', t * y * t⁻¹ ∈ closure S) :
    ∀ y, y ∈ closure S ↔ t⁻¹ * y * t ∈ closure S' := by
  have k1 : closure S ≤ (closure S').comap (MulAut.conj t⁻¹).toMonoidHom := by
    rw [closure_le]; intro y hy; simpa using h1 y hy
  have k2 : closure S' ≤ (closure S).comap (MulAut.conj t).toMonoidHom := by
    rw [closure_le]; intro y hy; simpa using h2 y hy
  intro y; constructor
  · intro hy; simpa using k1 hy
  · intro hy
    have := k2 hy
    have e : t * (t⁻¹ * y * t) * t⁻¹ = y := by group
    simpa [e] using this

theorem mem_closure_iff_conj_of_foldRelations {j α β μ : G} (h : FoldRelations j α β μ) :
    ∀ y, y ∈ closure ({α, β, μ} : Set G) ↔ j⁻¹ * y * j ∈ closure ({α, β, μ} : Set G) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨m1, m2, m3⟩ := mem_closure_triple α β μ
  have hc : ∀ y ∈ ({α, β, μ} : Set G), j⁻¹ * y * j ∈ closure ({α, β, μ} : Set G) := by
    intro y hy
    rcases hy with hy | hy | hy <;> rw [hy]
    · rw [h1]; exact mul_mem m1 m2
    · rw [h2]; exact inv_mem m2
    · rw [h3]; exact m3
  refine mem_closure_iff_conj_mem_closure j hc fun y hy => ?_
  have e : j * y * j⁻¹ = (j * j) * (j⁻¹ * y * j) * (j * j)⁻¹ := by group
  rw [e, h4]; exact mul_mem (mul_mem (inv_mem m3) (hc y hy)) (inv_mem (inv_mem m3))

theorem isConjBy_of_eq (A : Subgroup G) {x y : G} (h : x = y) : IsConjBy A x y := ⟨1, one_mem _, by simp [h]⟩

variable {a b x1 x2 x3 : G}

theorem second_mem_vertexSubgroup : b ∈ vertexSubgroup a b x1 x2 x3 := subset_closure (by simp)
theorem fourth_mem_vertexSubgroup : x2 ∈ vertexSubgroup a b x1 x2 x3 := subset_closure (by simp)
theorem fifth_mem_vertexSubgroup : x3 ∈ vertexSubgroup a b x1 x2 x3 := subset_closure (by simp)

theorem mem_faceSubgroupOneFive_iff_conj_mem_faceSubgroupFourFive {t : G} (h1 : t⁻¹ * x1 * t = (twistFourFive x1 x2 x3)⁻¹) (h2 : t⁻¹ * b * t = b)
    (h3 : t⁻¹ * (twistThreeFour a x1 x2 * x1⁻¹) * t = twistOneThreeInFaceFourFive a b x1 x2 x3) :
    ∀ y, y ∈ faceSubgroupOneFive a b x1 x2 ↔ t⁻¹ * y * t ∈ faceSubgroupFourFive a b x1 x2 x3 := by
  unfold faceSubgroupOneFive faceSubgroupFourFive
  set q := twistFourFive x1 x2 x3
  set u := twistThreeFour a x1 x2
  have hT : twistOneThreeInFaceFourFive a b x1 x2 x3 = a⁻¹ * q * b⁻¹ := rfl
  obtain ⟨n1, n2, n3⟩ := mem_closure_triple q a b
  obtain ⟨m1, m2, m3⟩ := mem_closure_triple x1 b u
  refine mem_closure_iff_conj_mem_closure t ?_ ?_
  · intro y hy
    rcases hy with hy | hy | hy <;> rw [hy]
    · rw [h1]; exact inv_mem n1
    · rw [h2]; exact n3
    · have e : t⁻¹ * u * t = (t⁻¹ * (u * x1⁻¹) * t) * (t⁻¹ * x1 * t) := by group
      rw [e, h3, h1, hT]
      exact mul_mem (mul_mem (mul_mem (inv_mem n2) n1) (inv_mem n3)) (inv_mem n1)
  · intro y hy
    rcases hy with hy | hy | hy <;> rw [hy]
    · have e : t * q * t⁻¹ = (t * (t⁻¹ * x1 * t) * t⁻¹)⁻¹ := by rw [h1]; group
      rw [e]
      have e' : t * (t⁻¹ * x1 * t) * t⁻¹ = x1 := by group
      rw [e']; exact inv_mem m1
    · have e2 : t * a * t⁻¹ = (t * q * t⁻¹) * (t * b * t⁻¹)⁻¹ * (t * twistOneThreeInFaceFourFive a b x1 x2 x3 * t⁻¹)⁻¹ := by
        rw [hT]; group
      have hq : t * q * t⁻¹ = x1⁻¹ := by
        rw [show q = (t⁻¹ * x1 * t)⁻¹ by rw [h1, inv_inv]]; group
      have hb : t * b * t⁻¹ = b := by nth_rewrite 1 [← h2]; group
      have hu : t * twistOneThreeInFaceFourFive a b x1 x2 x3 * t⁻¹ = u * x1⁻¹ := by rw [← h3]; group
      rw [e2, hq, hb, hu]
      exact mul_mem (mul_mem (inv_mem m1) (inv_mem m2)) (inv_mem (mul_mem m3 (inv_mem m1)))
    · have hb : t * b * t⁻¹ = b := by nth_rewrite 1 [← h2]; group
      rw [hb]; exact m2

theorem faceSubgroupTwoFive_conj_of_foldRelations {j : G} (hr5 : b * x2 * b⁻¹ = x3⁻¹ * x2 * x3)
    (hF : FoldRelations j (x2 * (twistThreeFour a x1 x2)⁻¹ * (twistOneFour b x2 x3)⁻¹) (twistOneFour b x2 x3) x2) :
    (∀ y, y ∈ faceSubgroupTwoFive a b x1 x2 x3 ↔ j⁻¹ * y * j ∈ faceSubgroupTwoFive a b x1 x2 x3) ∧ (j * j = x2 ∨ j * j = x2⁻¹) ∧
    IsConjBy (faceSubgroupTwoFive a b x1 x2 x3) (j⁻¹ * twistThreeFour a x1 x2 * j) ((twistOneThreeInFaceTwoFive a b x1 x2 x3)⁻¹ * x2) ∧
    IsConjBy (vertexSubgroup a b x1 x2 x3) (j⁻¹ * twistOneThreeInFaceTwoFive a b x1 x2 x3 * j) ((twistThreeFour a x1 x2)⁻¹ * x2) := by
  have hT : twistOneThreeInFaceTwoFive a b x1 x2 x3 = x2 * (twistOneFour b x2 x3)⁻¹ * (twistThreeFour a x1 x2)⁻¹ := rfl
  rw [hT]
  set u := twistThreeFour a x1 x2
  set m := twistOneFour b x2 x3
  have hJ : faceSubgroupTwoFive a b x1 x2 x3 = closure {x2 * u⁻¹ * m⁻¹, m, x2} := by
    unfold faceSubgroupTwoFive
    obtain ⟨n1, n2, n3⟩ := mem_closure_triple (x2 * u⁻¹ * m⁻¹) m x2
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple x2 u m
    apply le_antisymm
    · refine closure_triple_le n3 ?_ n2
      have e : u = (x2⁻¹ * (x2 * u⁻¹ * m⁻¹) * m)⁻¹ := by group
      have k := inv_mem (mul_mem (mul_mem (inv_mem n3) n1) n2)
      rwa [← e] at k
    · exact closure_triple_le (mul_mem (mul_mem m1 (inv_mem m2)) (inv_mem m3)) m3 m1
  have hcomm : x2 * m = m * x2 := by
    have hb : b * x2 = x3⁻¹ * x2 * x3 * b := by rw [← hr5]; group
    simp only [m, twistOneFour]
    calc x2 * (x2 * x3 * b) = x2 * x3 * (x3⁻¹ * x2 * x3 * b) := by group
      _ = x2 * x3 * b * x2 := by rw [← hb]; group
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have hmA : m ∈ faceSubgroupTwoFive a b x1 x2 x3 := by unfold faceSubgroupTwoFive; exact subset_closure (Or.inr (Or.inr rfl))
  have hmV : m ∈ vertexSubgroup a b x1 x2 x3 := mul_mem (mul_mem fourth_mem_vertexSubgroup fifth_mem_vertexSubgroup) second_mem_vertexSubgroup
  refine ⟨?_, Or.inr (by rw [h4]), ?_, ?_⟩
  · rw [hJ]; exact mem_closure_iff_conj_of_foldRelations ⟨h1, h2, h3, h4⟩
  · refine ⟨m⁻¹, inv_mem hmA, ?_⟩
    have e : j⁻¹ * u * j =
        (j⁻¹ * m * j)⁻¹ * (j⁻¹ * (x2 * u⁻¹ * m⁻¹) * j)⁻¹ * (j⁻¹ * x2 * j) := by group
    rw [e, h1, h2, h3]; group
  · refine ⟨x2⁻¹ * m⁻¹, mul_mem (inv_mem fourth_mem_vertexSubgroup) (inv_mem hmV), ?_⟩
    have e : j⁻¹ * (x2 * m⁻¹ * u⁻¹) * j = (j⁻¹ * x2 * j) * (j⁻¹ * m * j)⁻¹ * (j⁻¹ * x2 * j)⁻¹ *
        (j⁻¹ * (x2 * u⁻¹ * m⁻¹) * j) * (j⁻¹ * m * j) := by group
    rw [e, h1, h2, h3]
    calc x2 * m⁻¹⁻¹ * x2⁻¹ * (x2 * u⁻¹ * m⁻¹ * m) * m⁻¹ = (x2 * m) * u⁻¹ * m⁻¹ := by group
      _ = (m * x2) * u⁻¹ * m⁻¹ := by rw [hcomm]
      _ = _ := by group

theorem faceSubgroupThreeFive_conj_of_foldRelations {j' : G}
    (hF : FoldRelations j' (twistOneFour b x2 x3) ((twistOneFour b x2 x3)⁻¹ * x3 * a⁻¹) x3⁻¹) :
    (∀ y, y ∈ faceSubgroupThreeFive a b x2 x3 ↔ j'⁻¹ * y * j' ∈ faceSubgroupThreeFive a b x2 x3) ∧
    IsConjBy (vertexSubgroup a b x1 x2 x3) (j'⁻¹ * x3 * j') x3 ∧
    IsConjBy (faceSubgroupThreeFive a b x2 x3) (j'⁻¹ * a⁻¹ * j') (twistOneFour b x2 x3 * x3⁻¹) ∧
    IsConjBy (vertexSubgroup a b x1 x2 x3) (j'⁻¹ * (twistOneFour b x2 x3)⁻¹ * j') (a * x3⁻¹) := by
  set m := twistOneFour b x2 x3
  have hJ : faceSubgroupThreeFive a b x2 x3 = closure {m, m⁻¹ * x3 * a⁻¹, x3⁻¹} := by
    unfold faceSubgroupThreeFive
    obtain ⟨n1, n2, n3⟩ := mem_closure_triple m (m⁻¹ * x3 * a⁻¹) x3⁻¹
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple x3 a m
    apply le_antisymm
    · refine closure_triple_le (by simpa using inv_mem n3) ?_ n1
      have e : a = (m⁻¹ * x3 * a⁻¹)⁻¹ * m⁻¹ * (x3⁻¹)⁻¹ := by group
      have k := mul_mem (mul_mem (inv_mem n2) (inv_mem n1)) (inv_mem n3)
      rwa [← e] at k
    · exact closure_triple_le m3 (mul_mem (mul_mem (inv_mem m3) m1) (inv_mem m2)) (inv_mem m1)
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨?_, isConjBy_of_eq _ ?_, ⟨x3, ?_, ?_⟩, isConjBy_of_eq _ ?_⟩
  · rw [hJ]; exact mem_closure_iff_conj_of_foldRelations ⟨h1, h2, h3, h4⟩
  · have e : j'⁻¹ * x3 * j' = (j'⁻¹ * x3⁻¹ * j')⁻¹ := by group
    rw [e, h3, inv_inv]
  · unfold faceSubgroupThreeFive; exact subset_closure (Or.inl rfl)
  · have e : j'⁻¹ * a⁻¹ * j' = (j'⁻¹ * x3⁻¹ * j') * (j'⁻¹ * m * j') *
        (j'⁻¹ * (m⁻¹ * x3 * a⁻¹) * j') := by group
    rw [e, h3, h1, h2]; group
  · have e : j'⁻¹ * m⁻¹ * j' = (j'⁻¹ * m * j')⁻¹ := by group
    rw [e, h1]; group

end FaceSubgroupRelations

theorem FaceSubgroupRelations.coordChange_mem_genericLocus (p : ↥arrangementComplement) : coordChange p.1 ∈ genericLocus := by
  have h := p.2
  simp only [arrangementComplement, mem_setOf_eq] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp [arrangementForm] at h0 h1 h2 h3 h4
  simp only [genericLocus, coordChange, Set.mem_setOf_eq]
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro e
    have := (div_eq_one_iff_eq h4).1 e
    exact h2 (by linear_combination -this)
  · intro e
    rw [← mul_div_assoc] at e
    have := (div_eq_one_iff_eq h4).1 e
    exact h3 (by linear_combination -this)
  · intro e
    rw [← mul_div_assoc] at e
    have := (div_eq_one_iff_eq h4).1 e
    exact h1 (by linear_combination -this)

noncomputable def FaceSubgroupRelations.coordChangeMap : C(↥arrangementComplement, ↥genericLocus) :=
  ⟨fun p => ⟨coordChange p.1, FaceSubgroupRelations.coordChange_mem_genericLocus p⟩, by
    apply Continuous.subtype_mk
    have h4 : ∀ p : ↥arrangementComplement, p.1.2 - 1 - p.1.1 ≠ 0 := fun p => by
      have := p.2 4; simpa [arrangementForm] using this
    exact Continuous.prodMk (by fun_prop)
      (Continuous.div continuous_const (by fun_prop) h4)⟩

end FourManifoldQuotient
