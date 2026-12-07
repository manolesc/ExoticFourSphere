import FourManifoldQuotient.CellHolonomy.RayHolonomy

open Set

namespace FourManifoldQuotient
namespace ChamberHolonomy

variable {G : Type} [Group G] (H : Holonomy ↥arrangementComplement G)

noncomputable def baseChamberTransition (D : Fin 6) : G := (chamberDirectionHolonomy H 0 1)⁻¹ * chamberDirectionHolonomy H 0 D

noncomputable def chamberGenerator (C : Fin 12) (D : Fin 6) : G := (chamberDirectionHolonomy H C 1)⁻¹ * chamberDirectionHolonomy H C D * (baseChamberTransition H D)⁻¹

noncomputable def chamberContaining (p : ↥arrangementComplement) : Fin 12 := by
  classical exact if p ∈ chamberSlitSet 0 then 0 else Classical.choose (exists_mem_chamberSlitSet p)

lemma mem_chamberSlitSet_chamberContaining (p : ↥arrangementComplement) : p ∈ chamberSlitSet (chamberContaining p) := by
  unfold chamberContaining; split_ifs with h
  · exact h
  · exact Classical.choose_spec (exists_mem_chamberSlitSet p)

lemma chamberContaining_eq_zero_of_mem_imaginaryDirectionTube {p : ↥arrangementComplement} {D : Fin 6} (hp : p ∈ imaginaryDirectionTube D) : chamberContaining p = 0 := by
  unfold chamberContaining; rw [if_pos (show p ∈ chamberSlitSet 0 from ambientImaginaryDirectionSet_subset_ambientChamberSet (mem_imaginaryDirectionTube_iff.1 hp))]

noncomputable def rayGauge (p : ↥arrangementComplement) : G := (chamberDirectionHolonomy H (chamberContaining p) 1)⁻¹ * rayHolonomy H (chamberContaining p) p

def chamberGeneratorSubgroup : Subgroup G := Subgroup.closure (range fun CD : Fin 12 × Fin 6 => chamberGenerator H CD.1 CD.2)

lemma rayGauge_mul_inv_mul_mem_chamberGeneratorSubgroup (C : Fin 12) {p : ↥arrangementComplement} (hp : p ∈ chamberSlitSet C) : rayGauge H p * (rayHolonomy H C p)⁻¹ * chamberDirectionHolonomy H C 1 ∈ chamberGeneratorSubgroup H := by
  obtain ⟨D, hD⟩ := exists_rayHolonomy_mul_inv_eq_chamberDirectionHolonomy H (chamberContaining p) C (mem_chamberSlitSet_chamberContaining p) hp
  have : rayGauge H p * (rayHolonomy H C p)⁻¹ * chamberDirectionHolonomy H C 1 = chamberGenerator H (chamberContaining p) D * (chamberGenerator H C D)⁻¹ := by
    calc rayGauge H p * (rayHolonomy H C p)⁻¹ * chamberDirectionHolonomy H C 1
        = (chamberDirectionHolonomy H (chamberContaining p) 1)⁻¹ * (rayHolonomy H (chamberContaining p) p * (rayHolonomy H C p)⁻¹) * chamberDirectionHolonomy H C 1 := by simp only [rayGauge]; group
      _ = (chamberDirectionHolonomy H (chamberContaining p) 1)⁻¹ * (chamberDirectionHolonomy H (chamberContaining p) D * (chamberDirectionHolonomy H C D)⁻¹) * chamberDirectionHolonomy H C 1 := by rw [hD]
      _ = chamberGenerator H (chamberContaining p) D * (chamberGenerator H C D)⁻¹ := by simp only [chamberGenerator]; group
  rw [this]
  exact mul_mem (Subgroup.subset_closure ⟨(chamberContaining p, D), rfl⟩)
    (inv_mem (Subgroup.subset_closure ⟨(C, D), rfl⟩))

lemma gaugeTransform_toFun_eq_of_forall_mem_chamberSlitSet (C : Fin 12) {p q : ↥arrangementComplement} (γ : Path p q) (hγ : ∀ t, γ t ∈ chamberSlitSet C) :
    (H.gaugeTransform (rayGauge H)).toFun γ =
      (rayGauge H p * (rayHolonomy H C p)⁻¹ * chamberDirectionHolonomy H C 1) * (rayGauge H q * (rayHolonomy H C q)⁻¹ * chamberDirectionHolonomy H C 1)⁻¹ := by
  show rayGauge H p * H.toFun γ * (rayGauge H q)⁻¹ = _
  rw [toFun_eq_inv_rayHolonomy_mul_rayHolonomy H C γ hγ]; group

lemma rayGauge_mul_inv_rayHolonomy_of_mem_imaginaryDirectionTube (C : Fin 12) {D : Fin 6} {p : ↥arrangementComplement} (hp : p ∈ imaginaryDirectionTube D) :
    rayGauge H p * (rayHolonomy H C p)⁻¹ = (chamberDirectionHolonomy H 0 1)⁻¹ * chamberDirectionHolonomy H 0 D * (chamberDirectionHolonomy H C D)⁻¹ := by
  have h0 := chamberContaining_eq_zero_of_mem_imaginaryDirectionTube hp
  have h1 := rayHolonomy_mul_inv_eq_of_mem_imaginaryDirectionTube H 0 C D hp
  rw [show rayGauge H p = (chamberDirectionHolonomy H 0 1)⁻¹ * rayHolonomy H 0 p by simp only [rayGauge, h0]]
  calc (chamberDirectionHolonomy H 0 1)⁻¹ * rayHolonomy H 0 p * (rayHolonomy H C p)⁻¹ = (chamberDirectionHolonomy H 0 1)⁻¹ * (rayHolonomy H 0 p * (rayHolonomy H C p)⁻¹) := by
        group
    _ = _ := by rw [h1]; group

lemma satisfiesChamberDirectionRelations_chamberGenerator : SatisfiesChamberDirectionRelations (chamberGenerator H) := by
  intro C C' D D' hrel
  have h := chamberDirectionHolonomy_mul_inv_eq_of_sign_eq H C C' D D' hrel
  have : chamberDirectionHolonomy H C D' = chamberDirectionHolonomy H C D * (chamberDirectionHolonomy H C' D)⁻¹ * chamberDirectionHolonomy H C' D' := by rw [h]; group
  simp only [chamberGenerator]; rw [this]; group

lemma chamberGenerator_zero_eq_one (D : Fin 6) : chamberGenerator H 0 D = 1 := by simp only [chamberGenerator, baseChamberTransition]; group

lemma chamberGenerator_apply_one_eq_one (C : Fin 12) : chamberGenerator H C 1 = 1 := by simp only [chamberGenerator, baseChamberTransition]; group

lemma gaugeTransform_toFun_eq_inv_mul_chamberGenerator (C : Fin 12) (D D' : Fin 6) {p q : ↥arrangementComplement} (γ : Path p q) (hp : p ∈ imaginaryDirectionTube D)
    (hq : q ∈ imaginaryDirectionTube D') (hγ : ∀ t, γ t ∈ chamberSlitSet C) :
    (H.gaugeTransform (rayGauge H)).toFun γ = (chamberGenerator H C D)⁻¹ * chamberGenerator H C D' := by
  rw [gaugeTransform_toFun_eq_of_forall_mem_chamberSlitSet H C γ hγ, rayGauge_mul_inv_rayHolonomy_of_mem_imaginaryDirectionTube H C hp, rayGauge_mul_inv_rayHolonomy_of_mem_imaginaryDirectionTube H C hq]
  simp only [chamberGenerator, baseChamberTransition]; group

lemma gaugeTransform_toFun_mem_chamberGeneratorSubgroup {p q : ↥arrangementComplement} (γ : Path p q) : (H.gaugeTransform (rayGauge H)).toFun γ ∈ chamberGeneratorSubgroup H := by
  refine (Subgroup.mem_toSubmonoid _ _).1 ((H.gaugeTransform (rayGauge H)).toFun_mem_of_isOpen_cover (fun C => chamberSlitSet C) isOpen_chamberSlitSet
    exists_mem_chamberSlitSet (chamberGeneratorSubgroup H).toSubmonoid ?_ γ)
  intro C p q γ hγ
  rw [gaugeTransform_toFun_eq_of_forall_mem_chamberSlitSet H C γ hγ]
  exact (Subgroup.mem_toSubmonoid _ _).2 (mul_mem (rayGauge_mul_inv_mul_mem_chamberGeneratorSubgroup H C (by simpa using hγ 0))
    (inv_mem (rayGauge_mul_inv_mul_mem_chamberGeneratorSubgroup H C (by simpa using hγ 1))))

end ChamberHolonomy

open ChamberHolonomy in
theorem hasChamberDirectionHolonomyGauge : HasChamberDirectionHolonomyGauge :=
  ⟨pathConnectedSpace_arrangementComplement, fun _ _ H => ⟨rayGauge H, chamberGenerator H, satisfiesChamberDirectionRelations_chamberGenerator H, chamberGenerator_zero_eq_one H, chamberGenerator_apply_one_eq_one H,
    fun C D D' _ _ γ hp hq hγ => gaugeTransform_toFun_eq_inv_mul_chamberGenerator H C D D' γ hp hq hγ, fun _ _ γ => gaugeTransform_toFun_mem_chamberGeneratorSubgroup H γ⟩⟩

instance instFactHasChamberDirectionHolonomyGauge : Fact HasChamberDirectionHolonomyGauge := ⟨hasChamberDirectionHolonomyGauge⟩

end FourManifoldQuotient
