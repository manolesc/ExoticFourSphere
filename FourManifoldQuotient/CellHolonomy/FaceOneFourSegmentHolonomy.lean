import FourManifoldQuotient.CellHolonomy.FaceOneFourTubeMap

open Set unitInterval

namespace FourManifoldQuotient
namespace FaceOneFourTube

noncomputable section

variable {G : Type} [Group G]

theorem lowerIntervalCorrection_conj (c α β : G) (w : ℂ) :
    lowerIntervalCorrection (c * α * c⁻¹) (c * β * c⁻¹) w = c * lowerIntervalCorrection α β w * c⁻¹ := by
  unfold lowerIntervalCorrection; split_ifs <;> group

theorem isPantsTable_conj {ρ : ℂ → ℝ} {K K' : Holonomy ↥(pantsTube ρ) G} {α β μ : G} (c : G) (h : IsPantsTable K α β μ)
    (hK : ∀ {a b : ↥(pantsTube ρ)} (γ : Path a b), K'.toFun γ = c * K.toFun γ * c⁻¹) :
    IsPantsTable K' (c * α * c⁻¹) (c * β * c⁻¹) (c * μ * c⁻¹) where
  commute_angleLoop_loopMinusOne := by
    have := h.commute_angleLoop_loopMinusOne.map (MulAut.conj c)
    simpa [MulAut.conj_apply] using this
  commute_angleLoop_loopOne := by
    have := h.commute_angleLoop_loopOne.map (MulAut.conj c)
    simpa [MulAut.conj_apply] using this
  holonomy_eq_of_upperHalfPlane := by
    intro p q γ θ h1 h2
    rw [hK, h.holonomy_eq_of_upperHalfPlane γ θ h1 h2, conj_zpow]
  holonomy_eq_of_lowerHalfPlane := by
    intro p q γ θ h1 h2
    rw [hK, h.holonomy_eq_of_lowerHalfPlane γ θ h1 h2, lowerIntervalCorrection_conj, lowerIntervalCorrection_conj, conj_zpow]; group
  holonomy_mem_closure := by
    intro p q γ
    have := Subgroup.mem_map_of_mem (MulAut.conj c).toMonoidHom (h.holonomy_mem_closure γ)
    rw [MonoidHom.map_closure] at this
    rw [hK]
    convert this using 2
    · simp [Set.image_insert_eq, MulAut.conj_apply]
    · simp [MulAut.conj_apply]

def segmentAngleLift (θ1 θ2 : ℝ) : C(I, ℝ) := ⟨fun t => interpolate θ1 θ2 t, (continuous_interpolate _ _).comp continuous_subtype_val⟩

theorem angleTurns_segmentAngleLift (θ1 θ2 : ℝ) :
    angleTurns (segmentAngleLift θ1 θ2) = ⌊θ2 / (2 * Real.pi)⌋ - ⌊θ1 / (2 * Real.pi)⌋ := by
  simp [angleTurns, segmentAngleLift]

theorem interpolate_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : I) : 0 ≤ interpolate a b t := by
  have := t.2.1; have := t.2.2; unfold interpolate; nlinarith

theorem interpolate_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (t : I) : interpolate a b t ≤ 0 := by
  have := t.2.1; have := t.2.2; unfold interpolate; nlinarith

theorem holonomy_segmentPath_of_nonneg_im {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) {x1 y1 θ1 x2 y2 θ2 : ℝ} (h)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    K.toFun (segmentPath x1 y1 θ1 x2 y2 θ2 h) = μ ^ (⌊θ2 / (2 * Real.pi)⌋ - ⌊θ1 / (2 * Real.pi)⌋) := by
  rw [hK.holonomy_eq_of_upperHalfPlane _ (segmentAngleLift θ1 θ2) (fun t => rfl) (fun t => by simpa using interpolate_nonneg hy1 hy2 t), angleTurns_segmentAngleLift]

theorem holonomy_segmentPath_of_nonpos_im {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) {x1 y1 θ1 x2 y2 θ2 : ℝ} (h)
    (hy1 : y1 ≤ 0) (hy2 : y2 ≤ 0) :
    K.toFun (segmentPath x1 y1 θ1 x2 y2 θ2 h) = (lowerIntervalCorrection α β (complexOfReIm x1 y1))⁻¹ * lowerIntervalCorrection α β (complexOfReIm x2 y2) *
      μ ^ (⌊θ2 / (2 * Real.pi)⌋ - ⌊θ1 / (2 * Real.pi)⌋) := by
  rw [hK.holonomy_eq_of_lowerHalfPlane _ (segmentAngleLift θ1 θ2) (fun t => rfl) (fun t => by simpa using interpolate_nonpos hy1 hy2 t), angleTurns_segmentAngleLift]
  rfl

theorem intCast_mul_re (n : ℤ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by simp [Complex.mul_re]
theorem intCast_mul_im (n : ℤ) (z : ℂ) : ((n : ℂ) * z).im = n * z.im := by simp [Complex.mul_im]

theorem continuousFaceMap_tubePoint_mem_chamberSlitSet (C : Fin 12) (x y θ : ℝ) (h : HasTubeRadiusGtTenth x y)
    (hC : ∀ i, 0 < (chamberSignVector C i : ℝ) * formRealParts x y θ i ∨ (chamberSignVector C i : ℝ) * formImParts x y θ i ≠ 0) :
    continuousFaceMap (tubePoint x y θ h) ∈ chamberSlitSet C := by
  intro i
  rw [Complex.mem_slitPlane_iff, intCast_mul_re, intCast_mul_im, (arrangementForm_continuousFaceMap_tubePoint_re_im x y θ h i).1, (arrangementForm_continuousFaceMap_tubePoint_re_im x y θ h i).2]
  exact hC i

theorem continuousFaceMap_tubePoint_mem_imaginaryDirectionTube (D : Fin 6) (x y θ : ℝ) (h : HasTubeRadiusGtTenth x y)
    (hD : ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * formImParts x y θ i) : continuousFaceMap (tubePoint x y θ h) ∈ imaginaryDirectionTube D := by
  intro i
  rw [(arrangementForm_continuousFaceMap_tubePoint_re_im x y θ h i).2]
  exact hD i

theorem segmentPath_map_mem_chamberSlitSet (C : Fin 12) {x1 y1 θ1 x2 y2 θ2 : ℝ} (h)
    (hC : ∀ t : I, ∀ i, 0 < (chamberSignVector C i : ℝ) * formRealParts (interpolate x1 x2 t) (interpolate y1 y2 t) (interpolate θ1 θ2 t) i ∨
      (chamberSignVector C i : ℝ) * formImParts (interpolate x1 x2 t) (interpolate y1 y2 t) (interpolate θ1 θ2 t) i ≠ 0) :
    ∀ t, (segmentPath x1 y1 θ1 x2 y2 θ2 h).map continuousFaceMap.continuous t ∈ chamberSlitSet C :=
  fun t => continuousFaceMap_tubePoint_mem_chamberSlitSet C _ _ _ (h t) (hC t)

theorem trans_mem_of_forall_mem {X : Type} [TopologicalSpace X] {S : Set X} {a b c : X} {γ : Path a b}
    {δ : Path b c} (h1 : ∀ t, γ t ∈ S) (h2 : ∀ t, δ t ∈ S) : ∀ t, γ.trans δ t ∈ S := by
  intro t
  have : γ.trans δ t ∈ range (γ.trans δ) := mem_range_self t
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact h1 s
  · rw [← hs]; exact h2 s

theorem map_trans_mem_of_forall_mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {S : Set Y} {a b c : X} {γ : Path a b} {δ : Path b c} (h1 : ∀ t, γ.map f.continuous t ∈ S)
    (h2 : ∀ t, δ.map f.continuous t ∈ S) : ∀ t, (γ.trans δ).map f.continuous t ∈ S := by
  rw [Path.map_trans]; exact trans_mem_of_forall_mem h1 h2

end

end FaceOneFourTube
end FourManifoldQuotient
