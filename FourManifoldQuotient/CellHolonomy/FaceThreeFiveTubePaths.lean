import FourManifoldQuotient.CellHolonomy.FaceThreeFiveTubeMap

open Set unitInterval Complex

namespace FourManifoldQuotient

namespace FaceThreeFiveTube

theorem isAdmissibleBase_segment_of_abs_le (a₁ b₁ a₂ b₂ : ℝ)
    (hab : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → b₁ + t * (b₂ - b₁) = 0 →
      a₁ + t * (a₂ - a₁) ≠ 1 ∧ a₁ + t * (a₂ - a₁) ≠ -1)
    (ha1 : |a₁| ≤ 3) (ha2 : |a₂| ≤ 3) (hb1 : |b₁| ≤ 1) (hb2 : |b₂| ≤ 1) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsAdmissibleBase (ofReIm (a₁ + t * (a₂ - a₁)) (b₁ + t * (b₂ - b₁))) := by
  intro t h0 h1
  obtain ⟨ha1, ha1'⟩ := abs_le.mp ha1; obtain ⟨ha2, ha2'⟩ := abs_le.mp ha2
  obtain ⟨hb1, hb1'⟩ := abs_le.mp hb1; obtain ⟨hb2, hb2'⟩ := abs_le.mp hb2
  have h1' : 0 ≤ 1 - t := by linarith
  apply isAdmissibleBase_ofReIm
  · by_cases hb : b₁ + t * (b₂ - b₁) = 0
    · exact Or.inr (hab t h0 h1 hb)
    · exact Or.inl hb
  · have e1 := mul_nonneg h0 (by linarith : (0:ℝ) ≤ a₂ + 3)
    have e2 := mul_nonneg h1' (by linarith : (0:ℝ) ≤ a₁ + 3)
    have e3 := mul_nonneg h0 (by linarith : (0:ℝ) ≤ 3 - a₂)
    have e4 := mul_nonneg h1' (by linarith : (0:ℝ) ≤ 3 - a₁)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · have e1 := mul_nonneg h0 (by linarith : (0:ℝ) ≤ b₂ + 1)
    have e2 := mul_nonneg h1' (by linarith : (0:ℝ) ≤ b₁ + 1)
    have e3 := mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - b₂)
    have e4 := mul_nonneg h1' (by linarith : (0:ℝ) ≤ 1 - b₁)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

noncomputable def segmentPath (a₁ b₁ a₂ b₂ : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsAdmissibleBase (ofReIm (a₁ + t * (a₂ - a₁)) (b₁ + t * (b₂ - b₁)))) :
    Path (tubePoint (ofReIm a₁ b₁) (Real.pi / 2) (by simpa using h 0 le_rfl zero_le_one))
      (tubePoint (ofReIm a₂ b₂) (Real.pi / 2) (by simpa using h 1 zero_le_one le_rfl)) where
  toFun t := tubePoint (ofReIm (a₁ + t * (a₂ - a₁)) (b₁ + t * (b₂ - b₁))) (Real.pi / 2) (h t t.2.1 t.2.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_const
    unfold ofReIm; fun_prop
  source' := by apply Subtype.ext; simp [tubePoint]
  target' := by apply Subtype.ext; simp [tubePoint]

theorem segmentPath_apply (a₁ b₁ a₂ b₂ : ℝ) (h) (t : I) :
    segmentPath a₁ b₁ a₂ b₂ h t =
      tubePoint (ofReIm (a₁ + t * (a₂ - a₁)) (b₁ + t * (b₂ - b₁))) (Real.pi / 2) (h t t.2.1 t.2.2) := rfl

noncomputable def angleArcPath (w : ℂ) (hw : IsAdmissibleBase w) (θ₁ θ₂ θ₃ : ℝ) (h : Circle.exp θ₂ = Circle.exp θ₃) :
    Path (tubePoint w θ₁ hw) (tubePoint w θ₃ hw) where
  toFun t := tubePoint w (θ₁ + t * (θ₂ - θ₁)) hw
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const)
  source' := by apply Subtype.ext; simp [tubePoint]
  target' := by apply Subtype.ext; simp [tubePoint, h]

theorem angleArcPath_apply (w : ℂ) (hw : IsAdmissibleBase w) (θ₁ θ₂ θ₃ : ℝ) (h) (t : I) :
    angleArcPath w hw θ₁ θ₂ θ₃ h t = tubePoint w (θ₁ + t * (θ₂ - θ₁)) hw := rfl

theorem path_trans_mem_of_forall_mem {X : Type} [TopologicalSpace X] {a b c : X} (γ : Path a b) (δ : Path b c)
    (U : Set X) (h1 : ∀ t, γ t ∈ U) (h2 : ∀ t, δ t ∈ U) : ∀ t, (γ.trans δ) t ∈ U := by
  intro t; rw [Path.trans_apply]; split_ifs
  · exact h1 _
  · exact h2 _

theorem prod_four_eq_of_cyclic_conj {G : Type} [Group G] (g0 g1 g2 g3 k1 k2 k3 k4 z1 z2 z3 z4 : G) (h0 : g0 = 1)
    (e1 : g0 * k1 * g1⁻¹ = z1) (e2 : g1 * k2 * g2⁻¹ = z2) (e3 : g2 * k3 * g3⁻¹ = z3)
    (e4 : g3 * k4 * g0⁻¹ = z4) : z1 * z2 * z3 * z4 = (k1 * k2) * (k3 * k4) := by
  subst h0 e1 e2 e3 e4; group

theorem prod_two_eq_of_cyclic_conj {G : Type} [Group G] (g0 g1 k1 k2 z1 z2 : G) (h0 : g0 = 1)
    (e1 : g0 * k1 * g1⁻¹ = z1) (e2 : g1 * k2 * g0⁻¹ = z2) : z1 * z2 = k1 * k2 := by
  subst h0 e1 e2; group

theorem lowerIntervalCorrection_conj {G : Type} [Group G] (c α β : G) (w : ℂ) :
    lowerIntervalCorrection (c * α * c⁻¹) (c * β * c⁻¹) w = c * lowerIntervalCorrection α β w * c⁻¹ := by
  unfold lowerIntervalCorrection; split_ifs <;> group

theorem isPantsTable_conj {ρ : ℂ → ℝ} {G : Type} [Group G] (K1 K2 : Holonomy ↥(pantsTube ρ) G) (c α β μ : G)
    (h : ∀ {a b : ↥(pantsTube ρ)} (γ : Path a b), K2.toFun γ = c * K1.toFun γ * c⁻¹) (hp : IsPantsTable K1 α β μ) :
    IsPantsTable K2 (c * α * c⁻¹) (c * β * c⁻¹) (c * μ * c⁻¹) where
  commute_angleLoop_loopMinusOne := by simpa using hp.commute_angleLoop_loopMinusOne.map (MulAut.conj c)
  commute_angleLoop_loopOne := by simpa using hp.commute_angleLoop_loopOne.map (MulAut.conj c)
  holonomy_eq_of_upperHalfPlane p q γ θ h1 h2 := by rw [h, hp.holonomy_eq_of_upperHalfPlane γ θ h1 h2, conj_zpow]
  holonomy_eq_of_lowerHalfPlane p q γ θ h1 h2 := by rw [h, hp.holonomy_eq_of_lowerHalfPlane γ θ h1 h2, lowerIntervalCorrection_conj, lowerIntervalCorrection_conj, conj_zpow]; group
  holonomy_mem_closure p q γ := by
    rw [h]
    have := Subgroup.mem_map_of_mem (MulAut.conj c).toMonoidHom (hp.holonomy_mem_closure γ)
    rw [MonoidHom.map_closure] at this
    simpa [Set.image_insert_eq, Set.image_singleton] using this

section
variable {G : Type} [Group G] {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G}

theorem toFun_segmentPath_of_im_nonneg (hp : IsPantsTable K α β μ) (a₁ b₁ a₂ b₂ : ℝ) (h) (hb1 : 0 ≤ b₁) (hb2 : 0 ≤ b₂) :
    K.toFun (segmentPath a₁ b₁ a₂ b₂ h) = 1 := by
  rw [hp.holonomy_eq_of_upperHalfPlane _ (ContinuousMap.const I (Real.pi / 2)) (fun t => rfl) (fun t => by
    rw [segmentPath_apply]; simp only [tubePoint, ofReIm_im]
    nlinarith [mul_nonneg t.2.1 hb2, mul_nonneg (sub_nonneg.mpr t.2.2) hb1])]
  simp [angleTurns]

theorem toFun_segmentPath_of_im_nonpos (hp : IsPantsTable K α β μ) (a₁ b₁ a₂ b₂ : ℝ) (h) (hb1 : b₁ ≤ 0) (hb2 : b₂ ≤ 0) :
    K.toFun (segmentPath a₁ b₁ a₂ b₂ h) = (lowerIntervalCorrection α β (ofReIm a₁ b₁))⁻¹ * lowerIntervalCorrection α β (ofReIm a₂ b₂) := by
  rw [hp.holonomy_eq_of_lowerHalfPlane _ (ContinuousMap.const I (Real.pi / 2)) (fun t => rfl) (fun t => by
    rw [segmentPath_apply]; simp only [tubePoint, ofReIm_im]
    nlinarith [mul_nonneg t.2.1 (neg_nonneg.mpr hb2), mul_nonneg (sub_nonneg.mpr t.2.2) (neg_nonneg.mpr hb1)])]
  simp [angleTurns, tubePoint]

theorem toFun_angleArcPath_of_im_nonneg (hp : IsPantsTable K α β μ) (w : ℂ) (hw : IsAdmissibleBase w) (θ₁ θ₂ θ₃ : ℝ) (h) (him : 0 ≤ w.im) :
    K.toFun (angleArcPath w hw θ₁ θ₂ θ₃ h) = μ ^ (⌊θ₂ / (2 * Real.pi)⌋ - ⌊θ₁ / (2 * Real.pi)⌋) := by
  rw [hp.holonomy_eq_of_upperHalfPlane _ ⟨fun t => θ₁ + t * (θ₂ - θ₁), by fun_prop⟩ (fun t => rfl) (fun t => by
    rw [angleArcPath_apply]; exact him)]
  simp [angleTurns]

end

end FaceThreeFiveTube

end FourManifoldQuotient
