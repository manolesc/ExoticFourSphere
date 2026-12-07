import FourManifoldQuotient.CellHolonomy.FaceOneFiveTubeArcMembership

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceOneFiveTube

variable {G : Type} [Group G]

def conjInvHom (c : G) : G →* G where
  toFun x := c⁻¹ * x * c
  map_one' := by group
  map_mul' x y := by group

lemma lowerIntervalCorrection_map (φ : G →* G) (α β : G) (w : ℂ) : lowerIntervalCorrection (φ α) (φ β) w = φ (lowerIntervalCorrection α β w) := by
  unfold lowerIntervalCorrection; split_ifs <;> simp

lemma isPantsTable_map {ρ : ℂ → ℝ} {K K' : Holonomy ↥(pantsTube ρ) G} {α β μ : G} (φ : G →* G)
    (hK : ∀ ⦃p q : ↥(pantsTube ρ)⦄ (γ : Path p q), K'.toFun γ = φ (K.toFun γ)) (h : IsPantsTable K α β μ) :
    IsPantsTable K' (φ α) (φ β) (φ μ) where
  commute_angleLoop_loopMinusOne := h.commute_angleLoop_loopMinusOne.map φ
  commute_angleLoop_loopOne := h.commute_angleLoop_loopOne.map φ
  holonomy_eq_of_upperHalfPlane := by intro p q γ θ h1 h2; rw [hK, h.holonomy_eq_of_upperHalfPlane γ θ h1 h2, map_zpow]
  holonomy_eq_of_lowerHalfPlane := by
    intro p q γ θ h1 h2
    rw [hK, h.holonomy_eq_of_lowerHalfPlane γ θ h1 h2, map_mul, map_mul, map_inv, map_zpow, lowerIntervalCorrection_map, lowerIntervalCorrection_map]
  holonomy_mem_closure := by
    intro p q γ
    rw [hK]
    have := Subgroup.mem_map_of_mem φ (h.holonomy_mem_closure γ)
    rwa [MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      at this

noncomputable def constQuarterTurnAngle : C(I, ℝ) := ⟨fun _ => Real.pi / 2, continuous_const⟩
noncomputable def halfTurnAngleFromQuarter : C(I, ℝ) := ⟨fun t => Real.pi / 2 + Real.pi * t, by fun_prop⟩
noncomputable def halfTurnAngleFromNegQuarter : C(I, ℝ) := ⟨fun t => -(Real.pi / 2) + Real.pi * t, by fun_prop⟩

lemma angleTurns_constQuarterTurnAngle : angleTurns constQuarterTurnAngle = 0 := by simp [angleTurns, constQuarterTurnAngle]

lemma angleTurns_halfTurnAngleFromQuarter : angleTurns halfTurnAngleFromQuarter = 0 := by
  show ⌊(Real.pi / 2 + Real.pi * ((1 : I) : ℝ)) / (2 * Real.pi)⌋ -
    ⌊(Real.pi / 2 + Real.pi * ((0 : I) : ℝ)) / (2 * Real.pi)⌋ = 0
  have hp := Real.pi_pos
  rw [Set.Icc.coe_one, Set.Icc.coe_zero,
    show (Real.pi / 2 + Real.pi * 1) / (2 * Real.pi) = 3 / 4 by
      rw [div_eq_iff (by positivity)]; ring,
    show (Real.pi / 2 + Real.pi * 0) / (2 * Real.pi) = 1 / 4 by
      rw [div_eq_iff (by positivity)]; ring,
    Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩,
    Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩]
  rfl

lemma angleTurns_halfTurnAngleFromNegQuarter : angleTurns halfTurnAngleFromNegQuarter = 1 := by
  show ⌊(-(Real.pi / 2) + Real.pi * ((1 : I) : ℝ)) / (2 * Real.pi)⌋ -
    ⌊(-(Real.pi / 2) + Real.pi * ((0 : I) : ℝ)) / (2 * Real.pi)⌋ = 1
  have hp := Real.pi_pos
  rw [Set.Icc.coe_one, Set.Icc.coe_zero,
    show (-(Real.pi / 2) + Real.pi * 1) / (2 * Real.pi) = 1 / 4 by
      rw [div_eq_iff (by positivity)]; ring,
    show (-(Real.pi / 2) + Real.pi * 0) / (2 * Real.pi) = -1 / 4 by
      rw [div_eq_iff (by positivity)]; ring,
    Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩,
    (Int.floor_eq_iff (z := -1)).mpr ⟨by norm_num, by norm_num⟩]
  rfl

lemma lowerIntervalCorrection_basePoint (α β : G) : lowerIntervalCorrection α β basePoint.1.1 = 1 := by simp [lowerIntervalCorrection, basePoint, tubePoint]
lemma lowerIntervalCorrection_leftPoint (α β : G) : lowerIntervalCorrection α β leftPoint.1.1 = α⁻¹ := by simp [lowerIntervalCorrection, leftPoint, tubePoint]
lemma lowerIntervalCorrection_rightPoint (α β : G) : lowerIntervalCorrection α β rightPoint.1.1 = β := by norm_num [lowerIntervalCorrection, rightPoint, tubePoint]

section
variable (v : FiveTuple G)

lemma evalWord_cons (n : ℤ) (w : List ℤ) : v.evalWord (n :: w) = v.letterValue n * v.evalWord w := by simp [FiveTuple.evalWord]
lemma evalWord_nil : v.evalWord [] = 1 := rfl

lemma conjInvHom_loopAroundNegOne_word : conjInvHom v.second ((v.evalWord [-1, -4, -2])⁻¹ * v.evalWord [-1, -4] * ((v.evalWord [])⁻¹ * v.evalWord [])) =
    v.evalWord [2] := by
  simp only [conjInvHom, MonoidHom.coe_mk, OneHom.coe_mk, evalWord_cons, evalWord_nil]
  simp [FiveTuple.letterValue]

lemma conjInvHom_loopAroundOne_word_of_relations (h : v.SatisfiesPureMappingClassRelations) : conjInvHom v.second ((v.evalWord [])⁻¹ * v.evalWord [] * ((v.evalWord [])⁻¹ * v.evalWord [-1, -4, -2])) =
    v.evalWord [-2, 3, -1, -4, -3] := by
  simp only [conjInvHom, MonoidHom.coe_mk, OneHom.coe_mk, evalWord_cons, evalWord_nil]
  simp [FiveTuple.letterValue]
  have r1 := h.conj_a_x1
  calc _ = v.second⁻¹ * v.first⁻¹ * v.fourth⁻¹ := by group
    _ = v.second⁻¹ * v.first⁻¹ * (v.fourth⁻¹ * v.third * v.fourth) * v.fourth⁻¹ * v.third⁻¹ := by group
    _ = v.second⁻¹ * v.first⁻¹ * (v.first * v.third * v.first⁻¹) * v.fourth⁻¹ * v.third⁻¹ := by rw [r1]
    _ = _ := by group

lemma conjInvHom_angleLoop_word_of_relations (h : v.SatisfiesPureMappingClassRelations) : conjInvHom v.second ((v.evalWord [])⁻¹ * v.evalWord [2, 4, 1, 3] * ((v.evalWord [])⁻¹ * v.evalWord [-1, -4, -2])) =
    v.evalWord [3] := by
  simp only [conjInvHom, MonoidHom.coe_mk, OneHom.coe_mk, evalWord_cons, evalWord_nil]
  simp [FiveTuple.letterValue]
  have r1 := h.conj_a_x1
  calc _ = v.fourth * (v.first * v.third * v.first⁻¹) * v.fourth⁻¹ := by group
    _ = v.fourth * (v.fourth⁻¹ * v.third * v.fourth) * v.fourth⁻¹ := by rw [r1]
    _ = _ := by group

end

end FaceOneFiveTube

open FaceOneFiveTube in
theorem pantsTableFaceOneFive_of_hasPantsTableGauge [Fact HasPantsTableGauge] : PantsTableFaceOneFive := by
  refine ⟨continuousFaceMap, fun p => rfl, ?_⟩
  intro G _ H v hv
  have hρc : ContinuousOn verticalTubeRadius {w | w ≠ 1 ∧ w ≠ -1} := by
    apply Continuous.continuousOn; unfold verticalTubeRadius
    exact continuous_const.div (continuous_norm.add continuous_const) (fun w => by positivity)
  have hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < verticalTubeRadius w := fun w _ _ => by unfold verticalTubeRadius; positivity
  obtain ⟨g, α, β, μ, hg0, htab, hS⟩ := (Fact.out : HasPantsTableGauge) verticalTubeRadius hρc hρp G (H.comap continuousFaceMap) basePoint
  have hA : ∀ p, g p ∈ v.vertexSubgroup := hS v.vertexSubgroup (fun p q γ => hv.toFun_mem_vertexSubgroup _)
  set K := H.comap continuousFaceMap with hKdef
  have tab : ∀ (C : Fin 12) (D D' : Fin 6) ⦃p q : ↥(pantsTube verticalTubeRadius)⦄ (γ : Path p q), continuousFaceMap p ∈ imaginaryDirectionTube D →
      continuousFaceMap q ∈ imaginaryDirectionTube D' → (∀ t, continuousFaceMap (γ t) ∈ chamberSlitSet C) →
      K.toFun γ = (v.evalWord (chamberDirectionWord C D))⁻¹ * v.evalWord (chamberDirectionWord C D') :=
    fun C D D' p q γ hp hq hγ => hv.toFun_eq_of_mem_chamberSlitSet C D D' (γ.map continuousFaceMap.continuous) hp hq hγ
  have kA1 := tab 2 0 5 upperArcToLeft continuousFaceMap_basePoint_mem continuousFaceMap_leftPoint_mem continuousFaceMap_upperArcToLeft_mem
  have kA2 := tab 0 5 0 lowerArcFromLeft continuousFaceMap_leftPoint_mem continuousFaceMap_basePoint_mem continuousFaceMap_lowerArcFromLeft_mem
  have kB1 := tab 0 0 1 lowerArcToRight continuousFaceMap_basePoint_mem continuousFaceMap_rightPoint_mem continuousFaceMap_lowerArcToRight_mem
  have kB2 := tab 1 1 0 upperArcFromRight continuousFaceMap_rightPoint_mem continuousFaceMap_basePoint_mem continuousFaceMap_upperArcFromRight_mem
  have kM1 := tab 7 0 3 angleHalfTurn continuousFaceMap_basePoint_mem continuousFaceMap_oppositeAnglePoint_mem continuousFaceMap_angleHalfTurn_mem
  have kμback := tab 1 3 0 angleHalfTurnBack continuousFaceMap_oppositeAnglePoint_mem continuousFaceMap_basePoint_mem continuousFaceMap_angleHalfTurnBack_mem
  have w1 : chamberDirectionWord 2 0 = [-1, -4, -2] := rfl
  have w2 : chamberDirectionWord 2 5 = [-1, -4] := rfl
  have w3 : chamberDirectionWord 0 5 = [] := rfl
  have w4 : chamberDirectionWord 0 0 = [] := rfl
  have w5 : chamberDirectionWord 0 1 = [] := rfl
  have w6 : chamberDirectionWord 1 1 = [] := rfl
  have w7 : chamberDirectionWord 1 0 = [-1, -4, -2] := rfl
  have w8 : chamberDirectionWord 7 0 = [] := rfl
  have w9 : chamberDirectionWord 7 3 = [2, 4, 1, 3] := rfl
  have w10 : chamberDirectionWord 1 3 = [] := rfl
  rw [w1, w2] at kA1; rw [w3, w4] at kA2; rw [w4, w5] at kB1; rw [w6, w7] at kB2
  rw [w8, w9] at kM1; rw [w10, w7] at kμback
  have eA1 : g basePoint * K.toFun upperArcToLeft * (g leftPoint)⁻¹ = μ ^ angleTurns constQuarterTurnAngle :=
    htab.holonomy_eq_of_upperHalfPlane upperArcToLeft constQuarterTurnAngle (fun _ => rfl) (fun t => by
      show 0 ≤ (complexOfReIm (-2 * t) (4 * t * (1 - t))).im
      rw [complexOfReIm_im]; have := t.2.1; have := t.2.2; nlinarith)
  have eA2 : g leftPoint * K.toFun lowerArcFromLeft * (g basePoint)⁻¹ =
      (lowerIntervalCorrection α β leftPoint.1.1)⁻¹ * lowerIntervalCorrection α β basePoint.1.1 * μ ^ angleTurns constQuarterTurnAngle :=
    htab.holonomy_eq_of_lowerHalfPlane lowerArcFromLeft constQuarterTurnAngle (fun _ => rfl) (fun t => by
      show (complexOfReIm (-2 + 2 * t) (-(4 * t * (1 - t)))).im ≤ 0
      rw [complexOfReIm_im]; have := t.2.1; have := t.2.2; nlinarith)
  have eB1 : g basePoint * K.toFun lowerArcToRight * (g rightPoint)⁻¹ =
      (lowerIntervalCorrection α β basePoint.1.1)⁻¹ * lowerIntervalCorrection α β rightPoint.1.1 * μ ^ angleTurns constQuarterTurnAngle :=
    htab.holonomy_eq_of_lowerHalfPlane lowerArcToRight constQuarterTurnAngle (fun _ => rfl) (fun t => by
      show (complexOfReIm (2 * t) (-(4 * t * (1 - t)))).im ≤ 0
      rw [complexOfReIm_im]; have := t.2.1; have := t.2.2; nlinarith)
  have eB2 : g rightPoint * K.toFun upperArcFromRight * (g basePoint)⁻¹ = μ ^ angleTurns constQuarterTurnAngle :=
    htab.holonomy_eq_of_upperHalfPlane upperArcFromRight constQuarterTurnAngle (fun _ => rfl) (fun t => by
      show 0 ≤ (complexOfReIm (2 - 2 * t) (4 * t * (1 - t))).im
      rw [complexOfReIm_im]; have := t.2.1; have := t.2.2; nlinarith)
  have eM1 : g basePoint * K.toFun angleHalfTurn * (g oppositeAnglePoint)⁻¹ = μ ^ angleTurns halfTurnAngleFromQuarter :=
    htab.holonomy_eq_of_upperHalfPlane angleHalfTurn halfTurnAngleFromQuarter (fun _ => rfl) (fun t => by show 0 ≤ (complexOfReIm 0 0).im; simp)
  have eμback : g oppositeAnglePoint * K.toFun angleHalfTurnBack * (g basePoint)⁻¹ = μ ^ angleTurns halfTurnAngleFromNegQuarter :=
    htab.holonomy_eq_of_upperHalfPlane angleHalfTurnBack halfTurnAngleFromNegQuarter (fun _ => rfl) (fun t => by show 0 ≤ (complexOfReIm 0 0).im; simp)
  simp only [angleTurns_constQuarterTurnAngle, angleTurns_halfTurnAngleFromQuarter, angleTurns_halfTurnAngleFromNegQuarter, zpow_zero, zpow_one, lowerIntervalCorrection_basePoint, lowerIntervalCorrection_leftPoint, lowerIntervalCorrection_rightPoint, hg0,
    one_mul, mul_one, inv_one, inv_inv] at eA1 eA2 eB1 eB2 eM1 eμback
  rw [mul_inv_eq_one] at eA1 eM1
  have hα : α = K.toFun upperArcToLeft * K.toFun lowerArcFromLeft := by rw [← eA2, eA1]
  have hμ : μ = K.toFun angleHalfTurn * K.toFun angleHalfTurnBack := by rw [← eμback, eM1]
  have hβ : β = K.toFun lowerArcToRight * K.toFun upperArcFromRight := by
    have : g rightPoint = (K.toFun upperArcFromRight)⁻¹ := eq_inv_of_mul_eq_one_left eB2
    rw [← eB1, this, inv_inv]
  refine ⟨fun p => (v.second)⁻¹ * g p, fun p => v.vertexSubgroup.mul_mem (v.vertexSubgroup.inv_mem
    (Subgroup.subset_closure (by simp))) (hA p), ?_⟩
  have hK' : ∀ ⦃p q : ↥(pantsTube verticalTubeRadius)⦄ (γ : Path p q),
      (K.gaugeTransform (fun p => (v.second)⁻¹ * g p)).toFun γ = conjInvHom v.second ((K.gaugeTransform g).toFun γ) := by
    intro p q γ
    show (v.second)⁻¹ * g p * K.toFun γ * ((v.second)⁻¹ * g q)⁻¹ = (v.second)⁻¹ * (g p * K.toFun γ * (g q)⁻¹) * v.second
    group
  have := isPantsTable_map (conjInvHom v.second) hK' htab
  rwa [hα, hβ, hμ, kA1, kA2, kB1, kB2, kM1, kμback, conjInvHom_loopAroundNegOne_word, conjInvHom_loopAroundOne_word_of_relations v hv.satisfiesPureMappingClassRelations, conjInvHom_angleLoop_word_of_relations v hv.satisfiesPureMappingClassRelations] at this

instance instFactPantsTableFaceOneFive [Fact HasPantsTableGauge] : Fact PantsTableFaceOneFive := ⟨pantsTableFaceOneFive_of_hasPantsTableGauge⟩

end FourManifoldQuotient
