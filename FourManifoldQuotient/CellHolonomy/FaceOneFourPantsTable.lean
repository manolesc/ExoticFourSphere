import FourManifoldQuotient.CellHolonomy.FaceOneFourRectangleLoop

open Set unitInterval

namespace FourManifoldQuotient
namespace FaceOneFourTube

variable {G : Type} [Group G]

theorem continuousOn_horizontalTubeRadius : ContinuousOn horizontalTubeRadius {w | w ≠ 1 ∧ w ≠ -1} := by
  apply Continuous.continuousOn; unfold horizontalTubeRadius; fun_prop

theorem horizontalTubeRadius_pos (w : ℂ) (h1 : w ≠ 1) (h2 : w ≠ -1) : 0 < horizontalTubeRadius w := by
  unfold horizontalTubeRadius
  refine lt_min one_pos (lt_min (norm_pos_iff.2 (sub_ne_zero.2 h1)) (norm_pos_iff.2 ?_))
  intro e; exact h2 (by linear_combination e)

set_option maxRecDepth 100000 in
theorem conj_evalWord_neg_five_neg_one {v : FiveTuple G} (h : v.SatisfiesPureMappingClassRelations) : v.first * v.evalWord [-5, -1, -4, -2, 4, 1] * v.first⁻¹ = v.evalWord [4, -2, -5, -4] := by
  rw [h.evalWord_eq_of_normalForm_eq (w := [4, -2, -5, -4]) (w' := [1] ++ [-5, -1, -4, -2, 4, 1] ++ [-1]) (by decide)]
  simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one, FiveTuple.letterValue_neg_one, mul_one]

set_option maxRecDepth 100000 in
theorem conj_evalWord_neg_one_neg_four {v : FiveTuple G} (h : v.SatisfiesPureMappingClassRelations) : v.first * v.evalWord [-1, -4, 2, 4, 1] * v.first⁻¹ = v.evalWord [5, 2, -5] := by
  rw [h.evalWord_eq_of_normalForm_eq (w := [5, 2, -5]) (w' := [1] ++ [-1, -4, 2, 4, 1] ++ [-1]) (by decide)]
  simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one, FiveTuple.letterValue_neg_one, mul_one]

set_option maxRecDepth 100000 in
theorem conj_evalWord_five_neg_one {v : FiveTuple G} (h : v.SatisfiesPureMappingClassRelations) : v.first * v.evalWord [5, -1, 2, 4, 1] * v.first⁻¹ = v.evalWord [4, 5, 2] := by
  rw [h.evalWord_eq_of_normalForm_eq (w := [4, 5, 2]) (w' := [1] ++ [5, -1, 2, 4, 1] ++ [-1]) (by decide)]
  simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one, FiveTuple.letterValue_neg_one, mul_one]

end FaceOneFourTube

open FaceOneFourTube in
theorem pantsTableFaceOneFour_of_hasPantsTableGauge [Fact HasPantsTableGauge] : PantsTableFaceOneFour := by
  refine ⟨continuousFaceMap, fun p => rfl, ?_⟩
  intro G _ H v hv
  obtain ⟨g₀, α', β', μ', hg1, htab, hS⟩ :=
    (Fact.out : HasPantsTableGauge) horizontalTubeRadius continuousOn_horizontalTubeRadius horizontalTubeRadius_pos G (H.comap continuousFaceMap) basePoint
  have hA : ∀ p, g₀ p ∈ v.vertexSubgroup := hS v.vertexSubgroup (fun p q γ => hv.toFun_mem_vertexSubgroup _)
  have key : ∀ L : Path basePoint basePoint, ((H.comap continuousFaceMap).gaugeTransform g₀).toFun L = H.toFun (L.map continuousFaceMap.continuous) := by
    intro L
    show g₀ basePoint * H.toFun (L.map continuousFaceMap.continuous) * (g₀ basePoint)⁻¹ = _
    rw [hg1]; group
  have eα : α' = v.evalWord [-5, -1, -4, -2, 4, 1] := by
    rw [← holonomy_loopAroundMinusOne_of_isPantsTable htab, key loopAroundMinusOne, holonomy_map_loopAroundMinusOne_of_isStandardGauge hv, ← FiveTuple.evalWord_append]; rfl
  have eβ : β' = v.evalWord [-1, -4, 2, 4, 1] := by
    rw [← holonomy_rectangleLoop_of_isPantsTable htab, key rectangleLoop, holonomy_map_rectangleLoop_of_isStandardGauge hv]
  have eμ : μ' = v.evalWord [5, -1, 2, 4, 1] := by
    rw [← toFun_angleLoop_of_isPantsTable htab, key angleLoop, toFun_map_angleLoop_of_isStandardGauge hv]
  have ha : v.first ∈ v.vertexSubgroup := by simpa using FiveTuple.letterValue_mem_vertexSubgroup v 1
  refine ⟨fun p => v.first * g₀ p, fun p => v.vertexSubgroup.mul_mem ha (hA p), ?_⟩
  have htab' := isPantsTable_conj (K' := (H.comap continuousFaceMap).gaugeTransform (fun p => v.first * g₀ p)) v.first htab (fun {a b} γ => by
    show v.first * g₀ a * (H.comap continuousFaceMap).toFun γ * (v.first * g₀ b)⁻¹ = v.first * (g₀ a * (H.comap continuousFaceMap).toFun γ * (g₀ b)⁻¹) * v.first⁻¹
    group)
  rw [eα, eβ, eμ, conj_evalWord_neg_five_neg_one hv.satisfiesPureMappingClassRelations, conj_evalWord_neg_one_neg_four hv.satisfiesPureMappingClassRelations, conj_evalWord_five_neg_one hv.satisfiesPureMappingClassRelations] at htab'
  exact htab'

instance instFactPantsTableFaceOneFour [Fact HasPantsTableGauge] : Fact PantsTableFaceOneFour := ⟨pantsTableFaceOneFour_of_hasPantsTableGauge⟩

end FourManifoldQuotient
