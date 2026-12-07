import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped ComplexConjugate
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluingMapSymmetries
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem scaledLogNorm_inv (z : ℂ) : g.scaledLogNorm z⁻¹ = -g.scaledLogNorm z := by
  simp [GluingData.scaledLogNorm, logNorm, norm_inv, Real.log_inv, neg_div]

theorem scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := by
  simp [GluingData.scaledLogNorm, logNorm]

theorem scaledLogNorm_neg (z : ℂ) : g.scaledLogNorm (-z) = g.scaledLogNorm z := by
  simp [GluingData.scaledLogNorm, logNorm]

theorem localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp [localCoordAtOne, map_div₀, map_ofNat]

theorem transitionAtZero_conj (w : ℂ) : transitionAtZero (conj w) = conj (transitionAtZero w) := by
  simp [transitionAtZero, map_div₀, map_ofNat]

theorem transitionAtInfinity_conj (w : ℂ) : transitionAtInfinity (conj w) = conj (transitionAtInfinity w) := by
  simp [transitionAtInfinity, map_div₀, map_ofNat]

def StripEndCondition (D : TubeFace) (j : Fin 3) (ρ e : ℝ) : Prop := -1 < neighborLogRadius D j ρ e ∧ 30 < ‖logCellCoords D j ρ e‖

theorem mem_tubeStrip_iff {D : TubeFace} {p : ComplexTwoSpace} : p ∈ g.tubeStrip D 1 ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧
    -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < 1 ∧ ∀ j, StripEndCondition D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) := Iff.rfl

theorem mem_tubeStrip_of_scaledLogNorm_eq_neg {D D' : TubeFace} {p p' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (h1 : p'.1 ≠ 0) (h2 : p'.2 ≠ 0)
    (h3 : p'.2 ≠ 1) (hr : g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1)
    (hj : ∀ j', ∃ j, g.neighborOffset D' j' p'.2 = g.neighborOffset D j p.2 ∧
      ∀ ρ e, |ρ| < 1 → StripEndCondition D j ρ e → StripEndCondition D' j' (-ρ) e) : p' ∈ g.tubeStrip D' 1 := by
  rw [mem_tubeStrip_iff] at hp ⊢
  obtain ⟨-, -, -, a1, a2, a3⟩ := hp
  refine ⟨h1, h2, h3, by linarith, by linarith, fun j' => ?_⟩
  obtain ⟨j, he, hc⟩ := hj j'
  rw [he, hr]
  exact hc _ _ (abs_lt.mpr ⟨a1, a2⟩) (a3 j)

theorem transitionAtZero_one_sub_inv {w : ℂ} (h0 : w ≠ 0) : transitionAtZero (1 - w⁻¹) = localCoordAtOne w := by
  unfold transitionAtZero localCoordAtOne
  by_cases h : w + 1 = 0
  · have : w = -1 := by linear_combination h
    subst this; norm_num
  · have h' : 2 - (1 - w⁻¹) = (w + 1) / w := by field_simp <;> ring
    rw [h']; field_simp <;> ring

theorem transitionAtInfinity_one_sub_inv {w : ℂ} (h0 : w ≠ 0) : transitionAtInfinity (1 - w⁻¹) = -transitionAtZero w := by
  unfold transitionAtZero transitionAtInfinity
  by_cases h : w - 2 = 0
  · have : w = 2 := by linear_combination h
    subst this; norm_num
  · have h' : 2 * (1 - w⁻¹) - 1 = (w - 2) / w := by field_simp <;> ring
    have h2 : 2 - w ≠ 0 := fun e => h (by linear_combination -e)
    rw [h']; field_simp <;> ring

theorem localCoordAtOne_one_sub_inv {w : ℂ} (h0 : w ≠ 0) : localCoordAtOne (1 - w⁻¹) = -transitionAtInfinity w := by
  unfold localCoordAtOne transitionAtInfinity
  by_cases h : 2 * w - 1 = 0
  · have : w = 1 / 2 := by linear_combination h / 2
    subst this; norm_num
  · have h1 : 1 - w⁻¹ - 1 = -1 / w := by field_simp <;> ring
    have h2 : 1 - w⁻¹ + 1 = (2 * w - 1) / w := by field_simp <;> ring
    rw [h1, h2]; field_simp

theorem transitionAtZero_one_sub (f : ℂ) : transitionAtZero (1 - f) = -localCoordAtOne f := by
  unfold transitionAtZero localCoordAtOne
  by_cases h : f + 1 = 0
  · have : f = -1 := by linear_combination h
    subst this; norm_num
  · have h' : 2 - (1 - f) = f + 1 := by ring
    rw [h']; field_simp <;> ring

theorem transitionAtInfinity_one_sub (f : ℂ) : transitionAtInfinity (1 - f) = -transitionAtInfinity f := by
  unfold transitionAtInfinity
  have h' : 2 * (1 - f) - 1 = -(2 * f - 1) := by ring
  rw [h', div_neg]

theorem localCoordAtOne_one_sub (f : ℂ) : localCoordAtOne (1 - f) = -transitionAtZero f := by
  unfold transitionAtZero localCoordAtOne
  have h1 : 1 - f - 1 = -f := by ring
  have h2 : 1 - f + 1 = 2 - f := by ring
  rw [h1, h2]; ring

theorem localCoordAtOne_inv (w : ℂ) (h0 : w ≠ 0) : localCoordAtOne w⁻¹ = -localCoordAtOne w := by
  unfold localCoordAtOne
  by_cases h : w + 1 = 0
  · have : w = -1 := by linear_combination h
    subst this; norm_num
  · have h1 : w⁻¹ - 1 = -(w - 1) / w := by field_simp <;> ring
    have h2 : w⁻¹ + 1 = (w + 1) / w := by field_simp <;> ring
    rw [h1, h2]; field_simp <;> ring

end MonopoleEquations.GluingMapSymmetries
