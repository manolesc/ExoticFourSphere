import FourManifoldQuotient.CellHolonomy.FaceTwoFiveTubePathHolonomy
import FourManifoldQuotient.CellHolonomy.FaceTwoFiveWordConjugation

open Set Complex Real

namespace FourManifoldQuotient
namespace FaceTwoFiveTube

variable {G : Type} [Group G]

theorem lowerIntervalCorrection_conj (c α β : G) (w : ℂ) :
    lowerIntervalCorrection (c * α * c⁻¹) (c * β * c⁻¹) w = c * lowerIntervalCorrection α β w * c⁻¹ := by
  unfold lowerIntervalCorrection; split_ifs <;> group

theorem isPantsTable_gaugeTransform_conj {ρ : ℂ → ℝ} (K : Holonomy ↥(pantsTube ρ) G) (g₀ : ↥(pantsTube ρ) → G) (c α β μ : G)
    (h : IsPantsTable (K.gaugeTransform g₀) α β μ) :
    IsPantsTable (K.gaugeTransform (fun p => c * g₀ p)) (c * α * c⁻¹) (c * β * c⁻¹) (c * μ * c⁻¹) := by
  have hh : ∀ {p q : ↥(pantsTube ρ)} (γ : Path p q),
      (K.gaugeTransform (fun p => c * g₀ p)).toFun γ = c * (K.gaugeTransform g₀).toFun γ * c⁻¹ := by
    intro p q γ; simp only [Holonomy.gaugeTransform]; group
  refine ⟨(Commute.conj_iff c).2 h.commute_angleLoop_loopMinusOne, (Commute.conj_iff c).2 h.commute_angleLoop_loopOne, ?_, ?_, ?_⟩
  · intro p q γ θ h1 h2
    rw [hh, h.holonomy_eq_of_upperHalfPlane γ θ h1 h2, conj_zpow]
  · intro p q γ θ h1 h2
    rw [hh, h.holonomy_eq_of_lowerHalfPlane γ θ h1 h2, lowerIntervalCorrection_conj, lowerIntervalCorrection_conj, conj_zpow]; group
  · intro p q γ
    have hx : c * (K.gaugeTransform g₀).toFun γ * c⁻¹ ∈
        (Subgroup.closure {α, β, μ}).map (MulAut.conj c).toMonoidHom :=
      ⟨_, h.holonomy_mem_closure γ, rfl⟩
    rw [MonoidHom.map_closure] at hx
    rw [hh]
    simpa [Set.image_insert_eq] using hx

theorem mul_eq_mul_of_mul_inv_eq {g1 k1 k2 x y : G} (h1 : 1 * k1 * g1⁻¹ = x) (h2 : g1 * k2 * 1⁻¹ = y) :
    k1 * k2 = x * y := by
  rw [← h1, ← h2]; group

end FaceTwoFiveTube

open FaceTwoFiveTube in
theorem pantsTableFaceTwoFive_of_hasPantsTableGauge [Fact HasPantsTableGauge] : PantsTableFaceTwoFive := by
  refine ⟨continuousFaceMap, fun p => rfl, ?_⟩
  intro G _ H v hH
  have hρc : ContinuousOn verticalTubeRadius {w | w ≠ 1 ∧ w ≠ -1} := by
    unfold verticalTubeRadius
    exact (continuous_const.div (continuous_norm.add continuous_const)
      (fun w => (by positivity : (0 : ℝ) < ‖w‖ + 1).ne')).continuousOn
  have hρp : ∀ w : ℂ, w ≠ 1 → w ≠ -1 → 0 < verticalTubeRadius w := fun w _ _ => by unfold verticalTubeRadius; positivity
  obtain ⟨g₀, α, β, μ, hg1, htab, hS⟩ := (Fact.out : HasPantsTableGauge) verticalTubeRadius hρc hρp G (H.comap continuousFaceMap) pointZeroAngleHalfPi
  have hA : ∀ p, g₀ p ∈ v.vertexSubgroup := hS v.vertexSubgroup (fun p q γ => hH.toFun_mem_vertexSubgroup _)
  have hx3 : v.fifth ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have pm := hH.satisfiesPureMappingClassRelations
  have eα : (H.comap continuousFaceMap).toFun pathZeroToNegTwoUpper * (H.comap continuousFaceMap).toFun pathNegTwoToZeroLower = 1 * α := by
    have h1 : g₀ pointZeroAngleHalfPi * _ * (g₀ pointNegTwoAngleHalfPi)⁻¹ = 1 := toFun_pathZeroToNegTwoUpper_eq_one htab
    have h2 : g₀ pointNegTwoAngleHalfPi * _ * (g₀ pointZeroAngleHalfPi)⁻¹ = α := toFun_pathNegTwoToZeroLower htab
    rw [hg1] at h1 h2; exact mul_eq_mul_of_mul_inv_eq h1 h2
  have eβ : (H.comap continuousFaceMap).toFun pathZeroToTwoLower * (H.comap continuousFaceMap).toFun pathTwoToZeroUpper = β * 1 := by
    have h1 : g₀ pointZeroAngleHalfPi * _ * (g₀ pointTwoAngleHalfPi)⁻¹ = β := toFun_pathZeroToTwoLower htab
    have h2 : g₀ pointTwoAngleHalfPi * _ * (g₀ pointZeroAngleHalfPi)⁻¹ = 1 := toFun_pathTwoToZeroUpper_eq_one htab
    rw [hg1] at h1 h2; exact mul_eq_mul_of_mul_inv_eq h1 h2
  have eμ : (H.comap continuousFaceMap).toFun angleHalfPiToThreeHalfPi * (H.comap continuousFaceMap).toFun angleThreeHalfPiToFiveHalfPi = 1 * μ := by
    have h1 : g₀ pointZeroAngleHalfPi * _ * (g₀ pointZeroAngleThreeHalfPi)⁻¹ = 1 := toFun_angleHalfPiToThreeHalfPi_eq_one htab
    have h2 : g₀ pointZeroAngleThreeHalfPi * _ * (g₀ pointZeroAngleHalfPi)⁻¹ = μ := toFun_angleThreeHalfPiToFiveHalfPi htab
    rw [hg1] at h1 h2; exact mul_eq_mul_of_mul_inv_eq h1 h2
  rw [one_mul, comap_toFun_pathZeroToNegTwoUpper hH, comap_toFun_pathNegTwoToZeroLower hH] at eα
  rw [mul_one, comap_toFun_pathZeroToTwoLower hH, comap_toFun_pathTwoToZeroUpper hH] at eβ
  rw [one_mul, comap_toFun_angleHalfPiToThreeHalfPi hH, comap_toFun_angleThreeHalfPiToFiveHalfPi hH] at eμ
  have wα := conj_alphaWord_eq v.first v.second v.third v.fourth v.fifth pm.conj_a_x1 pm.conj_a_x2 pm.conj_a_x3 pm.conj_b_x2 pm.conj_b_x3
  have wβ := conj_betaWord_eq v.first v.second v.third v.fourth v.fifth pm.conj_a_x1 pm.conj_a_x2 pm.conj_a_x3 pm.conj_b_x2 pm.conj_b_x3
  have wμ := conj_muWord_eq v.first v.second v.third v.fourth v.fifth pm.conj_a_x1 pm.conj_a_x2 pm.conj_a_x3 pm.conj_b_x2 pm.conj_b_x3
  have fα : v.evalWord [4, 5, 2, 4, -2, -5, -4, -1, -4, -3, -2, -5, -4] = v.fifth * α * v.fifth⁻¹ := by
    rw [← eα]
    simp only [FiveTuple.evalWord, chamberDirectionWord]
    simp [FiveTuple.letterValue]
    refine Eq.trans ?_ (Eq.trans wα.symm ?_) <;> group
  have fβ : v.evalWord [4, 5, 2] = v.fifth * β * v.fifth⁻¹ := by
    rw [← eβ]
    simp only [FiveTuple.evalWord, chamberDirectionWord]
    simp [FiveTuple.letterValue]
    refine Eq.trans ?_ (Eq.trans wβ.symm ?_) <;> group
  have fμ : v.evalWord [4] = v.fifth * μ * v.fifth⁻¹ := by
    rw [← eμ]
    simp only [FiveTuple.evalWord, chamberDirectionWord]
    simp [FiveTuple.letterValue]
    refine Eq.trans ?_ (Eq.trans wμ.symm ?_) <;> group
  refine ⟨fun p => v.fifth * g₀ p, fun p => v.vertexSubgroup.mul_mem hx3 (hA p), ?_⟩
  rw [fα, fβ, fμ]
  exact isPantsTable_gaugeTransform_conj (H.comap continuousFaceMap) g₀ v.fifth α β μ htab

instance instFactPantsTableFaceTwoFive [Fact HasPantsTableGauge] : Fact PantsTableFaceTwoFive := ⟨pantsTableFaceTwoFive_of_hasPantsTableGauge⟩

end FourManifoldQuotient
