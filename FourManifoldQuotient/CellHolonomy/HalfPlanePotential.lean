import FourManifoldQuotient.CellHolonomy.LiftedTubeDomain

open Set unitInterval Classical Real

namespace FourManifoldQuotient
namespace PantsHolonomy

variable {G : Type} [Group G] {ρ : ℂ → ℝ} (hρc : ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1})
  (hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w) (K : Holonomy ↥(pantsTube ρ) G)

theorem one_mul_one_eq_one : (1 : ℝ) * 1 = 1 := by norm_num
theorem neg_one_mul_neg_one_eq_one : (-1 : ℝ) * -1 = 1 := by norm_num

noncomputable def halfPlanePotential (sg : ℝ) (z : LiftedTubeCoords) : G := liftPotential K (liftedCovering hρc hρp (liftedHalfPlane_subset_liftedTubeDomain sg)) (halfPlaneCenter sg) z

noncomputable def halfPlaneAngleHolonomy (sg : ℝ) : G := halfPlanePotential hρc hρp K sg (halfPlaneCenter sg + fullTurnVector)

noncomputable def potentialAtCanonicalLift (sg : ℝ) (p : ↥(pantsTube ρ)) : G := halfPlanePotential hρc hρp K sg (liftPoint p (argIco p.1.2.1))

theorem liftPoint_eq_argIco_add_floor_smul_fullTurnVector (p : ↥(pantsTube ρ)) {θ : ℝ} (h : Circle.exp θ = p.1.2.1) :
    liftPoint p θ = liftPoint p (argIco p.1.2.1) + ((⌊θ / (2 * π)⌋ : ℤ) : ℝ) • fullTurnVector := by
  rw [add_int_smul_fullTurnVector]; simp only [liftPoint]; rw [← eq_argIco_add_floor_mul_two_pi_of_exp_eq h]

include hρp in
theorem liftPoint_mem_liftedHalfPlane {sg : ℝ} (p : ↥(pantsTube ρ)) (θ : ℝ) (h : 0 ≤ sg * p.1.1.im) : liftPoint p θ ∈ liftedHalfPlane sg := by
  have := liftPoint_mem_liftedTubeDomain hρp p θ
  exact ⟨⟨h, this.1, this.2.1⟩, trivial, this.2.2.1, this.2.2.2⟩

include hρp in
theorem halfPlanePotential_liftPoint {sg : ℝ} (hsg : sg * sg = 1) (p : ↥(pantsTube ρ)) {θ : ℝ} (h : Circle.exp θ = p.1.2.1)
    (him : 0 ≤ sg * p.1.1.im) :
    halfPlanePotential hρc hρp K sg (liftPoint p θ) = halfPlaneAngleHolonomy hρc hρp K sg ^ ⌊θ / (2 * π)⌋ * potentialAtCanonicalLift hρc hρp K sg p := by
  rw [liftPoint_eq_argIco_add_floor_smul_fullTurnVector p h, halfPlanePotential, liftPotential_add_zsmul_eq_zpow_mul K (starConvex_liftedHalfPlane hsg) (halfPlaneCenter_mem_liftedHalfPlane hsg) _ fullTurnVector (add_int_smul_fullTurnVector_mem_liftedHalfPlane sg)
    (fun k z hz => liftedCovering_add_int_smul_fullTurnVector hρc hρp (liftedHalfPlane_subset_liftedTubeDomain sg) k z hz _) _ (liftPoint_mem_liftedHalfPlane hρp p _ him)]
  rfl

theorem holonomy_eq_of_im_nonneg_in_halfPlane {sg : ℝ} (hsg : sg * sg = 1) {p q : ↥(pantsTube ρ)} (γ : Path p q) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = (γ t).1.2.1) (him : ∀ t, 0 ≤ sg * (γ t).1.1.im) :
    K.toFun γ = (potentialAtCanonicalLift hρc hρp K sg p)⁻¹ * halfPlaneAngleHolonomy hρc hρp K sg ^ angleTurns θ * potentialAtCanonicalLift hρc hρp K sg q := by
  let α := liftPath hρc hρp γ.toContinuousMap θ
  have hα : ∀ t, α t ∈ liftedHalfPlane sg := fun t => liftPoint_mem_liftedHalfPlane hρp _ _ (him t)
  have hγ : ∀ t, γ t = liftedCovering hρc hρp (liftedHalfPlane_subset_liftedTubeDomain sg) ⟨α t, hα t⟩ := fun t =>
    (liftedCovering_liftPoint hρc hρp (liftedHalfPlane_subset_liftedTubeDomain sg) (γ t) (θ t) (hα t) (hθ t)).symm
  rw [toFun_eq_liftPotential_inv_mul_liftPotential K (starConvex_liftedHalfPlane hsg) (halfPlaneCenter_mem_liftedHalfPlane hsg) _ γ α hα hγ]
  have h0 := hθ 0
  have h1 := hθ 1
  have him0 := him 0
  have him1 := him 1
  simp only [Path.source, Path.target] at h0 h1 him0 him1
  have e0 : α 0 = liftPoint p (θ 0) := by simp [α]
  have e1 : α 1 = liftPoint q (θ 1) := by simp [α]
  rw [e0, e1]
  change (halfPlanePotential hρc hρp K sg _)⁻¹ * halfPlanePotential hρc hρp K sg _ = _
  rw [halfPlanePotential_liftPoint hρc hρp K hsg p h0 him0, halfPlanePotential_liftPoint hρc hρp K hsg q h1 him1, angleTurns, zpow_sub]
  group

noncomputable def halfPotentialJump (z : LiftedTubeCoords) : G := halfPlanePotential hρc hρp K 1 z * (halfPlanePotential hρc hρp K (-1) z)⁻¹

theorem halfPotentialJump_eq_of_mem_liftedRealInterval {T : Set ℝ} (hT : Convex ℝ T) (h1 : (1 : ℝ) ∉ T) (h2 : (-1 : ℝ) ∉ T)
    {x y : LiftedTubeCoords} (hx : x ∈ liftedRealInterval T) (hy : y ∈ liftedRealInterval T) : halfPotentialJump hρc hρp K x = halfPotentialJump hρc hρp K y := by
  have hs : ∀ t, segmentMap x y t ∈ liftedRealInterval T := segmentMap_mem_of_convex (convex_liftedRealInterval hT) hx hy
  let γ := pathOfLift (liftedCovering hρc hρp ((liftedRealInterval_subset_liftedHalfPlane h1 h2 1).trans (liftedHalfPlane_subset_liftedTubeDomain 1))) (segmentMap x y) hs
  have e1 := toFun_eq_liftPotential_inv_mul_liftPotential K (starConvex_liftedHalfPlane one_mul_one_eq_one) (halfPlaneCenter_mem_liftedHalfPlane one_mul_one_eq_one) (liftedCovering hρc hρp (liftedHalfPlane_subset_liftedTubeDomain 1)) γ (segmentMap x y)
    (fun t => liftedRealInterval_subset_liftedHalfPlane h1 h2 1 (hs t)) (fun t => rfl)
  have e2 := toFun_eq_liftPotential_inv_mul_liftPotential K (starConvex_liftedHalfPlane neg_one_mul_neg_one_eq_one) (halfPlaneCenter_mem_liftedHalfPlane neg_one_mul_neg_one_eq_one) (liftedCovering hρc hρp (liftedHalfPlane_subset_liftedTubeDomain (-1))) γ (segmentMap x y)
    (fun t => liftedRealInterval_subset_liftedHalfPlane h1 h2 (-1) (hs t)) (fun t => rfl)
  rw [e1, segmentMap_zero, segmentMap_one] at e2
  change (halfPlanePotential hρc hρp K 1 x)⁻¹ * halfPlanePotential hρc hρp K 1 y = (halfPlanePotential hρc hρp K (-1) x)⁻¹ * halfPlanePotential hρc hρp K (-1) y at e2
  have hb : halfPlanePotential hρc hρp K 1 y = halfPlanePotential hρc hρp K 1 x * ((halfPlanePotential hρc hρp K (-1) x)⁻¹ * halfPlanePotential hρc hρp K (-1) y) := by
    rw [← e2]; group
  simp only [halfPotentialJump]; rw [hb]; group

theorem halfPlanePotential_add_fullTurnVector {sg : ℝ} (hsg : sg * sg = 1) {z : LiftedTubeCoords} (hz : z ∈ liftedHalfPlane sg) :
    halfPlanePotential hρc hρp K sg (z + fullTurnVector) = halfPlaneAngleHolonomy hρc hρp K sg * halfPlanePotential hρc hρp K sg z := by
  have := liftPotential_add_zsmul_eq_zpow_mul K (starConvex_liftedHalfPlane hsg) (halfPlaneCenter_mem_liftedHalfPlane hsg) (liftedCovering hρc hρp (liftedHalfPlane_subset_liftedTubeDomain sg)) fullTurnVector (add_int_smul_fullTurnVector_mem_liftedHalfPlane sg)
    (fun k z hz => liftedCovering_add_int_smul_fullTurnVector hρc hρp (liftedHalfPlane_subset_liftedTubeDomain sg) k z hz _) 1 hz
  simp only [Int.cast_one, one_smul, zpow_one] at this
  exact this

theorem halfPlaneAngleHolonomy_neg_one_eq_conj_halfPotentialJump {T : Set ℝ} (hT : Convex ℝ T) (h1 : (1 : ℝ) ∉ T) (h2 : (-1 : ℝ) ∉ T)
    {x : LiftedTubeCoords} (hx : x ∈ liftedRealInterval T) :
    halfPlaneAngleHolonomy hρc hρp K (-1) = (halfPotentialJump hρc hρp K x)⁻¹ * halfPlaneAngleHolonomy hρc hρp K 1 * halfPotentialJump hρc hρp K x := by
  have hx' : x + fullTurnVector ∈ liftedRealInterval T := by simpa using add_int_smul_fullTurnVector_mem_liftedRealInterval T 1 x hx
  have e := halfPotentialJump_eq_of_mem_liftedRealInterval hρc hρp K hT h1 h2 hx' hx
  simp only [halfPotentialJump] at e ⊢
  rw [halfPlanePotential_add_fullTurnVector hρc hρp K one_mul_one_eq_one (liftedRealInterval_subset_liftedHalfPlane h1 h2 1 hx), halfPlanePotential_add_fullTurnVector hρc hρp K neg_one_mul_neg_one_eq_one (liftedRealInterval_subset_liftedHalfPlane h1 h2 (-1) hx)] at e
  calc halfPlaneAngleHolonomy hρc hρp K (-1)
      = (halfPlaneAngleHolonomy hρc hρp K 1 * halfPlanePotential hρc hρp K 1 x * (halfPlaneAngleHolonomy hρc hρp K (-1) * halfPlanePotential hρc hρp K (-1) x)⁻¹)⁻¹ *
          halfPlaneAngleHolonomy hρc hρp K 1 * (halfPlanePotential hρc hρp K 1 x * (halfPlanePotential hρc hρp K (-1) x)⁻¹) := by group
    _ = _ := by rw [e]

end PantsHolonomy
end FourManifoldQuotient
