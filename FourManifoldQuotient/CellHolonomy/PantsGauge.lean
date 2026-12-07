import FourManifoldQuotient.CellHolonomy.HalfPlanePotential

open Set unitInterval Classical Real

namespace FourManifoldQuotient
namespace PantsHolonomy

variable {G : Type} [Group G] {ρ : ℂ → ℝ} (hρc : ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1})
  (hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w) (K : Holonomy ↥(pantsTube ρ) G)

noncomputable def leftBasePoint : LiftedTubeCoords := (-2, 0, 1 / 2)
noncomputable def centerBasePoint : LiftedTubeCoords := (0, 0, 1 / 2)
noncomputable def rightBasePoint : LiftedTubeCoords := (2, 0, 1 / 2)

theorem leftBasePoint_mem_liftedRealInterval : leftBasePoint ∈ liftedRealInterval (Iio (-1)) := ⟨⟨by simp [leftBasePoint], by norm_num [leftBasePoint]⟩, trivial, by norm_num [leftBasePoint]⟩
theorem centerBasePoint_mem_liftedRealInterval : centerBasePoint ∈ liftedRealInterval (Ioo (-1) 1) :=
  ⟨⟨by simp [centerBasePoint], by norm_num [centerBasePoint], by norm_num [centerBasePoint]⟩, trivial, by norm_num [centerBasePoint]⟩
theorem rightBasePoint_mem_liftedRealInterval : rightBasePoint ∈ liftedRealInterval (Ioi 1) := ⟨⟨by simp [rightBasePoint], by norm_num [rightBasePoint]⟩, trivial, by norm_num [rightBasePoint]⟩

noncomputable def leftJump : G := halfPotentialJump hρc hρp K leftBasePoint
noncomputable def centerJump : G := halfPotentialJump hρc hρp K centerBasePoint
noncomputable def rightJump : G := halfPotentialJump hρc hρp K rightBasePoint
noncomputable def loopAroundNegOne : G := leftJump hρc hρp K * (centerJump hρc hρp K)⁻¹
noncomputable def loopAroundOne : G := centerJump hρc hρp K * (rightJump hρc hρp K)⁻¹
noncomputable def meridianHolonomy : G := halfPlaneAngleHolonomy hρc hρp K 1
noncomputable def pantsGauge (p : ↥(pantsTube ρ)) : G :=
  if 0 ≤ p.1.1.im then potentialAtCanonicalLift hρc hρp K 1 p else centerJump hρc hρp K * potentialAtCanonicalLift hρc hρp K (-1) p

theorem halfPlaneAngleHolonomy_neg_one_eq_conj_leftJump : halfPlaneAngleHolonomy hρc hρp K (-1) = (leftJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * leftJump hρc hρp K :=
  halfPlaneAngleHolonomy_neg_one_eq_conj_halfPotentialJump hρc hρp K (convex_Iio _) (by norm_num) (by norm_num) leftBasePoint_mem_liftedRealInterval
theorem halfPlaneAngleHolonomy_neg_one_eq_conj_centerJump : halfPlaneAngleHolonomy hρc hρp K (-1) = (centerJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * centerJump hρc hρp K :=
  halfPlaneAngleHolonomy_neg_one_eq_conj_halfPotentialJump hρc hρp K (convex_Ioo _ _) (by norm_num) (by norm_num) centerBasePoint_mem_liftedRealInterval
theorem halfPlaneAngleHolonomy_neg_one_eq_conj : halfPlaneAngleHolonomy hρc hρp K (-1) = (rightJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * rightJump hρc hρp K :=
  halfPlaneAngleHolonomy_neg_one_eq_conj_halfPotentialJump hρc hρp K (convex_Ioi _) (by norm_num) (by norm_num) rightBasePoint_mem_liftedRealInterval

theorem commute_meridianHolonomy_loopAroundNegOne : Commute (meridianHolonomy hρc hρp K) (loopAroundNegOne hρc hρp K) := by
  have h := (halfPlaneAngleHolonomy_neg_one_eq_conj_leftJump hρc hρp K).symm.trans (halfPlaneAngleHolonomy_neg_one_eq_conj_centerJump hρc hρp K)
  show _ * (_ * _) = (_ * _) * _
  calc meridianHolonomy hρc hρp K * (leftJump hρc hρp K * (centerJump hρc hρp K)⁻¹)
      = leftJump hρc hρp K * ((leftJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * leftJump hρc hρp K) * (centerJump hρc hρp K)⁻¹ := by
        group
    _ = leftJump hρc hρp K * ((centerJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * centerJump hρc hρp K) * (centerJump hρc hρp K)⁻¹ := by
        rw [h]
    _ = _ := by group

theorem commute_meridianHolonomy_loopAroundOne : Commute (meridianHolonomy hρc hρp K) (loopAroundOne hρc hρp K) := by
  have h := (halfPlaneAngleHolonomy_neg_one_eq_conj_centerJump hρc hρp K).symm.trans (halfPlaneAngleHolonomy_neg_one_eq_conj hρc hρp K)
  show _ * (_ * _) = (_ * _) * _
  calc meridianHolonomy hρc hρp K * (centerJump hρc hρp K * (rightJump hρc hρp K)⁻¹)
      = centerJump hρc hρp K * ((centerJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * centerJump hρc hρp K) * (rightJump hρc hρp K)⁻¹ := by
        group
    _ = centerJump hρc hρp K * ((rightJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K * rightJump hρc hρp K) * (rightJump hρc hρp K)⁻¹ := by
        rw [h]
    _ = _ := by group

theorem commute_lowerIntervalCorrection {α β μ : G} (ha : Commute μ α) (hb : Commute μ β) (w : ℂ) :
    Commute μ (lowerIntervalCorrection α β w) := by
  unfold lowerIntervalCorrection; split_ifs
  · exact Commute.one_right _
  · exact ha.inv_right
  · exact Commute.one_right _
  · exact hb

theorem halfPotentialJump_liftPoint_of_im_eq_zero (p : ↥(pantsTube ρ)) (hp : p.1.1.im = 0) :
    halfPotentialJump hρc hρp K (liftPoint p (argIco p.1.2.1)) =
      (lowerIntervalCorrection (loopAroundNegOne hρc hρp K) (loopAroundOne hρc hρp K) p.1.1)⁻¹ * centerJump hρc hρp K := by
  obtain ⟨h1, h2, -, -⟩ := p.2
  have hl := liftPoint_mem_liftedTubeDomain hρp p (argIco p.1.2.1)
  have hne : ∀ x : ℝ, p.1.1.re = x → p.1.1 = x := fun x hx => Complex.ext (by simpa using hx)
    (by simpa using hp)
  unfold lowerIntervalCorrection
  rw [if_neg (by rw [hp]; exact lt_irrefl 0)]
  split_ifs with ha hb
  · rw [halfPotentialJump_eq_of_mem_liftedRealInterval hρc hρp K (convex_Iio _) (by norm_num) (by norm_num)
      (⟨⟨hp, ha⟩, trivial, hl.2.2.1, hl.2.2.2⟩ : liftPoint p (argIco p.1.2.1) ∈ liftedRealInterval (Iio (-1))) leftBasePoint_mem_liftedRealInterval]
    simp [loopAroundNegOne, leftJump]
  · have ha' : -1 < p.1.1.re := lt_of_le_of_ne (not_lt.1 ha) fun h => h2 (by
      rw [hne (-1) h.symm]; simp)
    rw [halfPotentialJump_eq_of_mem_liftedRealInterval hρc hρp K (convex_Ioo _ _) (by norm_num) (by norm_num)
      (⟨⟨hp, ha', hb⟩, trivial, hl.2.2.1, hl.2.2.2⟩ : liftPoint p (argIco p.1.2.1) ∈ liftedRealInterval (Ioo (-1) 1)) centerBasePoint_mem_liftedRealInterval]
    simp [centerJump]
  · have hb' : 1 < p.1.1.re := lt_of_le_of_ne (not_lt.1 hb) fun h => h1 (by
      rw [hne 1 h.symm]; simp)
    rw [halfPotentialJump_eq_of_mem_liftedRealInterval hρc hρp K (convex_Ioi _) (by norm_num) (by norm_num)
      (⟨⟨hp, hb'⟩, trivial, hl.2.2.1, hl.2.2.2⟩ : liftPoint p (argIco p.1.2.1) ∈ liftedRealInterval (Ioi 1)) rightBasePoint_mem_liftedRealInterval]
    simp [loopAroundOne, rightJump]

theorem pantsGauge_eq_of_im_nonneg (p : ↥(pantsTube ρ)) (h : 0 ≤ p.1.1.im) : pantsGauge hρc hρp K p = potentialAtCanonicalLift hρc hρp K 1 p := by
  simp [pantsGauge, h]

theorem pantsGauge_eq_of_im_nonpos (p : ↥(pantsTube ρ)) (h : p.1.1.im ≤ 0) :
    pantsGauge hρc hρp K p = (lowerIntervalCorrection (loopAroundNegOne hρc hρp K) (loopAroundOne hρc hρp K) p.1.1)⁻¹ * centerJump hρc hρp K *
      potentialAtCanonicalLift hρc hρp K (-1) p := by
  rcases h.lt_or_eq with h | h
  · simp [pantsGauge, not_le.2 h, lowerIntervalCorrection, h]
  · rw [pantsGauge_eq_of_im_nonneg hρc hρp K p h.ge, ← halfPotentialJump_liftPoint_of_im_eq_zero hρc hρp K p h]
    simp [halfPotentialJump, potentialAtCanonicalLift]

theorem inv_mul_mul_zpow (a b : G) (t : ℤ) : (a⁻¹ * b * a) ^ t = a⁻¹ * b ^ t * a := by
  simpa using (conj_zpow (a := a⁻¹) (b := b) (i := t))

theorem toFun_gaugeTransform_pantsGauge_of_im_nonneg {p q : ↥(pantsTube ρ)} (γ : Path p q) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = (γ t).1.2.1) (him : ∀ t, 0 ≤ (γ t).1.1.im) :
    (K.gaugeTransform (pantsGauge hρc hρp K)).toFun γ = meridianHolonomy hρc hρp K ^ angleTurns θ := by
  have h0 := him 0
  have h1 := him 1
  simp only [Path.source, Path.target] at h0 h1
  show pantsGauge hρc hρp K p * K.toFun γ * (pantsGauge hρc hρp K q)⁻¹ = _
  rw [pantsGauge_eq_of_im_nonneg hρc hρp K p h0, pantsGauge_eq_of_im_nonneg hρc hρp K q h1,
    holonomy_eq_of_im_nonneg_in_halfPlane hρc hρp K one_mul_one_eq_one γ θ hθ (fun t => by rw [one_mul]; exact him t)]
  simp only [meridianHolonomy]; group

theorem toFun_gaugeTransform_pantsGauge_of_im_nonpos {p q : ↥(pantsTube ρ)} (γ : Path p q) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = (γ t).1.2.1) (him : ∀ t, (γ t).1.1.im ≤ 0) :
    (K.gaugeTransform (pantsGauge hρc hρp K)).toFun γ = (lowerIntervalCorrection (loopAroundNegOne hρc hρp K) (loopAroundOne hρc hρp K) p.1.1)⁻¹ *
      lowerIntervalCorrection (loopAroundNegOne hρc hρp K) (loopAroundOne hρc hρp K) q.1.1 * meridianHolonomy hρc hρp K ^ angleTurns θ := by
  have h0 := him 0
  have h1 := him 1
  simp only [Path.source, Path.target] at h0 h1
  show pantsGauge hρc hρp K p * K.toFun γ * (pantsGauge hρc hρp K q)⁻¹ = _
  rw [pantsGauge_eq_of_im_nonpos hρc hρp K p h0, pantsGauge_eq_of_im_nonpos hρc hρp K q h1,
    holonomy_eq_of_im_nonneg_in_halfPlane hρc hρp K neg_one_mul_neg_one_eq_one γ θ hθ (fun t => by nlinarith [him t]), halfPlaneAngleHolonomy_neg_one_eq_conj_centerJump, inv_mul_mul_zpow]
  have hc := (commute_lowerIntervalCorrection (commute_meridianHolonomy_loopAroundNegOne hρc hρp K) (commute_meridianHolonomy_loopAroundOne hρc hρp K) q.1.1).zpow_left (angleTurns θ)
  set D := lowerIntervalCorrection (loopAroundNegOne hρc hρp K) (loopAroundOne hρc hρp K)
  calc (D p.1.1)⁻¹ * centerJump hρc hρp K * potentialAtCanonicalLift hρc hρp K (-1) p *
        ((potentialAtCanonicalLift hρc hρp K (-1) p)⁻¹ * ((centerJump hρc hρp K)⁻¹ * meridianHolonomy hρc hρp K ^ angleTurns θ * centerJump hρc hρp K) *
          potentialAtCanonicalLift hρc hρp K (-1) q) * ((D q.1.1)⁻¹ * centerJump hρc hρp K * potentialAtCanonicalLift hρc hρp K (-1) q)⁻¹
      = (D p.1.1)⁻¹ * (meridianHolonomy hρc hρp K ^ angleTurns θ * D q.1.1) := by group
    _ = (D p.1.1)⁻¹ * (D q.1.1 * meridianHolonomy hρc hρp K ^ angleTurns θ) := by rw [hc.eq]
    _ = _ := by group

end PantsHolonomy
end FourManifoldQuotient
