import MonopoleEquations.QuotientGluingModel.HorizontalDeckCharts
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalTubeLocalCharts
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem relAfterWalls_refl {a : LabeledPiece × ComplexTwoSpace} (h : a.2 ∈ g.pieceDomain a.1) : g.RelAfterWalls a a := Or.inl ⟨h, rfl⟩

theorem relAfterFolds_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) (h : g.FoldGluing a b) :
    g.RelAfterFolds a b := Or.inr ⟨a, b, relAfterWalls_refl ha, h, relAfterWalls_refl hb⟩

theorem mem_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain := by
  have h5 : g.scaledLogNorm p.1 < 1 := hp.2.2.2.2.1
  exact (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).2 (mem_tubeStrip_fifty_of_mem_one hp)

theorem exists_isReflection (hL : 0 < g.depth) (z : ℂ) : ∃ z', g.IsReflection z z' := by
  obtain ⟨s, hs⟩ := exists_areaCoord_eq g hL (-g.areaCoord z.re - g.twists.angularTwist z.im)
  exact ⟨⟨s, z.im⟩, rfl, hs⟩

theorem neg_one_zpow_mul_self (i : ℤ) : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by
  rw [← mul_zpow]; norm_num

theorem exp_pi_mul_intCast_mul_I (i : ℤ) : exp (π * i * I) = (-1) ^ i := by
  rw [show (π : ℂ) * i * I = i * (π * I) by ring, exp_int_mul, exp_pi_mul_I]

theorem inv_conj_mul_exp_neg_eq_zpow_mul (P : ℂ) (B A : ℝ) (i : ℤ) :
    (conj P * exp (-(π * B) * I))⁻¹ =
      (-1) ^ i * exp (-π * (A - B) * I) / conj P * exp (π * (A + i) * I) := by
  have e1 : exp (-π * (A - B) * I) * exp (π * (A + i) * I) = exp (π * B * I) * exp (π * i * I) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e4 : exp (-(π * B) * I) = (exp (π * B * I))⁻¹ := by rw [← exp_neg]; congr 1; ring
  rw [e4, mul_inv, inv_inv,
    show (-1) ^ i * exp (-π * (A - B) * I) / conj P * exp (π * (A + i) * I) =
      (-1) ^ i * (exp (-π * (A - B) * I) * exp (π * (A + i) * I)) / conj P by ring,
    e1, exp_pi_mul_intCast_mul_I,
    show ((-1 : ℂ) ^ i) * (exp (π * B * I) * (-1) ^ i) / conj P =
      exp (π * B * I) * (((-1 : ℂ) ^ i) * (-1) ^ i) / conj P by ring, neg_one_zpow_mul_self]
  ring

theorem localCoordAtOne_exp_neg_conj (w : ℂ) (h : exp w + 1 ≠ 0) : localCoordAtOne (exp (-conj w)) = -conj (localCoordAtOne (exp w)) := by
  have he : conj (exp w) ≠ 0 := by simp [exp_ne_zero]
  have h' : conj (exp w) + 1 ≠ 0 := by
    intro h0; apply h; have := congrArg conj h0; simpa using this
  rw [exp_neg, exp_conj]
  unfold localCoordAtOne
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  have h'' : 1 + conj (exp w) ≠ 0 := by rw [add_comm]; exact h'
  field_simp
  ring

theorem horizontalNegBaseCoord_neg_conj (g : GluingData) (ζ : ℂ) : g.horizontalNegBaseCoord (-conj ζ) = (conj (g.horizontalNegBaseCoord ζ))⁻¹ := by
  unfold GluingData.horizontalNegBaseCoord
  simp only [map_neg, conj_conj, map_div₀, map_sub, map_add, map_mul, map_pow, conj_ofReal,
    map_ofNat, inv_div]
  rw [show (2 * -ζ - (g.expNegDepth : ℂ) ^ 2) = -(2 * ζ + g.expNegDepth ^ 2) by ring,
    show (2 * -ζ + (g.expNegDepth : ℂ) ^ 2) = -(2 * ζ - g.expNegDepth ^ 2) by ring, neg_div_neg_eq]

end MonopoleEquations.HorizontalTubeLocalCharts
