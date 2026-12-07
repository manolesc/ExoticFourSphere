import FourManifoldQuotient.RankSumHomology.PuncturedNeighbourhoodRetraction

open scoped Manifold ContDiff Topology ContinuousMap
open Set Metric Function

namespace FourManifoldQuotient
namespace RotationInvariantAlternatingRankSum

noncomputable def puncturedSndZeroNbhdHomotopyEquiv : ↥puncturedSndZeroNbhd ≃ₕ ↥puncturedPlane × Circle where
  toFun := ⟨fun u => (⟨u.1.1, Set.mem_compl_singleton_iff.2 u.2.1.1⟩, phase u.1.2 u.2.2),
    Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (Continuous.subtype_mk
      (Continuous.div (by fun_prop) (by fun_prop) fun u => by
        exact_mod_cast norm_ne_zero_iff.2 u.2.2) _)⟩
  invFun := ⟨fun zw => ⟨(zw.1.1, (zw.2 : ℂ) * ((retractRadius zw.1.1 : ℝ) : ℂ)),
    ⟨Set.mem_compl_singleton_iff.1 zw.1.2, by
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (retractRadius_pos _), retractRadius_mul_one_add_norm]; norm_num⟩,
    mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (retractRadius_pos _).ne')⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  left_inv := ⟨{
    toFun := fun q => ⟨(q.2.1.1, ((((1 - (q.1 : ℝ)) * retractRadius q.2.1.1 + (q.1 : ℝ) * ‖q.2.1.2‖ : ℝ)) : ℂ)
      * (q.2.1.2 / ((‖q.2.1.2‖ : ℝ) : ℂ))),
      mk_interpolatedRadius_mem_puncturedSndZeroNbhd q.2.2.1.1 q.2.2.2 q.2.2.1.2 q.1.2.1 q.1.2.2⟩
    continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun q => by
        exact_mod_cast norm_ne_zero_iff.2 q.2.2.2))) _
    map_zero_left := fun u => Subtype.ext (Prod.ext rfl (by simp [coe_phase]; ring))
    map_one_left := fun u => Subtype.ext (Prod.ext rfl (by
      have : ((‖u.1.2‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 u.2.2
      simp; field_simp)) }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (↥puncturedPlane × Circle)) using 1
    ext1 ⟨z, w⟩
    refine Prod.ext rfl (Circle.ext ?_)
    show ((w : ℂ) * ((retractRadius z.1 : ℝ) : ℂ)) / ((‖(w : ℂ) * ((retractRadius z.1 : ℝ) : ℂ)‖ : ℝ) : ℂ) = w
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (retractRadius_pos _)]
    have : ((retractRadius z.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (retractRadius_pos _).ne'
    field_simp

end RotationInvariantAlternatingRankSum

theorem genericLocusAlternatingRankSumTwo_holds [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] : GenericLocusAlternatingRankSumTwo := by
  have hB := (Fact.out : AlternatingRankSumBasicProperties)
  have hC0 : HasAlternatingRankSum ↥RotationInvariantAlternatingRankSum.puncturedPlane 0 := by
    have := (Fact.out : AlternatingRankSumPuncturedPlaneAndArrangement).1 {0}
    rw [Finset.coe_singleton, Finset.card_singleton] at this
    simpa using this
  have hM0 : HasAlternatingRankSum ↥RotationInvariantAlternatingRankSum.genericLocusSndNeZero 2 :=
    RotationInvariantAlternatingRankSum.hasAlternatingRankSum_of_homeomorph RotationInvariantAlternatingRankSum.homeomorphArrangementComplement.symm (Fact.out : AlternatingRankSumPuncturedPlaneAndArrangement).2
  have hU : HasAlternatingRankSum ↥RotationInvariantAlternatingRankSum.sndZeroNbhd 0 := hB.2.2.2.1 _ _ 0 RotationInvariantAlternatingRankSum.sndZeroNbhdHomotopyEquiv.symm hC0
  have hU' : HasAlternatingRankSum ↥RotationInvariantAlternatingRankSum.puncturedSndZeroNbhd 0 := hB.2.2.2.1 _ _ 0 RotationInvariantAlternatingRankSum.puncturedSndZeroNbhdHomotopyEquiv.symm
    ((Fact.out : AlternatingRankSumProdCircleZero) ↥RotationInvariantAlternatingRankSum.puncturedPlane (Or.inl (RotationInvariantAlternatingRankSum.hasFiniteHomology_of_hasAlternatingRankSum hC0))).1
  have := ((Fact.out : AlternatingRankSumOpenUnionFormula) ComplexTwoSpace RotationInvariantAlternatingRankSum.genericLocusSndNeZero RotationInvariantAlternatingRankSum.sndZeroNbhd RotationInvariantAlternatingRankSum.isOpen_genericLocusSndNeZero RotationInvariantAlternatingRankSum.isOpen_sndZeroNbhd).1
    2 0 0 hM0 hU (RotationInvariantAlternatingRankSum.hasAlternatingRankSum_congr_set RotationInvariantAlternatingRankSum.genericLocusSndNeZero_inter_sndZeroNbhd.symm hU')
  exact RotationInvariantAlternatingRankSum.hasAlternatingRankSum_congr_set RotationInvariantAlternatingRankSum.genericLocusSndNeZero_union_sndZeroNbhd (by simpa using this)

instance instFactGenericLocusAlternatingRankSumTwo
    [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] : Fact GenericLocusAlternatingRankSumTwo := ⟨genericLocusAlternatingRankSumTwo_holds⟩

end FourManifoldQuotient
