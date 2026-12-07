import MonopoleEquations.BubbleTreeModels.SimilarityTransformations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeAutomorphismFiniteness
variable {r s : ℕ}

def RelatedBySimilarityGauge (a b : TwoChartConnection r s) (Z ι' : GaugeAmbientAlgebra r s) (w : SimilarityData) (u : RealFourSpace → GaugeAmbientAlgebra r s) : Prop :=
  IsSimilarity w ∧ IsSmoothUnitaryOn u univ ∧ (∀ y, a.potential y = gaugeTransform Frame.flat u (similarityPullback b.potential w) y) ∧
  ∀ Y θ, ‖θ‖ = 1 → a.transportFromInfinity Y θ * Z = u Y * b.transportFromInfinity (similarityMap w Y) (leftRightMulCLM w.2.2 1 θ) * star ι'

variable [Fact LeftRightMulIsDoubleCover]

theorem gauge_unique_of_relatedBySimilarityGauge {a b : TwoChartConnection r s} {Z ι' : GaugeAmbientAlgebra r s} {w : SimilarityData} {u u' : RealFourSpace → GaugeAmbientAlgebra r s}
    (hbi : ∀ Y θ, ‖θ‖ = 1 → b.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s)) (hι : ι' ∈ unitary (GaugeAmbientAlgebra r s))
    (h1 : RelatedBySimilarityGauge a b Z ι' w u) (h2 : RelatedBySimilarityGauge a b Z ι' w u') : u = u' := by
  funext Y
  have hθ : ‖(EuclideanSpace.single 0 1 : RealFourSpace)‖ = 1 := by simp
  have e1 := h1.2.2.2 Y _ hθ
  have e2 := h2.2.2.2 Y _ hθ
  have hB := hbi (similarityMap w Y) _ ((norm_leftRightMulCLM_one_apply h1.1.2 _).trans hθ)
  have h3 := congrArg (· * ι') (e1.symm.trans e2)
  simp only [mul_assoc, Unitary.star_mul_self_of_mem hι, mul_one] at h3
  have h4 := congrArg (· * star (b.transportFromInfinity (similarityMap w Y) (leftRightMulCLM w.2.2 1 (EuclideanSpace.single 0 1)))) h3
  simpa only [mul_assoc, Unitary.mul_star_self_of_mem hB, mul_one] using h4

theorem potential_eq_gaugeTransform_pullbackPotential_inv_mul [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] {a b : TwoChartConnection r s} (hb : ContDiff ℝ ∞ b.potential) {w0 w : SimilarityData}
    {u0 u : RealFourSpace → GaugeAmbientAlgebra r s} (hw0 : IsSimilarity w0) (hu0 : IsSmoothUnitaryOn u0 univ) (hu : IsSmoothUnitaryOn u univ)
    (h0 : ∀ y, a.potential y = gaugeTransform Frame.flat u0 (similarityPullback b.potential w0) y)
    (h1 : ∀ y, a.potential y = gaugeTransform Frame.flat u (similarityPullback b.potential w) y) :
    ∀ y, a.potential y = gaugeTransform Frame.flat (fun y => u y * star (u0 (similarityMap (mul (inv w0) w) y)))
      (similarityPullback a.potential (mul (inv w0) w)) y := by
  set w'' := mul (inv w0) w with hw''
  have ha : a.potential = gaugeTransform Frame.flat u0 (similarityPullback b.potential w0) := funext h0
  have hu0' : ContDiff ℝ ∞ u0 := contDiffOn_univ.1 hu0.contDiffOn
  have key : gaugeTransform Frame.flat (fun y => u y * star (u0 (similarityMap w'' y))) (similarityPullback a.potential w'') =
      gaugeTransform Frame.flat u (similarityPullback b.potential w) := by
    have hgg := gaugeTransform_gaugeTransform (contDiff_pullbackPotential hb w) (isSmoothUnitaryOn_comp_similarityMap hu0 w'') (isSmoothUnitaryOn_mul_star hu (isSmoothUnitaryOn_comp_similarityMap hu0 w''))
    simp only [Function.comp_apply] at hgg
    rw [ha, pullbackPotential_gaugeTransform (contDiff_pullbackPotential hb w0) hu0' w'', pullbackPotential_pullbackPotential, hw'', similarityMul_inv_cancel_left hw0, ← hw'', hgg]
    congr 1
    funext x
    simp only [Function.comp_apply, mul_assoc, Unitary.star_mul_self_of_mem (hu0.mem_unitary _ (mem_univ _)),
      mul_one]
  intro y; rw [key]; exact h1 y

theorem transportFromInfinity_zero_eq_gauge_mul {a b : TwoChartConnection r s} {Z ι' : GaugeAmbientAlgebra r s} (hZ : Z ∈ unitary (GaugeAmbientAlgebra r s)) {w0 w : SimilarityData}
    {u0 u : RealFourSpace → GaugeAmbientAlgebra r s} (hw0 : IsSimilarity w0) (hw : IsSimilarity w) (hu0 : IsSmoothUnitaryOn u0 univ)
    (i0 : ∀ Y θ, ‖θ‖ = 1 → a.transportFromInfinity Y θ * Z = u0 Y * b.transportFromInfinity (similarityMap w0 Y) (leftRightMulCLM w0.2.2 1 θ) * star ι')
    (i1 : ∀ Y θ, ‖θ‖ = 1 → a.transportFromInfinity Y θ * Z = u Y * b.transportFromInfinity (similarityMap w Y) (leftRightMulCLM w.2.2 1 θ) * star ι') :
    ∀ θ, ‖θ‖ = 1 → a.transportFromInfinity 0 θ = (u 0 * star (u0 (similarityMap (mul (inv w0) w) 0))) *
      a.transportFromInfinity (mul (inv w0) w).1 (leftRightMulCLM (mul (inv w0) w).2.2 1 θ) := by
  intro θ hθ
  set w'' := mul (inv w0) w with hw''
  have hg'' : IsSimilarity w'' := isSimilarity_mul (isSimilarity_inv hw0) hw
  have hY1 : similarityMap w'' 0 = w''.1 := by simp [similarityMap]
  have hθ1 : ‖leftRightMulCLM w''.2.2 1 θ‖ = 1 := (norm_leftRightMulCLM_one_apply hg''.2 θ).trans hθ
  have e0 := i0 w''.1 _ hθ1
  have hS : similarityMap w0 w''.1 = similarityMap w 0 := by
    rw [← hY1, ← similarityMap_mul, hw'', similarityMul_inv_cancel_left hw0]
  have hR : leftRightMulCLM w0.2.2 1 (leftRightMulCLM w''.2.2 1 θ) = leftRightMulCLM w.2.2 1 θ := by
    rw [leftRightMulCLM_one_comp_apply, show w0.2.2 * w''.2.2 = w.2.2 from congrArg (fun q : SimilarityData => q.2.2) (similarityMul_inv_cancel_left hw0 w)]
  rw [hS, hR] at e0
  rw [hY1]
  have hU0 := hu0.mem_unitary w''.1 (mem_univ _)
  have k1 : b.transportFromInfinity (similarityMap w 0) (leftRightMulCLM w.2.2 1 θ) * star ι' =
      star (u0 w''.1) * a.transportFromInfinity w''.1 (leftRightMulCLM w''.2.2 1 θ) * Z := by
    rw [mul_assoc (star (u0 w''.1)), e0]
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem hU0, one_mul]
  have k2 : a.transportFromInfinity 0 θ * Z = (u 0 * star (u0 w''.1) * a.transportFromInfinity w''.1 (leftRightMulCLM w''.2.2 1 θ)) * Z := by
    rw [i1 0 θ hθ, mul_assoc (u 0), k1]; simp only [mul_assoc]
  calc a.transportFromInfinity 0 θ = a.transportFromInfinity 0 θ * Z * star Z := by
        rw [mul_assoc, Unitary.mul_star_self_of_mem hZ, mul_one]
    _ = _ := by rw [k2, mul_assoc _ Z, Unitary.mul_star_self_of_mem hZ, mul_one]

theorem finite_setOf_relatedBySimilarityGauge_of_energy_pos [Fact SimilaritySymmetriesFinite] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] {a b : TwoChartConnection r s} (ha : a.IsSmoothAntiSelfDual)
    (hm : 0 < a.energy) (hb : b.IsSmoothAntiSelfDual) {Z ι' : GaugeAmbientAlgebra r s} (hZ : Z ∈ unitary (GaugeAmbientAlgebra r s))
    (hι : ι' ∈ unitary (GaugeAmbientAlgebra r s)) (hbi : ∀ Y θ, ‖θ‖ = 1 → b.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s)) :
    {p : SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s) | RelatedBySimilarityGauge a b Z ι' p.1 p.2}.Finite := by
  by_cases hne : ∃ p : SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s), RelatedBySimilarityGauge a b Z ι' p.1 p.2
  swap
  · push_neg at hne
    have : {p : SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s) | RelatedBySimilarityGauge a b Z ι' p.1 p.2} = ∅ := by
      ext p; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact hne p
    rw [this]; exact finite_empty
  obtain ⟨⟨w0, u0⟩, h0⟩ := hne
  have hF := (Fact.out : SimilaritySymmetriesFinite) r s a ha hm
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply (hF.image (mul w0)).subset
    rintro _ ⟨⟨w, u⟩, h1, rfl⟩
    have hg := isSimilarity_mul (isSimilarity_inv h0.1) h1.1
    refine ⟨mul (inv w0) w, ⟨hg.1, hg.2, fun y => u y * star (u0 (similarityMap (mul (inv w0) w) y)),
      isSmoothUnitaryOn_mul_star h1.2.1 (isSmoothUnitaryOn_comp_similarityMap h0.2.1 _), ?_, ?_⟩, similarityMul_inv_cancel_left h0.1 w⟩
    · exact potential_eq_gaugeTransform_pullbackPotential_inv_mul hb.contDiff_potential h0.1 h0.2.1 h1.2.1 h0.2.2.1 h1.2.2.1
    · exact transportFromInfinity_zero_eq_gauge_mul hZ h0.1 h1.1 h0.2.1 h0.2.2.2 h1.2.2.2
  · rintro ⟨w, u⟩ h1 ⟨w', u'⟩ h2 hw
    simp only at hw
    subst hw
    exact Prod.ext rfl (gauge_unique_of_relatedBySimilarityGauge hbi hι h1 h2)

theorem eq_of_similarityMap_eq_of_ne [Fact ConstantCurvatureModels] {w w' : SimilarityData} (hw : IsSimilarity w) (hw' : IsSimilarity w') {p1 p2 : RealFourSpace}
    (hp : p1 ≠ p2) (e1 : similarityMap w p1 = similarityMap w' p1) (e2 : similarityMap w p2 = similarityMap w' p2) : w = w' := by
  have hd : p1 - p2 ≠ 0 := sub_ne_zero.2 hp
  have key : w.2.1 • leftRightMulCLM w.2.2 1 (p1 - p2) = w'.2.1 • leftRightMulCLM w'.2.2 1 (p1 - p2) := by
    have h1' : ∀ v : SimilarityData, similarityMap v p1 - similarityMap v p2 = v.2.1 • leftRightMulCLM v.2.2 1 (p1 - p2) := by
      intro v; simp only [similarityMap, map_sub, smul_sub]; abel
    rw [← h1', ← h1', e1, e2]
  have hl : w.2.1 = w'.2.1 := by
    have := congrArg norm key
    rw [norm_smul, norm_smul, norm_leftRightMulCLM_one_apply hw.2, norm_leftRightMulCLM_one_apply hw'.2, Real.norm_of_nonneg hw.1.le,
      Real.norm_of_nonneg hw'.1.le] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hd) this
  rw [hl] at key
  have key2 := smul_right_injective RealFourSpace hw'.1.ne' key
  have MF := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion
  have hq := congrArg toQuaternion key2
  rw [MF.2.2.2.1, MF.2.2.2.1, star_one, mul_one, mul_one] at hq
  have hq0 : toQuaternion (p1 - p2) ≠ 0 := by
    rw [← norm_ne_zero_iff, MF.2.2.1]; exact norm_ne_zero_iff.2 hd
  have hh : w.2.2 = w'.2.2 := mul_right_cancel₀ hq0 hq
  have hc : w.1 = w'.1 := by
    have := e1
    simp only [similarityMap, hl, hh] at this
    exact add_right_cancel this
  exact Prod.ext hc (Prod.ext hl hh)

theorem subsingleton_setOf_relatedBySimilarityGauge_mapsTo [Fact ConstantCurvatureModels] {a b : TwoChartConnection r s} {Z ι' : GaugeAmbientAlgebra r s} (hι : ι' ∈ unitary (GaugeAmbientAlgebra r s))
    (hbi : ∀ Y θ, ‖θ‖ = 1 → b.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s)) {p1 p2 q1 q2 : RealFourSpace} (hp : p1 ≠ p2) :
    {p : SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s) | RelatedBySimilarityGauge a b Z ι' p.1 p.2 ∧ similarityMap p.1 p1 = q1 ∧ similarityMap p.1 p2 = q2}.Subsingleton := by
  rintro ⟨w, u⟩ ⟨h1, e1, e2⟩ ⟨w', u'⟩ ⟨h1', e1', e2'⟩
  have hw : w = w' := eq_of_similarityMap_eq_of_ne h1.1 h1'.1 hp (e1.trans e1'.symm) (e2.trans e2'.symm)
  subst hw
  exact Prod.ext rfl (gauge_unique_of_relatedBySimilarityGauge hbi hι h1 h1')

end TreeAutomorphismFiniteness
end MonopoleEquations
