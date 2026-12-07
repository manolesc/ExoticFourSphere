import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped ContDiff
open Set FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.NegInversionSymmetryProperties
open MonopoleEquations.BubbleGluing

lemma isSmoothLocalDiffeomorphAt_comp {f g : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f u) (hg : IsSmoothLocalDiffeomorphAt g (f u)) :
    IsSmoothLocalDiffeomorphAt (g ∘ f) u :=
  (hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f u).comp (hg := hg)

lemma negInversionSymmetry_mem_genericLocus (A : GenericLocusSymmetries) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negInversionSymmetry u ∈ genericLocus :=
  A.mapsTo_genericLocus.1 (A.mapsTo_genericLocus.2.1 (A.mapsTo_genericLocus.2.2 hu))

lemma negInversionSymmetry_negInversionSymmetry (A : GenericLocusSymmetries) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negInversionSymmetry (negInversionSymmetry u) = deckInvolution u := by
  have ha : negationSymmetry u ∈ genericLocus := A.mapsTo_genericLocus.2.2 hu
  have hb : inversionSymmetry (negationSymmetry u) ∈ genericLocus := A.mapsTo_genericLocus.2.1 ha
  have hnb : negationSymmetry (inversionSymmetry (negationSymmetry u)) ∈ genericLocus := A.mapsTo_genericLocus.2.2 hb
  have hiu : inversionSymmetry u ∈ genericLocus := A.mapsTo_genericLocus.2.1 hu
  unfold negInversionSymmetry
  rw [← (A.symmetries_commute _ hb).2.1, ← (A.symmetries_commute _ hnb).1, (A.involutive _ (A.mapsTo_genericLocus.2.1 hnb)).1,
    (A.symmetries_commute _ ha).2.2, (A.involutive _ hu).2.2, ← (A.symmetries_commute _ hiu).1, (A.involutive _ hu).2.1]

lemma negInversionSymmetry_deckInvolution (A : GenericLocusSymmetries) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negInversionSymmetry (deckInvolution u) = deckInvolution (negInversionSymmetry u) := by
  unfold negInversionSymmetry
  rw [← (A.symmetries_commute _ hu).2.1, ← (A.symmetries_commute _ (A.mapsTo_genericLocus.2.2 hu)).1]

lemma isSmoothLocalDiffeomorphAt_negInversionSymmetry (A : GenericLocusSymmetries) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : IsSmoothLocalDiffeomorphAt negInversionSymmetry u := by
  have ha : negationSymmetry u ∈ genericLocus := A.mapsTo_genericLocus.2.2 hu
  have hb : inversionSymmetry (negationSymmetry u) ∈ genericLocus := A.mapsTo_genericLocus.2.1 ha
  show IsSmoothLocalDiffeomorphAt (deckInvolution ∘ inversionSymmetry ∘ negationSymmetry) u
  exact isSmoothLocalDiffeomorphAt_comp (isSmoothLocalDiffeomorphAt_comp (A.isSmoothLocalDiffeomorphAt u hu).2.2 (A.isSmoothLocalDiffeomorphAt _ ha).2.1) (A.isSmoothLocalDiffeomorphAt _ hb).1

lemma secondFibration_negInversionSymmetry (A : GenericLocusSymmetries) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : secondFibration (negInversionSymmetry u) = (secondFibration u)⁻¹ := by
  have ha : negationSymmetry u ∈ genericLocus := A.mapsTo_genericLocus.2.2 hu
  have hb : inversionSymmetry (negationSymmetry u) ∈ genericLocus := A.mapsTo_genericLocus.2.1 ha
  unfold negInversionSymmetry
  rw [(A.secondFibration_ne_zero_and_invariant _ hb).2.1, (A.secondFibration_ne_zero_and_invariant _ ha).2.2.1, (A.secondFibration_ne_zero_and_invariant u hu).2.2.2]

lemma verticalTubeEqRescaledChart_of_basicCutoffProperties (B : BasicCutoffProperties) : VerticalTubeEqRescaledChart := by
  intro k hc hc' p hp
  have hL : 0 < k.interpolatedNorm p.2 := B.interpolatedNorm_pos k p.2 hc hc' hp
  have hr0 : 0 < Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) :=
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hL)
  have hrc : ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hx : p.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) *
      ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) = p.1 := div_mul_cancel₀ _ hrc
  refine ⟨?_, ?_⟩
  · show verticalTubeChart k p = k.verticalTube (p.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ), p.2)
    unfold verticalTubeChart Parameters.verticalTube
    dsimp only
    rw [hx]
  · show p ∈ verticalTubeDomain k ↔ (p.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ), p.2) ∈ TubeFace.chartDomain .vertical
    have hn : ‖p.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ)‖ =
        ‖p.1‖ / (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2)) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have he : Real.exp tubeRadialLength * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2)) =
        tubeRadius k * Real.sqrt (k.interpolatedNorm p.2) := by
      rw [tubeRadius, ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    simp only [verticalTubeDomain, TubeFace.chartDomain, TubeFace.thirdPuncture, mem_ofPred_eq, hn, div_ne_zero_iff, ne_eq, hrc,
      not_false_eq_true, and_true, div_lt_iff₀ hr0, he]

end MonopoleEquations.NegInversionSymmetryProperties

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.NegInversionSymmetryProperties

theorem isOrderFourSymmetry_negInversionSymmetry [Fact GenericLocusSymmetries] : IsOrderFourSymmetry where
  mapsTo := fun _ hu => negInversionSymmetry_mem_genericLocus Fact.out hu
  sq_eq_deckInvolution := fun _ hu => ⟨negInversionSymmetry_negInversionSymmetry Fact.out hu, negInversionSymmetry_deckInvolution Fact.out hu, ((Fact.out : GenericLocusSymmetries).involutive _ hu).1⟩
  isSmoothLocalDiffeomorphAt := fun _ hu => isSmoothLocalDiffeomorphAt_negInversionSymmetry Fact.out hu
  fst_apply := fun u => ⟨by simp [negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry], rfl⟩
  secondFibration_eq_inv := fun _ hu => secondFibration_negInversionSymmetry Fact.out hu

instance instFactIsOrderFourSymmetry [Fact GenericLocusSymmetries] : Fact IsOrderFourSymmetry := ⟨isOrderFourSymmetry_negInversionSymmetry⟩

theorem verticalTubeEqRescaledChart [Fact BasicCutoffProperties] : VerticalTubeEqRescaledChart := verticalTubeEqRescaledChart_of_basicCutoffProperties Fact.out

instance instFactVerticalTubeEqRescaledChart [Fact BasicCutoffProperties] : Fact VerticalTubeEqRescaledChart := ⟨verticalTubeEqRescaledChart⟩

end MonopoleEquations.BubbleGluing
