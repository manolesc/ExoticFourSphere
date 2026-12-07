import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.NeckEnergyDecay
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralDecay
open AnnulusEnergyDecay

theorem setIntegral_nonneg_of_subset {u : RealFourSpace → ℝ} {S T : Set RealFourSpace} (hnn : ∀ x ∈ S, 0 ≤ u x) (hT : MeasurableSet T)
    (hTS : T ⊆ S) : 0 ≤ ∫ y in T, u y :=
  setIntegral_nonneg hT fun x hx => hnn x (hTS hx)

theorem setIntegral_mono_set_of_nonneg {u : RealFourSpace → ℝ} {S T T' : Set RealFourSpace} (hnn : ∀ x ∈ S, 0 ≤ u x) (hi : IntegrableOn u S)
    (hT' : MeasurableSet T') (hTT : T ⊆ T') (hTS : T' ⊆ S) :
    (∫ y in T, u y) ≤ ∫ y in T', u y :=
  setIntegral_mono_set (hi.mono_set hTS)
    ((ae_restrict_iff' hT').2 (ae_of_all _ fun x hx => hnn x (hTS hx))) hTT.eventuallyLE

theorem setIntegral_add_le_of_disjoint {u : RealFourSpace → ℝ} {S A B W : Set RealFourSpace} (hnn : ∀ x ∈ S, 0 ≤ u x) (hi : IntegrableOn u S)
    (hAB : Disjoint A B) (hB : MeasurableSet B) (hW : MeasurableSet W) (hABW : A ∪ B ⊆ W)
    (hWS : W ⊆ S) : (∫ y in A, u y) + (∫ y in B, u y) ≤ ∫ y in W, u y := by
  rw [← setIntegral_union hAB hB (hi.mono_set ((subset_union_left.trans hABW).trans hWS))
    (hi.mono_set ((subset_union_right.trans hABW).trans hWS))]
  exact setIntegral_mono_set_of_nonneg hnn hi hW hABW hWS

theorem setIntegral_annulus_three_le (u : RealFourSpace → ℝ) (z : RealFourSpace) {S : Set RealFourSpace} (hnn : ∀ x ∈ S, 0 ≤ u x)
    (hi : IntegrableOn u S) {p q w m : ℝ} (hpq : p ≤ q) (hqw : q ≤ w) (hwm : w ≤ m)
    (hS : annulus z p m ⊆ S) :
    (∫ y in annulus z p q, u y) + (∫ y in annulus z q w, u y) + (∫ y in annulus z w m, u y) ≤
      ∫ y in annulus z p m, u y := by
  have h1 := setIntegral_add_le_of_disjoint hnn hi (disjoint_annulus z p q w) (isOpen_annulus z q w).measurableSet
    (isOpen_annulus z p w).measurableSet
    (union_subset (annulus_subset_annulus le_rfl hqw) (annulus_subset_annulus hpq le_rfl))
    ((annulus_subset_annulus le_rfl hwm).trans hS)
  have h2 := setIntegral_add_le_of_disjoint hnn hi (disjoint_annulus z p w m) (isOpen_annulus z w m).measurableSet
    (isOpen_annulus z p m).measurableSet
    (union_subset (annulus_subset_annulus le_rfl hwm) (annulus_subset_annulus (hpq.trans hqw) le_rfl)) hS
  linarith

end AnnulusIntegralDecay
end MonopoleEquations
