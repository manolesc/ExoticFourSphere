import MonopoleEquations.BubbleTreeModels.SectionCoordsSmoothness
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SectionCoordsDistControl

variable {A : Type} [PseudoMetricSpace A] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U K : Set RealFourSpace} {e : ℝ → Frame}

theorem isBoundedAndNormSubLeMulDist_frame (hU : IsOpen U) (hE : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) ((univ : Set ℝ) ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (e t y).IsInvertible) (hK : IsCompact K) (hKU : K ⊆ U) {S : Set A} {τ : A → ℝ}
    {C R t₀ : ℝ} (hτ : ∀ x ∈ S, ∀ x' ∈ S, |τ x - τ x'| ≤ C * dist x x') (hR : ∀ x ∈ S, |τ x - t₀| ≤ R) :
    (∀ i, IsBoundedAndNormSubLeMulDist S K (fun x y => (e (τ x)).basisVector i y)) ∧ (∀ i, IsBoundedAndNormSubLeMulDist S K (fun x y => (e (τ x)).selfDualConnectionForm y i)) ∧
      IsBoundedAndNormSubLeMulDist S K (fun x y => (e (τ x)).volumeDensity y) :=
  ⟨fun i => IsBoundedAndNormSubLeMulDist.of_contDiffOn_comp_dist_controlled_time hU ((contDiffOn_basisVector hU hE i).of_le (by simp)) hK hKU hτ hR,
    fun i => IsBoundedAndNormSubLeMulDist.of_contDiffOn_comp_dist_controlled_time hU ((contDiffOn_selfDualConnectionForm hU hE hinv i).of_le (by simp)) hK hKU hτ hR,
    IsBoundedAndNormSubLeMulDist.of_contDiffOn_comp_dist_controlled_time hU ((contDiffOn_volumeDensity hU hE hinv).of_le (by simp)) hK hKU hτ hR⟩

theorem isBoundedAndNormSubLeMulDist_chiralOperator (P : QuaternionicRepresentation r s V) (hU : IsOpen U)
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) ((univ : Set ℝ) ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (e t y).IsInvertible) (hK : IsCompact K) (hKU : K ⊆ U) {S : Set A} {τ : A → ℝ}
    {C R t₀ : ℝ} (hτ : ∀ x ∈ S, ∀ x' ∈ S, |τ x - τ x'| ≤ C * dist x x') (hR : ∀ x ∈ S, |τ x - t₀| ≤ R)
    {Aₓ : A → GaugePotential r s} {Φ : A → RealFourSpace → V} (hA : IsBoundedAndNormSubLeMulDist S K Aₓ) (hΦ : IsBoundedAndNormSubLeMulDist S K Φ)
    (hdΦ : IsBoundedAndNormSubLeMulDist S K (fun x => fderiv ℝ (Φ x))) :
    IsBoundedAndNormSubLeMulDist S K (fun x y => P.chiralOperator (e (τ x)) (Aₓ x) (Φ x) y) := by
  obtain ⟨hv, hsp, -⟩ := isBoundedAndNormSubLeMulDist_frame hU hE hinv hK hKU hτ hR
  have h : IsBoundedAndNormSubLeMulDist S K (fun x y => ∑ i, P.symbol i (fderiv ℝ (Φ x) y ((e (τ x)).basisVector i y) +
      (P.quaternionMul ((e (τ x)).selfDualConnectionForm y i) + P.infinitesimalAction (piLpProj (InfinitesimalGaugeAlgebra r s) i (Aₓ x y))) (Φ x y))) :=
    IsBoundedAndNormSubLeMulDist.sum _ fun i _ => IsBoundedAndNormSubLeMulDist.continuousLinearMap_comp _ (IsBoundedAndNormSubLeMulDist.add (IsBoundedAndNormSubLeMulDist.apply hdΦ (hv i))
      (IsBoundedAndNormSubLeMulDist.apply (IsBoundedAndNormSubLeMulDist.add (IsBoundedAndNormSubLeMulDist.continuousLinearMap_comp P.quaternionMul (hsp i)) (IsBoundedAndNormSubLeMulDist.continuousLinearMap_comp P.infinitesimalAction (IsBoundedAndNormSubLeMulDist.continuousLinearMap_comp (piLpProj (InfinitesimalGaugeAlgebra r s) i) hA))) hΦ))
  refine h.congr_of_eqOn fun x _ y _ => ?_
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, QuaternionicRepresentation.positiveSpinorConnection, ContinuousLinearMap.add_apply, piLpProj_apply]

end MonopoleEquations.SectionCoordsDistControl
