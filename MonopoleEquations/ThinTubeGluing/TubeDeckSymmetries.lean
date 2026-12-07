import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem contDiffOn_star {U : Set RealFourSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (h : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (fun x => star (H x)) U := starCLM.contDiff.comp_contDiffOn h

theorem isModelData_of_isNormalizedModelSolution [Fact RightHandSideProperties] [Fact RotatingSeedSliceProperties] {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {y : Fin 4 → ℝ} {δ R : ℝ}
    {zU : ℂ → FieldSpace} (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) {δ' : ℝ} (hδ : δ ≤ δ') :
    IsModelData y δ' R zU (rhsFromZetaFrame (fibreCutoffPolynomial e)) := by
  obtain ⟨hA, -, hC, -⟩ := (Fact.out : RightHandSideProperties)
  obtain ⟨δ₁, -, K, -, hU⟩ := (Fact.out : RotatingSeedSliceProperties)
  obtain ⟨h1, h2, h3⟩ := hM.radius_bounds
  have hZ := (hC R₁ R₂ e h1 hM.perturbation_admissible).1
  have hq := hA R₁ R₂ (fibreCutoffPolynomial e) (by linarith) hZ
  refine ⟨hM.type_mem_typical, by linarith, hM.isEquivariantFiniteDefectSolution.contDiff, hq.1, fun x v hv => hq.2.2.1 x v (Or.inr (Or.inr hv)), ?_⟩
  intro x hx _
  have hu := (hM.isUnitaryGauge_far x (by linarith)).1
  have := (((hU y hM.type_mem_typical).2.2.1 δ x (pullback zU x).snd).1 hu).2
  linarith

theorem ineffectiveKernel_properties [Fact CoverCoordinateDeckProperties] : ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧
    InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧ (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact h17

theorem deck_preserves_radius_and_volume [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : ∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x ∧ branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform a b x)) = branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h16 L).2.2.2.2.1

theorem screwMotion_mem_tube [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) : L.screwMotion x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform 1 0 x) < ρ
  rw [(deck_preserves_radius_and_volume L 1 0 x).1]; exact hx

theorem translation_mem_tube [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) : L.translation x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform 0 1 x) < ρ
  rw [(deck_preserves_radius_and_volume L 0 1 x).1]; exact hx

theorem mem_unitary_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) : γ ∈ unitary (GaugeAmbientAlgebra 2 2) := hγ.1

theorem isDeckEquivariantGauge_conj [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ R' : ℝ} {h h' : GaugeAmbientAlgebra 2 2} {g H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg : IsEquivariantGaugeTrivialFar L ρ h R' g) (hH : IsDeckGaugeIntertwiner L ρ h h' H) :
    IsEquivariantGaugeTrivialFar L ρ h' R' (fun x => H x * g x * star (H x)) := by
  obtain ⟨γ, hγ, γ', hγ', hHe⟩ := hH.exists_kernel_intertwining
  have gf := (ineffectiveKernel_properties).2.2
  have hγu := mem_unitary_of_mem_ineffectiveKernel hγ
  have hγ'u := mem_unitary_of_mem_ineffectiveKernel hγ'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((hH.isSmoothUnitaryOn.contDiffOn.mul hg.isSmoothUnitaryOn.contDiffOn).mul
      (contDiffOn_star hH.isSmoothUnitaryOn.contDiffOn))
  · intro x hx
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hH.isSmoothUnitaryOn.mem_unitary x hx) (hg.isSmoothUnitaryOn.mem_unitary x hx))
      (Unitary.star_mem (hH.isSmoothUnitaryOn.mem_unitary x hx))
  · intro x hx
    have hx' := screwMotion_mem_tube (L := L) hx
    have hx'' := translation_mem_tube (L := L) hx
    have hHu := hH.isSmoothUnitaryOn.mem_unitary x hx
    have hHu' := hH.isSmoothUnitaryOn.mem_unitary _ hx'
    have hHu'' := hH.isSmoothUnitaryOn.mem_unitary _ hx''
    obtain ⟨e1, e2⟩ := hHe x hx
    obtain ⟨f1, f2⟩ := hg.equivariant x hx
    obtain ⟨-, hc, -⟩ := gf γ hγ
    obtain ⟨-, hc', -⟩ := gf γ' hγ'
    have u1 : ∀ a, star (H x) * (H x * a) = a := fun a => by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem hHu, one_mul]
    have u2 : ∀ a, star (H (L.screwMotion x)) * (H (L.screwMotion x) * a) = a := fun a => by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem hHu', one_mul]
    have hcs : ∀ a, star γ * a = a * star γ := (gf (star γ) (gf γ hγ).1).2.1
    have cs : ∀ a b, a * (star γ * b) = star γ * (a * b) := fun a b => by
      rw [← mul_assoc, ← hcs a, mul_assoc]
    have cg : ∀ a b, γ' * (a * b) = a * (γ' * b) := fun a b => by
      rw [← mul_assoc, hc' a, mul_assoc]
    constructor
    · have hh' : star γ * (H x * (h * star (H (L.screwMotion x)))) = h' := by
        rw [← mul_assoc (H x), e1]
        simp only [mul_assoc]
        rw [Unitary.mul_star_self_of_mem hHu', mul_one, ← mul_assoc, Unitary.star_mul_self_of_mem hγu, one_mul]
      rw [← hh']
      simp only [mul_assoc, u1, u2, cs]
      rw [← mul_assoc (g x), f1, mul_assoc]
    · rw [e2, f2, star_mul]
      simp only [mul_assoc, cg]
      rw [Unitary.mul_star_self_of_mem hγ'u, mul_one]
  · intro x hx hR
    rw [hg.eq_one_of_le_threeHalvesRadius x hx hR, mul_one, Unitary.mul_star_self_of_mem (hH.isSmoothUnitaryOn.mem_unitary x hx)]

end TubeModelComparison
end MonopoleEquations
