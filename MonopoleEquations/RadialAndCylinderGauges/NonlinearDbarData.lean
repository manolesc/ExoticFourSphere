import MonopoleEquations.RadialAndCylinderGauges.DiscIntegralBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

structure NonlinearDbarData (ρ' K M β : ℝ) (j : ℕ) : Type 1 where
  valueSpace : Type
  [instNormedAddCommGroupValueSpace : NormedAddCommGroup valueSpace]
  [instInnerProductSpaceValueSpace : InnerProductSpace ℝ valueSpace]
  [finiteDimensional_valueSpace : FiniteDimensional ℝ valueSpace]
  coefficientSpace : Type
  [instNormedAddCommGroupCoefficientSpace : NormedAddCommGroup coefficientSpace]
  [instInnerProductSpaceCoefficientSpace : InnerProductSpace ℝ coefficientSpace]
  [finiteDimensional_coefficientSpace : FiniteDimensional ℝ coefficientSpace]
  complexStructure : valueSpace →L[ℝ] valueSpace
  isOrthogonalComplexStructure_complexStructure : IsOrthogonalComplexStructure complexStructure
  reCoupling : coefficientSpace →L[ℝ] valueSpace →L[ℝ] valueSpace
  imCoupling : coefficientSpace →L[ℝ] valueSpace →L[ℝ] valueSpace
  potentialIntegrand : ℂ × valueSpace → coefficientSpace
  inhomogeneousTerm : ℂ × valueSpace → valueSpace
  center : ℂ
  solution : ℂ → valueSpace
  dxCoeff : ℂ → coefficientSpace
  dyCoeff : ℂ → coefficientSpace
  norm_dxCoupling_le : ‖reCoupling‖ ≤ β
  norm_dyCoupling_le : ‖imCoupling‖ ≤ β
  contDiffOn_solution : ContDiffOn ℝ ∞ solution (ball center ρ')
  contDiffOn_G : ContDiffOn ℝ ∞ potentialIntegrand (ball center ρ' ×ˢ Set.univ)
  contDiffOn_H : ContDiffOn ℝ ∞ inhomogeneousTerm (ball center ρ' ×ˢ Set.univ)
  iteratedFDerivBoundedOn_G : IteratedFDerivBoundedOn j K potentialIntegrand (ball center ρ' ×ˢ closedBall 0 M)
  iteratedFDerivBoundedOn_H : IteratedFDerivBoundedOn j K inhomogeneousTerm (ball center ρ' ×ˢ closedBall 0 M)
  norm_le_and_coeff_eq : ∀ z ∈ ball center ρ', ‖solution z‖ ≤ M ∧ dxCoeff z = -(z - center).im • radialIntegral center (fun x => potentialIntegrand (x, solution x)) z ∧
    dyCoeff z = (z - center).re • radialIntegral center (fun x => potentialIntegrand (x, solution x)) z ∧
    dbar complexStructure solution z = reCoupling (dxCoeff z) (solution z) + imCoupling (dyCoeff z) (solution z) + inhomogeneousTerm (z, solution z)

attribute [instance] NonlinearDbarData.instNormedAddCommGroupValueSpace NonlinearDbarData.instInnerProductSpaceValueSpace NonlinearDbarData.finiteDimensional_valueSpace NonlinearDbarData.instNormedAddCommGroupCoefficientSpace NonlinearDbarData.instInnerProductSpaceCoefficientSpace NonlinearDbarData.finiteDimensional_coefficientSpace

def CompositionDerivBound (j : ℕ) (K C : ℝ) : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  (G : ℂ × E → A) (f : ℂ → E) (U : Set ℂ) (z : ℂ), IsOpen U → z ∈ U → ContDiffOn ℝ ∞ f U →
  ContDiffOn ℝ ∞ G (U ×ˢ Set.univ) → IteratedFDerivBoundedOn (j + 1) K G {(z, f z)} → IteratedFDerivBoundedOn j K f {z} →
  IteratedFDerivBoundedOn j C (fun x => G (x, f x)) {z} ∧ iteratedFDerivNorm (j + 1) (fun x => G (x, f x)) z ≤ C * (1 + iteratedFDerivNorm (j + 1) f z)

theorem exists_compositionDerivBound (hC : CompositionDerivBounds) (j : ℕ) (K : ℝ) : ∃ C, CompositionDerivBound j K C := hC j K

theorem iteratedFDerivNorm_comp_graph_le {i j : ℕ} {K K' M Cc : ℝ} (hCc : CompositionDerivBound i K' Cc) {E A : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : ℂ × E → A) (f : ℂ → E) (U : Set ℂ) (z : ℂ) (hU : IsOpen U) (hz : z ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hG : ContDiffOn ℝ ∞ G (U ×ˢ Set.univ))
    (hGK : IteratedFDerivBoundedOn j K G (U ×ˢ closedBall 0 M)) (hfz : ‖f z‖ ≤ M) (hij : i + 1 ≤ j) (hK : K ≤ K')
    (hfl : ∀ k ≤ i, iteratedFDerivNorm k f z ≤ K') :
    (∀ k ≤ i, iteratedFDerivNorm k (fun x => G (x, f x)) z ≤ Cc) ∧
      iteratedFDerivNorm (i + 1) (fun x => G (x, f x)) z ≤ Cc * (1 + iteratedFDerivNorm (i + 1) f z) := by
  have h := hCc E A G f U z hU hz hf hG ?_ ?_
  · exact ⟨fun k hk => h.1 k hk z rfl, h.2⟩
  · intro k hk x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact (hGK k (le_trans hk hij) _ ⟨hz, by simpa using hfz⟩).trans hK
  · intro k hk x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact hfl k hk

theorem iteratedFDerivNorm_add_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set ℂ} (hU : IsOpen U)
    {u v : ℂ → F} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedFDerivNorm n (fun y => u y + v y) z ≤ iteratedFDerivNorm n u z + iteratedFDerivNorm n v z := by
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ n hz, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ n hz, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ n hz]
  have : (fun y => u y + v y) = u + v := rfl
  rw [this, iteratedFDerivWithin_add_apply ((hu.of_le (natCast_le_top n)).contDiffWithinAt hz)
    ((hv.of_le (natCast_le_top n)).contDiffWithinAt hz)
    hU.uniqueDiffOn hz]
  exact norm_add_le _ _

theorem contDiff_neg_im_sub (z₀ : ℂ) : ContDiff ℝ ∞ (fun y : ℂ => -(y - z₀).im) := by
  have he : (fun y : ℂ => -(y - z₀).im) = fun y => (-Complex.imCLM) y + z₀.im := by
    funext y; simp; ring
  rw [he]; exact (-Complex.imCLM).contDiff.add contDiff_const

theorem contDiff_re_sub (z₀ : ℂ) : ContDiff ℝ ∞ (fun y : ℂ => (y - z₀).re) := by
  have he : (fun y : ℂ => (y - z₀).re) = fun y => Complex.reCLM y + (-z₀.re) := by
    funext y; simp; ring
  rw [he]; exact Complex.reCLM.contDiff.add contDiff_const

namespace NonlinearDbarData
variable {ρ' K M β : ℝ} {j : ℕ} (d : NonlinearDbarData ρ' K M β j)

def alongGraph : ℂ → d.coefficientSpace := fun x => d.potentialIntegrand (x, d.solution x)

def radialPrimitive : ℂ → d.coefficientSpace := radialIntegral d.center d.alongGraph

theorem contDiffOn_alongGraph : ContDiffOn ℝ ∞ d.alongGraph (ball d.center ρ') :=
  d.contDiffOn_G.comp (contDiffOn_id.prodMk d.contDiffOn_solution) (fun _ hx => ⟨hx, mem_univ _⟩)

theorem contDiffOn_inhomogeneousTerm_comp_solution : ContDiffOn ℝ ∞ (fun x => d.inhomogeneousTerm (x, d.solution x)) (ball d.center ρ') :=
  d.contDiffOn_H.comp (contDiffOn_id.prodMk d.contDiffOn_solution) (fun _ hx => ⟨hx, mem_univ _⟩)

theorem contDiffOn_radialIntegral (hR : RadialIntegralBounds) : ContDiffOn ℝ ∞ d.radialPrimitive (ball d.center ρ') := (hR d.coefficientSpace d.center ρ' d.alongGraph d.contDiffOn_alongGraph).1

theorem dxCoeff_eqOn_neg_im_smul_radialIntegral : EqOn d.dxCoeff (fun y => (-(y - d.center).im) • d.radialPrimitive y) (ball d.center ρ') :=
  fun z hz => (d.norm_le_and_coeff_eq z hz).2.1

theorem dyCoeff_eqOn_re_smul_radialIntegral : EqOn d.dyCoeff (fun y => (y - d.center).re • d.radialPrimitive y) (ball d.center ρ') :=
  fun z hz => (d.norm_le_and_coeff_eq z hz).2.2.1

theorem contDiffOn_dxCoeff (hR : RadialIntegralBounds) : ContDiffOn ℝ ∞ d.dxCoeff (ball d.center ρ') :=
  ((contDiff_neg_im_sub d.center).contDiffOn.smul (d.contDiffOn_radialIntegral hR)).congr d.dxCoeff_eqOn_neg_im_smul_radialIntegral

theorem contDiffOn_dyCoeff (hR : RadialIntegralBounds) : ContDiffOn ℝ ∞ d.dyCoeff (ball d.center ρ') :=
  ((contDiff_re_sub d.center).contDiffOn.smul (d.contDiffOn_radialIntegral hR)).congr d.dyCoeff_eqOn_re_smul_radialIntegral

theorem dbar_solution_eqOn : EqOn (dbar d.complexStructure d.solution)
    (fun z => (d.reCoupling (d.dxCoeff z) (d.solution z) + d.imCoupling (d.dyCoeff z) (d.solution z)) + d.inhomogeneousTerm (z, d.solution z)) (ball d.center ρ') :=
  fun z hz => (d.norm_le_and_coeff_eq z hz).2.2.2

end NonlinearDbarData

end NonlinearDbarRegularity
end MonopoleEquations
