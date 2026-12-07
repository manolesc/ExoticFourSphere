import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasis
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisExistence
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignFiniteRankLimit
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignAdmissibleProjection
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignAugmentedOperator
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignContinuity
open ContinuousLinearMap KernelComplementBasis

open Filter
variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {r : ℕ} {G : Type} [Group G]

lemma setOf_isInvertible_mem_nhds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (hT : T.IsInvertible) :
    {U : E →L[ℝ] F | U.IsInvertible} ∈ 𝓝 T := by
  obtain ⟨e, rfl⟩ := hT
  exact ContinuousLinearEquiv.nhds e

lemma eventually_orientationSign_eq [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus] [Fact OrbitDirectionsEquivariant]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.zeroSet)
    {v : RealCoordinateSpace r →L[ℝ] X} (hv : 𝒢.IsKernelBasisModOrbit t x v) {S : X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hS : S.IsInvertible) (hc : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S)) :
    ∀ᶠ w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) in 𝓝 (((t, x), v), S),
      w.1.1 ∈ 𝒢.zeroSet → 𝒢.IsKernelBasisModOrbit w.1.1.1 w.1.1.2 w.1.2 →
      IsFiniteRankLimit ((𝒢.deformationOperator w.1.1.1 w.1.1.2).prod (0 : X →L[ℝ] RealCoordinateSpace r) - w.2) →
      𝒢.orientationSign (fun _ => w.2) w.1.1.1 w.1.1.2 w.1.2 = 𝒢.orientationSign (fun _ => S) t x v := by
  have OT := (Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV
  have hlap := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz.1
  have hDd := (OT.2.2.2.2 t x hz.1).1 hz.2
  obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv
  have hA0 : projectionMatrix 𝒢 P ((t, x), v) = 1 := by
    change compKerProjection 𝒢 P (t, x) ∘L v = 1
    rw [compKerProjection_eq_of_comp_eq_zero 𝒢 hP.2]; exact hP.1
  have hA0i : (projectionMatrix 𝒢 P ((t, x), v)).IsInvertible := by
    rw [hA0]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  obtain ⟨hAc, hGc⟩ := continuousAt_projectionMatrix_augmentedOperator 𝒢 hV P (w := ((t, x), v)) hz.1 hA0i
  have adm0 := normalizedProjection_isAdmissible 𝒢 P ((t, x), v) hlap hA0i
  obtain ⟨hi0, hsg0⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv hS hc (normalizedProjection 𝒢 P ((t, x), v)) adm0
  have RA := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)
  have loc := (RA.2.2 S (augmentedOperator 𝒢 P ((t, x), v)) hS hi0 (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc _)).1
  have hmap : ContinuousAt (fun w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) =>
      (w.2, augmentedOperator 𝒢 P w.1)) (((t, x), v), S) :=
    continuousAt_snd.prodMk (ContinuousAt.comp (f := Prod.fst) (g := augmentedOperator 𝒢 P) hGc continuousAt_fst)
  have E4 := hmap.tendsto.eventually loc
  have E1 : ∀ᶠ w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) in 𝓝 (((t, x), v), S),
      w.1.1 ∈ 𝒢.domain := by
    have h : ContinuousAt (fun w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) => w.1.1)
      (((t, x), v), S) := by fun_prop
    exact h.eventually_mem (hV.isOpen_domain.mem_nhds hz.1)
  have E2 : ∀ᶠ w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) in 𝓝 (((t, x), v), S),
      w.2.IsInvertible := by
    have h : ContinuousAt (fun w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) => w.2)
      (((t, x), v), S) := by fun_prop
    exact h.eventually_mem (setOf_isInvertible_mem_nhds hS)
  have E3 : ∀ᶠ w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) in 𝓝 (((t, x), v), S),
      (projectionMatrix 𝒢 P w.1).IsInvertible := by
    have h : ContinuousAt (fun w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) =>
      projectionMatrix 𝒢 P w.1) (((t, x), v), S) :=
      ContinuousAt.comp (f := Prod.fst) (g := projectionMatrix 𝒢 P) hAc continuousAt_fst
    exact h.eventually_mem (setOf_isInvertible_mem_nhds hA0i)
  filter_upwards [E1, E2, E3, E4] with w h1 h2 h3 h4 hz' hb hc'
  have hlap' := hV.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ h1
  have hDd' := (OT.2.2.2.2 _ _ h1).1 hz'.2
  have adm := normalizedProjection_isAdmissible 𝒢 P w.1 hlap' h3
  obtain ⟨_, hsg⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap' hDd' hb h2 hc' (normalizedProjection 𝒢 P w.1) adm
  rw [hsg, hsg0]
  exact h4 (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc' _)

end OrientationSignContinuity
end MonopoleEquations
