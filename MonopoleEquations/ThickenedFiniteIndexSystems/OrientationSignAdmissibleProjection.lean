import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasis
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisExistence
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignFiniteRankLimit
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignContinuity
open ContinuousLinearMap KernelComplementBasis

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {r : ℕ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma apply_eq_of_mem_ker_of_isAdmissibleProjection {D : X →L[ℝ] Y} {δ : X →L[ℝ] L'} {d : L →L[ℝ] X} {v : RealCoordinateSpace r →L[ℝ] X}
    (hv : IsKernelComplementBasis D d v) {P P' : X →L[ℝ] RealCoordinateSpace r} (hP : IsAdmissibleProjection d v P) (hP' : IsAdmissibleProjection d v P') (u : X)
    (hu : (D.prod δ) u = 0) : P' u = P u := by
  have hD : D u = 0 := by
    have := congrArg Prod.fst hu; simpa using this
  obtain ⟨a, ξ, rfl⟩ := hv.exists_eq_add_of_apply_eq_zero hD
  simp [hP.apply_basis_eq, hP.apply_orbit_eq_zero, hP'.apply_basis_eq, hP'.apply_orbit_eq_zero]

lemma relativeSign_prod_eq_one_of_eqOn_ker [Fact SignFiniteRankEqDetSign] (T : X →L[ℝ] F) (P P' : X →L[ℝ] RealCoordinateSpace r)
    (hinv : (T.prod P).IsInvertible) (hinv' : (T.prod P').IsInvertible)
    (hfix : ∀ u, T u = 0 → P' u = P u) : relativeSign (T.prod P) (T.prod P') = 1 := by
  unfold relativeSign
  set U := (T.prod P).inverse ∘L (T.prod P') with hU
  let V : Submodule ℝ X :=
    LinearMap.range (((T.prod P).inverse ∘L ContinuousLinearMap.inr ℝ F (RealCoordinateSpace r) : RealCoordinateSpace r →L[ℝ] X) :
      RealCoordinateSpace r →ₗ[ℝ] X)
  haveI : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range _
  have hsub : ∀ u, U u - u ∈ V := by
    intro u
    refine ⟨P' u - P u, ?_⟩
    have e1 : (T.prod P) (U u - u) = ((0 : F), P' u - P u) := by
      simp only [hU, map_sub, comp_apply]
      rw [apply_inverse_apply hinv]
      simp
    change (T.prod P).inverse ((0 : F), P' u - P u) = U u - u
    rw [← e1, inverse_apply_apply hinv]
  have hfixV : ∀ u ∈ V, U u = u := by
    rintro u ⟨a, rfl⟩
    have e0 : (T.prod P) ((T.prod P).inverse ((0 : F), a)) = ((0 : F), a) := apply_inverse_apply hinv _
    set w := (T.prod P).inverse ((0 : F), a) with hw
    have hTw : T w = 0 := by have := congrArg Prod.fst e0; simpa using this
    change U w = w
    have : (T.prod P') w = (T.prod P) w := by
      simp [hfix w hTw]
    simp only [hU, comp_apply, this]
    exact inverse_apply_apply hinv w
  have h : ∀ x ∈ V, (U : X →ₗ[ℝ] X) x ∈ V := fun x hx => by
    change U x ∈ V; rw [hfixV x hx]; exact hx
  have hUi : U.IsInvertible := hinv.inverse.comp hinv'
  have key := (Fact.out : SignFiniteRankEqDetSign) X U V h hUi hsub
  have hres : (U : X →ₗ[ℝ] X).restrict h = LinearMap.id := by
    ext x
    simp [LinearMap.restrict_apply, hfixV x.1 x.2]
  rw [hres, LinearMap.det_id] at key
  exact key.2 one_pos

end

variable {G : Type} [Group G]

lemma isInvertible_prod_and_orientationSign_eq_relativeSign [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) {t : ℝ} {x : X}
    (hlap : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible) (hDd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0)
    {v : RealCoordinateSpace r →L[ℝ] X} (hv : 𝒢.IsKernelBasisModOrbit t x v) {S : X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hS : S.IsInvertible) (hc : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S))
    (P : X →L[ℝ] RealCoordinateSpace r) (hP : P ∘L v = 1 ∧ P ∘L 𝒢.infinitesimalAction t x = 0) :
    ((𝒢.deformationOperator t x).prod P).IsInvertible ∧ 𝒢.orientationSign (fun _ => S) t x v = relativeSign S ((𝒢.deformationOperator t x).prod P) := by
  have hinvP : ∀ Q : X →L[ℝ] RealCoordinateSpace r, Q ∘L v = 1 → Q ∘L 𝒢.infinitesimalAction t x = 0 →
      ((𝒢.deformationOperator t x).prod Q).IsInvertible := fun Q h1 h2 =>
    isInvertible_prod_of_injective hS hc Q (injective_prod_prod hlap hv ⟨h1, h2⟩)
  have hall : ∀ Q : X →L[ℝ] RealCoordinateSpace r, Q ∘L v = 1 → Q ∘L 𝒢.infinitesimalAction t x = 0 →
      relativeSign S ((𝒢.deformationOperator t x).prod Q) = relativeSign S ((𝒢.deformationOperator t x).prod P) := by
    intro Q h1 h2
    have RA := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)
    have := (RA.2.1 S ((𝒢.deformationOperator t x).prod P) ((𝒢.deformationOperator t x).prod Q) hS (hinvP P hP.1 hP.2)
      (hinvP Q h1 h2) (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc P) (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc Q)).1
    rw [this, relativeSign_prod_eq_one_of_eqOn_ker (𝒢.deformationOperator t x) P Q (hinvP P hP.1 hP.2) (hinvP Q h1 h2)
      (apply_eq_of_mem_ker_of_isAdmissibleProjection (δ := 𝒢.gaugeFixing t x) hv hP ⟨h1, h2⟩), mul_one]
  refine ⟨hinvP P hP.1 hP.2, ?_⟩
  unfold ParametrizedGaugeSystem.orientationSign
  split_ifs with h
  · exact (h P hP.1 hP.2).symm
  · rcases relativeSign_eq_one_or_eq_neg_one S ((𝒢.deformationOperator t x).prod P) with h' | h'
    · exact absurd (fun Q h1 h2 => (hall Q h1 h2).trans h') h
    · exact h'.symm

end OrientationSignContinuity
end MonopoleEquations
