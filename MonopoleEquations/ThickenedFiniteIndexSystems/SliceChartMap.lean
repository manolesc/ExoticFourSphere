import MonopoleEquations.ThickenedFiniteIndexSystems.SliceChartLinearAlgebra
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SliceChartConstruction
open ContinuousLinearMap

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ}

def chartMap (D : X →L[ℝ] L') (P : X →L[ℝ] RealCoordinateSpace r) (x₀ : X) (z : ℝ × X) : ℝ × Y × L' × RealCoordinateSpace r :=
  (z.1, 𝒢.fieldEquation z.1 z.2, D z.2 - D x₀, P z.2 - P x₀)

def chartMapLinearization (J : ℝ × X →L[ℝ] Y) (D : X →L[ℝ] L') (P : X →L[ℝ] RealCoordinateSpace r) :
    ℝ × X →L[ℝ] ℝ × Y × L' × RealCoordinateSpace r :=
  (fst ℝ ℝ X).prod (J.prod ((D ∘L snd ℝ ℝ X).prod (P ∘L snd ℝ ℝ X)))

variable {𝒢}

theorem hasFDerivAt_fieldEquation_uncurry (hv : 𝒢.IsAdmissible) {z : ℝ × X} (hz : z ∈ 𝒢.domain) :
    HasFDerivAt (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z) z :=
  ((hv.contDiffOn_equation.contDiffAt (hv.isOpen_domain.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_chartMap (hv : 𝒢.IsAdmissible) (D : X →L[ℝ] L') (P : X →L[ℝ] RealCoordinateSpace r) (x₀ : X)
    {z : ℝ × X} (hz : z ∈ 𝒢.domain) :
    HasFDerivAt (chartMap 𝒢 D P x₀) (chartMapLinearization (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z) D P) z :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_fieldEquation_uncurry hv hz).prodMk
    ((((D ∘L snd ℝ ℝ X).hasFDerivAt).sub_const (D x₀)).prodMk
      (((P ∘L snd ℝ ℝ X).hasFDerivAt).sub_const (P x₀))))

theorem contDiffOn_chartMap (hv : 𝒢.IsAdmissible) (D : X →L[ℝ] L') (P : X →L[ℝ] RealCoordinateSpace r) (x₀ : X) :
    ContDiffOn ℝ ∞ (chartMap 𝒢 D P x₀) 𝒢.domain :=
  contDiff_fst.contDiffOn.prodMk (hv.contDiffOn_equation.prodMk
    ((((D ∘L snd ℝ ℝ X).contDiff).sub contDiff_const).contDiffOn.prodMk
      (((P ∘L snd ℝ ℝ X).contDiff).sub contDiff_const).contDiffOn))

theorem fderiv_fieldEquation_uncurry_zero_prod (hv : 𝒢.IsAdmissible) {z : ℝ × X} (hz : z ∈ 𝒢.domain) (h : X) :
    fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z (0, h) = 𝒢.linearizedEquation z.1 z.2 h := by
  have h1 := (hasFDerivAt_fieldEquation_uncurry hv hz).comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  have h2 : 𝒢.linearizedEquation z.1 z.2 = fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z ∘L inr ℝ ℝ X :=
    h1.fderiv
  rw [h2]; rfl

end

section
variable {X Y L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L'] [NormedSpace ℝ L'] {r : ℕ}
  {J : ℝ × X →L[ℝ] Y} {D : X →L[ℝ] L'} {P : X →L[ℝ] RealCoordinateSpace r}

theorem chartMapLinearization_apply (s : ℝ) (h : X) : chartMapLinearization J D P (s, h) = (s, J (s, h), D h, P h) := rfl

theorem eq_zero_of_injective_chartMapLinearization (hM : Function.Injective (chartMapLinearization J D P)) (h : X) (h1 : J (0, h) = 0)
    (h2 : D h = 0) (h3 : P h = 0) : h = 0 := by
  have e : chartMapLinearization J D P (0, h) = chartMapLinearization J D P 0 := by
    rw [map_zero, chartMapLinearization_apply, h1, h2, h3]; rfl
  have := hM e
  exact congrArg Prod.snd this

theorem exists_eq_of_surjective_chartMapLinearization (hM : Function.Surjective (chartMapLinearization J D P)) (y : Y) : ∃ h, J (0, h) = y := by
  obtain ⟨⟨s, h⟩, hsh⟩ := hM (0, y, 0, 0)
  rw [chartMapLinearization_apply] at hsh
  simp only [Prod.mk.injEq] at hsh
  obtain ⟨rfl, hy, -, -⟩ := hsh
  exact ⟨h, hy⟩

theorem bijective_chartMapLinearization_of_forall (hi : ∀ h, J (0, h) = 0 → D h = 0 → P h = 0 → h = 0)
    (hs : ∀ y l p, ∃ h, J (0, h) = y ∧ D h = l ∧ P h = p) :
    Function.Injective (chartMapLinearization J D P) ∧ Function.Surjective (chartMapLinearization J D P) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨s, h⟩ hx
    rw [chartMapLinearization_apply] at hx
    simp only [Prod.mk_eq_zero] at hx
    obtain ⟨rfl, h1, h2, h3⟩ := hx
    rw [hi h h1 h2 h3]; rfl
  · rintro ⟨a, b, c, p⟩
    obtain ⟨h, h1, h2, h3⟩ := hs (b - J (a, 0)) c p
    refine ⟨(a, h), ?_⟩
    rw [chartMapLinearization_apply]
    have : J (a, h) = J (a, 0) + J (0, h) := by rw [← map_add]; simp
    rw [this, h1, h2, h3]; simp
end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}

theorem exists_comp_eq_one_of_injective (v : RealCoordinateSpace r →L[ℝ] X) (hv : Function.Injective v) :
    ∃ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 := by
  let S := LinearMap.range (v : RealCoordinateSpace r →ₗ[ℝ] X)
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  let eL := LinearEquiv.ofInjective (v : RealCoordinateSpace r →ₗ[ℝ] X) hv
  let eC := eL.toContinuousLinearEquiv
  refine ⟨(eC.symm : S →L[ℝ] RealCoordinateSpace r) ∘L p, ?_⟩
  ext1 a
  have h1 : ((eL a : S) : X) = v a := LinearEquiv.ofInjective_apply _ _
  have h2 : p (v a) = eL a := by rw [← h1]; exact hp _
  show eC.symm (p (v a)) = a
  rw [h2]; exact eC.symm_apply_apply a
end

end SliceChartConstruction
end MonopoleEquations
