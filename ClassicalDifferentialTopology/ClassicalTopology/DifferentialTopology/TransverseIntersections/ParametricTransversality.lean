import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.CriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.RegularValuePreimage
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.LinearIncidenceMap
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.OpenSubsetDerivative
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.SurjectiveDerivative
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Filter Function TopologicalSpace MeasureTheory

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ParametricTransversality

universe u v w

variable {r s n N : ℕ}
  {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
  {Q : Type v} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]
  {V : Type w} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V]
  {Φ : P × (EuclideanSpace ℝ (Fin N)) → V} {ψ : Q → V} {U : Set (EuclideanSpace ℝ (Fin N))}

abbrev AmbientProduct (P : Type u) (Q : Type v) (N : ℕ) := P × (Q × (EuclideanSpace ℝ (Fin N)))

def chartIncidenceMap (Φ : P × (EuclideanSpace ℝ (Fin N)) → V) (ψ : Q → V) (x₀ : V) : AmbientProduct P Q N → EuclideanSpace ℝ (Fin n) :=
  fun a => extChartAt (𝓡 n) x₀ (Φ (a.1, a.2.2)) - extChartAt (𝓡 n) x₀ (ψ a.2.1)

def incidenceChartDomain (hΦ : Continuous Φ) (hψ : Continuous ψ) (hU : IsOpen U) (x₀ : V) : Opens (AmbientProduct P Q N) where
  carrier := {a | Φ (a.1, a.2.2) ∈ (extChartAt (𝓡 n) x₀).source ∧ ψ a.2.1 ∈ (extChartAt (𝓡 n) x₀).source ∧ a.2.2 ∈ U}
  is_open' := by
    have h1 : Continuous fun a : AmbientProduct P Q N => Φ (a.1, a.2.2) :=
      hΦ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have h2 : Continuous fun a : AmbientProduct P Q N => ψ a.2.1 := hψ.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous fun a : AmbientProduct P Q N => a.2.2 := continuous_snd.comp continuous_snd
    exact ((isOpen_extChartAt_source (I := 𝓡 n) x₀).preimage h1).inter
      (((isOpen_extChartAt_source (I := 𝓡 n) x₀).preimage h2).inter (hU.preimage h3))

def incidenceMapRestrict (hΦ : Continuous Φ) (hψ : Continuous ψ) (hU : IsOpen U) (x₀ : V) :
    ↥(incidenceChartDomain (n := n) hΦ hψ hU x₀) → EuclideanSpace ℝ (Fin n) :=
  chartIncidenceMap (n := n) Φ ψ x₀ ∘ Subtype.val

section

variable (hΦ : ContMDiff ((𝓡 r).prod (𝓡 N)) (𝓡 n) ∞ Φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) (hU : IsOpen U)

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem contMDiffOn_incidenceMap (x₀ : V) :
    ContMDiffOn ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (chartIncidenceMap (n := n) Φ ψ x₀)
      (incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀ : Set (AmbientProduct P Q N)) := by
  have hκ := contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := x₀)
  have h1 : ContMDiff ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (𝓡 n) ∞ (fun a : AmbientProduct P Q N => Φ (a.1, a.2.2)) :=
    hΦ.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  have h2 : ContMDiff ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (𝓡 n) ∞ (fun a : AmbientProduct P Q N => ψ a.2.1) :=
    hψ.comp (contMDiff_fst.comp contMDiff_snd)
  refine ContMDiffOn.sub ?_ ?_
  · exact hκ.comp h1.contMDiffOn fun a ha => by simpa only [mem_preimage, ← extChartAt_source (𝓡 n)] using ha.1
  · exact hκ.comp h2.contMDiffOn fun a ha => by simpa only [mem_preimage, ← extChartAt_source (𝓡 n)] using ha.2.1

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem mdifferentiableAt_incidenceMap (x₀ : V) {a : AmbientProduct P Q N} (ha : a ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀) :
    MDifferentiableAt ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (chartIncidenceMap (n := n) Φ ψ x₀) a :=
  ((contMDiffOn_incidenceMap hΦ hψ hU x₀).contMDiffAt
    ((incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀).isOpen.mem_nhds ha)).mdifferentiableAt
    (by simp)

include hΦ in
omit [IsManifold (𝓡 r) ∞ P] [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]
  [IsManifold (𝓡 n) ∞ V] in
theorem mdifferentiableAt_family_param (p : P) (b : EuclideanSpace ℝ (Fin N)) :
    MDifferentiableAt (𝓡 N) (𝓡 n) (fun b' => Φ (p, b')) b :=
  ((hΦ (p, b)).mdifferentiableAt (by simp)).comp b (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem mfderiv_incidenceMap_inr_inr (x₀ : V) {a : AmbientProduct P Q N} (ha : a ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀)
    (δb : EuclideanSpace ℝ (Fin N)) :
    mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (chartIncidenceMap (n := n) Φ ψ x₀) a
        ((0, (0, δb)) : (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N)))) =
      fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ fun b' => Φ (a.1, b')) a.2.2 δb := by
  have hι : HasMFDerivAt (𝓡 N) ((𝓡 r).prod ((𝓡 s).prod (𝓡 N)))
      (fun b' : EuclideanSpace ℝ (Fin N) => ((a.1, (a.2.1, b')) : AmbientProduct P Q N)) a.2.2
      ((0 : (EuclideanSpace ℝ (Fin N)) →L[ℝ] (EuclideanSpace ℝ (Fin r))).prod
        ((0 : (EuclideanSpace ℝ (Fin N)) →L[ℝ] (EuclideanSpace ℝ (Fin s))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) :=
    (hasMFDerivAt_const _ _).prodMk ((hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _))
  have hcomp := (mdifferentiableAt_incidenceMap hΦ hψ hU x₀ ha).hasMFDerivAt.comp a.2.2 hι
  have hκΦ : DifferentiableAt ℝ (extChartAt (𝓡 n) x₀ ∘ fun b' => Φ (a.1, b')) a.2.2 := by
    have h1 : MDifferentiableAt (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (extChartAt (𝓡 n) x₀ ∘ fun b' => Φ (a.1, b')) a.2.2 :=
      (mdifferentiableAt_extChartAt (I := 𝓡 n) (by rw [← extChartAt_source (𝓡 n)]; exact ha.1)).comp a.2.2
        (mdifferentiableAt_family_param hΦ a.1 a.2.2)
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hdirect : HasMFDerivAt (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (chartIncidenceMap (n := n) Φ ψ x₀ ∘ fun b' : EuclideanSpace ℝ (Fin N) => ((a.1, (a.2.1, b')) : AmbientProduct P Q N)) a.2.2
      (fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ fun b' => Φ (a.1, b')) a.2.2) := by
    have := (hκΦ.hasFDerivAt.sub_const (extChartAt (𝓡 n) x₀ (ψ a.2.1))).hasMFDerivAt
    exact this
  have heq := hcomp.mfderiv.symm.trans hdirect.mfderiv
  have := congrArg (fun L : (EuclideanSpace ℝ (Fin N)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L δb) heq
  exact this

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem surjective_mfderiv_incidenceMap (x₀ : V) {a : AmbientProduct P Q N} (ha : a ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀)
    (hsub : Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b' => Φ (a.1, b')) a.2.2)) :
    Surjective (mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (chartIncidenceMap (n := n) Φ ψ x₀) a) := by
  have hκ : Surjective (fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ fun b' => Φ (a.1, b')) a.2.2) :=
    (surjective_mfderiv_iff_comp_extChartAt (mdifferentiableAt_family_param hΦ a.1 a.2.2) ha.1).1 hsub
  intro w
  obtain ⟨δb, hδb⟩ := hκ w
  exact ⟨((0, (0, δb)) : (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N)))),
    by rw [mfderiv_incidenceMap_inr_inr hΦ hψ hU x₀ ha, hδb]⟩

variable (hsub : ∀ p, ∀ b ∈ U, Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b' => Φ (p, b')) b))

include hΦ hψ hsub in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem isSmoothRegularValue_incidenceMapRestrict (hn : n ≤ r + s + N) (x₀ : V) :
    RegularValueLevelSet.IsSmoothRegularValue ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (r + s + N - n)
      (incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) 0 where
  finrank_eq := by
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]; omega
  contMDiff := (contMDiffOn_incidenceMap hΦ hψ hU x₀).comp_contMDiff contMDiff_subtype_val fun z => z.2
  isRegularValue := fun z _ => by
    rw [incidenceMapRestrict, mfderiv_comp_opens_subtype_val _ (mdifferentiableAt_incidenceMap hΦ hψ hU x₀ z.2)]
    exact surjective_mfderiv_incidenceMap hΦ hψ hU x₀ z.2 (hsub _ _ z.2.2.2)

end

section

omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem sup_range_eq_top_of_comp_mfderiv_extChartAt {x₀ x x' : V} (hxx' : x = x')
    (hx : x ∈ (extChartAt (𝓡 n) x₀).source)
    {T₁ T₂ : Type*} [AddCommGroup T₁] [Module ℝ T₁] [TopologicalSpace T₁] [AddCommGroup T₂] [Module ℝ T₂]
    [TopologicalSpace T₂]
    (A : T₁ →L[ℝ] TangentSpace (𝓡 n) x) (B : T₂ →L[ℝ] TangentSpace (𝓡 n) x')
    (h : LinearMap.range ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) x).comp A).toLinearMap ⊔
      LinearMap.range ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) x').comp B).toLinearMap
        = ⊤) :
    LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap = ⊤ := by
  subst hxx'
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 n) hx
  rw [← he, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    LinearMap.range_comp, ← Submodule.map_sup] at h
  have hinj : Injective ((e : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) (extChartAt (𝓡 n) x₀ x)) :
      TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) (extChartAt (𝓡 n) x₀ x)) := fun a b hab => e.injective hab
  have := Submodule.comap_map_eq_of_injective hinj (LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap)
  rw [h, Submodule.comap_top] at this
  exact this.symm

variable (hΦ : ContMDiff ((𝓡 r).prod (𝓡 N)) (𝓡 n) ∞ Φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) (hU : IsOpen U)

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem mfderiv_incidenceMap_inl (x₀ : V) {a : AmbientProduct P Q N} (ha : a ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀)
    (δp : TangentSpace (𝓡 r) a.1) :
    (mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (chartIncidenceMap (n := n) Φ ψ x₀) a
        ((δp, (0, 0)) : (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))))
        : EuclideanSpace ℝ (Fin n)) =
      (mfderiv (𝓡 r) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ fun p' => Φ (p', a.2.2)) a.1 δp
        : EuclideanSpace ℝ (Fin n)) := by
  have hι : HasMFDerivAt (𝓡 r) ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (fun p' : P => ((p', (a.2.1, a.2.2)) : AmbientProduct P Q N)) a.1
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))).prod
        ((0 : (EuclideanSpace ℝ (Fin r)) →L[ℝ] (EuclideanSpace ℝ (Fin s))).prod
          (0 : (EuclideanSpace ℝ (Fin r)) →L[ℝ] (EuclideanSpace ℝ (Fin N))))) :=
    (hasMFDerivAt_id _).prodMk ((hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_const _ _))
  have hcomp := (mdifferentiableAt_incidenceMap hΦ hψ hU x₀ ha).hasMFDerivAt.comp a.1 hι
  have hslice : MDifferentiableAt (𝓡 r) (𝓡 n) (fun p' => Φ (p', a.2.2)) a.1 :=
    ((hΦ (a.1, a.2.2)).mdifferentiableAt (by simp)).comp a.1 (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hκΦ : MDifferentiableAt (𝓡 r) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (extChartAt (𝓡 n) x₀ ∘ fun p' => Φ (p', a.2.2)) a.1 :=
    (mdifferentiableAt_extChartAt (I := 𝓡 n) (by rw [← extChartAt_source (𝓡 n)]; exact ha.1)).comp a.1 hslice
  have hdirect : HasMFDerivAt (𝓡 r) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (chartIncidenceMap (n := n) Φ ψ x₀ ∘ fun p' : P => ((p', (a.2.1, a.2.2)) : AmbientProduct P Q N)) a.1
      (mfderiv (𝓡 r) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ fun p' => Φ (p', a.2.2)) a.1) := by
    have := hκΦ.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡 r) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (extChartAt (𝓡 n) x₀ (ψ a.2.1)) a.1)
    rw [sub_zero] at this
    exact this
  have heq := hcomp.mfderiv.symm.trans hdirect.mfderiv
  exact congrArg (fun L : TangentSpace (𝓡 r) a.1 →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L δp) heq

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem mfderiv_incidenceMap_inr_inl (x₀ : V) {a : AmbientProduct P Q N} (ha : a ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀)
    (δq : TangentSpace (𝓡 s) a.2.1) :
    (mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (chartIncidenceMap (n := n) Φ ψ x₀) a
        ((0, (δq, 0)) : (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))))
        : EuclideanSpace ℝ (Fin n)) =
      - (mfderiv (𝓡 s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ ψ) a.2.1 δq
        : EuclideanSpace ℝ (Fin n)) := by
  have hι : HasMFDerivAt (𝓡 s) ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (fun q' : Q => ((a.1, (q', a.2.2)) : AmbientProduct P Q N)) a.2.1
      ((0 : (EuclideanSpace ℝ (Fin s)) →L[ℝ] (EuclideanSpace ℝ (Fin r))).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin s))).prod
          (0 : (EuclideanSpace ℝ (Fin s)) →L[ℝ] (EuclideanSpace ℝ (Fin N))))) :=
    (hasMFDerivAt_const _ _).prodMk ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _))
  have hcomp := (mdifferentiableAt_incidenceMap hΦ hψ hU x₀ ha).hasMFDerivAt.comp a.2.1 hι
  have hκψ : MDifferentiableAt (𝓡 s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ ψ) a.2.1 :=
    (mdifferentiableAt_extChartAt (I := 𝓡 n) (by rw [← extChartAt_source (𝓡 n)]; exact ha.2.1)).comp a.2.1
      ((hψ a.2.1).mdifferentiableAt (by simp))
  have hdirect : HasMFDerivAt (𝓡 s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (chartIncidenceMap (n := n) Φ ψ x₀ ∘ fun q' : Q => ((a.1, (q', a.2.2)) : AmbientProduct P Q N)) a.2.1
      (- mfderiv (𝓡 s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ ψ) a.2.1) := by
    have := (hasMFDerivAt_const (I := 𝓡 s) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (extChartAt (𝓡 n) x₀ (Φ (a.1, a.2.2))) a.2.1).sub hκψ.hasMFDerivAt
    rw [zero_sub] at this
    exact this
  have heq := hcomp.mfderiv.symm.trans hdirect.mfderiv
  exact congrArg (fun L : TangentSpace (𝓡 s) a.2.1 →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L δq) heq

include hΦ hψ in
omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡 s) ∞ Q] in
theorem mfderiv_incidenceMapRestrict (x₀ : V) (w : ↥(incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀)) :
    mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) w =
      mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (chartIncidenceMap (n := n) Φ ψ x₀) w.1 := by
  unfold incidenceMapRestrict
  exact mfderiv_comp_opens_subtype_val (f := chartIncidenceMap (n := n) Φ ψ x₀) _ (mdifferentiableAt_incidenceMap hΦ hψ hU x₀ w.2)

variable (hsub : ∀ p, ∀ b ∈ U, Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b' => Φ (p, b')) b))

set_option maxHeartbeats 1000000 in
include hΦ hψ hsub in
theorem sup_range_eq_top_of_notMem_criticalSet (x₀ : V) {k : ℕ}
    [RegularValueLevelSet.IsSmoothRegularValue ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) k
      (incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) 0]
    (z : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}))
    (hz : z ∉ CriticalValue.criticalSet (𝓡 k) (fun w : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) =>
      (w.1.1.2.2 : EuclideanSpace ℝ (Fin N)))) :
    LinearMap.range (mfderiv (𝓡 r) (𝓡 n) (fun p => Φ (p, z.1.1.2.2)) z.1.1.1).toLinearMap ⊔
      LinearMap.range (mfderiv (𝓡 s) (𝓡 n) ψ z.1.1.2.1).toLinearMap = ⊤ := by
  have ha : (z.1.1 : AmbientProduct P Q N) ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀ := z.1.2
  have hG : chartIncidenceMap (n := n) Φ ψ x₀ z.1.1 = 0 := z.2
  have heq : Φ (z.1.1.1, z.1.1.2.2) = ψ z.1.1.2.1 :=
    (extChartAt (𝓡 n) x₀).injOn ha.1 ha.2.1 (sub_eq_zero.1 hG)
  obtain ⟨D, hD⟩ : ∃ D : TangentSpace (𝓡 k) z →L[ℝ]
      (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))),
      D = mfderiv (𝓡 k) ((𝓡 r).prod ((𝓡 s).prod (𝓡 N)))
        (Subtype.val : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) → _) z := ⟨_, rfl⟩
  have hπ : HasMFDerivAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun w : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) =>
        (w.1.1.2.2 : EuclideanSpace ℝ (Fin N))) z
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin s)) (EuclideanSpace ℝ (Fin N))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin r))
          ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))))).comp D) := by
    have h1 : HasMFDerivAt ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (fun a : AmbientProduct P Q N => a.2.2) z.1.1
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin s)) (EuclideanSpace ℝ (Fin N))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin r))
            ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))))) :=
      (hasMFDerivAt_snd _).comp (z.1.1 : AmbientProduct P Q N) (hasMFDerivAt_snd _)
    have h2 := hasMFDerivAt_comp_opens_subtype_val (incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀) (x := z.1) h1
    have h3 := ((RegularValueLevelSet.contMDiff_val_preimage (I := (𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (e := k)
      (F := incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) (y := 0) z).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hD] at h3
    exact h2.comp z h3
  have hsurj : Surjective (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin s)) (EuclideanSpace ℝ (Fin N))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin r))
        ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))))).comp D) := by
    have : Surjective (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (fun w : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) =>
          (w.1.1.2.2 : EuclideanSpace ℝ (Fin N))) z) := by
      by_contra h; exact hz h
    rwa [hπ.mfderiv] at this
  have hker : ∀ ζ, (mfderiv ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (chartIncidenceMap (n := n) Φ ψ x₀) z.1.1 (D ζ) : EuclideanSpace ℝ (Fin n)) = 0 := by
    intro ζ
    have hmem : D ζ ∈ LinearMap.range D.toLinearMap := ⟨ζ, rfl⟩
    rw [hD, RegularValueLevelSet.range_mfderiv_subtype_val_eq_ker_mfderiv (I := (𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (e := k)
      (F := incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) (y := 0) z,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_incidenceMapRestrict hΦ hψ hU x₀] at hmem
    rw [hD]
    exact hmem
  set RA : TangentSpace (𝓡 r) z.1.1.1 →L[ℝ] (EuclideanSpace ℝ (Fin n)) :=
    mfderiv (𝓡 r) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ fun p' => Φ (p', z.1.1.2.2)) z.1.1.1
    with hRA
  set RB : TangentSpace (𝓡 s) z.1.1.2.1 →L[ℝ] (EuclideanSpace ℝ (Fin n)) :=
    mfderiv (𝓡 s) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀ ∘ ψ) z.1.1.2.1 with hRB
  set RC : (EuclideanSpace ℝ (Fin N)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) :=
    fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ fun b' => Φ (z.1.1.1, b')) z.1.1.2.2 with hRC
  have hC'surj : Surjective RC :=
    (surjective_mfderiv_iff_comp_extChartAt (mdifferentiableAt_family_param hΦ z.1.1.1 z.1.1.2.2) ha.1).1
      (hsub _ _ ha.2.2)
  have hlift : ∀ δb : EuclideanSpace ℝ (Fin N), ∃ (δp : TangentSpace (𝓡 r) z.1.1.1)
      (δq : TangentSpace (𝓡 s) z.1.1.2.1), RA δp + RC δb = RB δq := by
    intro δb
    obtain ⟨ζ, hζ⟩ := hsurj δb
    have hξb : (D ζ).2.2 = δb := hζ
    refine ⟨(D ζ).1, (D ζ).2.1, ?_⟩
    have h0 := hker ζ
    have hsplit : D ζ = (((D ζ).1, (0, 0)) :
          (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N)))) +
        ((((0, ((D ζ).2.1, 0)) :
          (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N)))) +
          (((0, (0, (D ζ).2.2)) :
            (EuclideanSpace ℝ (Fin r)) × ((EuclideanSpace ℝ (Fin s)) × (EuclideanSpace ℝ (Fin N))))))) := by
      ext <;> simp
    rw [hsplit, map_add, map_add] at h0
    rw [mfderiv_incidenceMap_inl hΦ hψ hU x₀ ha, mfderiv_incidenceMap_inr_inl hΦ hψ hU x₀ ha,
      mfderiv_incidenceMap_inr_inr hΦ hψ hU x₀ ha] at h0
    rw [hξb] at h0
    have h1 : RA (D ζ).1 + (-(RB (D ζ).2.1) + RC δb) = (0 : EuclideanSpace ℝ (Fin n)) := h0
    rw [eq_neg_of_add_eq_zero_left h1]
    abel
  have hAB' := sup_range_eq_top_of_surjective RA.toLinearMap RB.toLinearMap RC.toLinearMap hC'surj hlift
  rw [hRA, hRB] at hAB'
  have hslice : MDifferentiableAt (𝓡 r) (𝓡 n) (fun p' => Φ (p', z.1.1.2.2)) z.1.1.1 :=
    ((hΦ (z.1.1.1, z.1.1.2.2)).mdifferentiableAt (by simp)).comp z.1.1.1
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hψq : MDifferentiableAt (𝓡 s) (𝓡 n) ψ z.1.1.2.1 := (hψ z.1.1.2.1).mdifferentiableAt (by simp)
  have hx₁ : Φ (z.1.1.1, z.1.1.2.2) ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := by
    rw [← extChartAt_source (𝓡 n)]; exact ha.1
  have hx₂ : ψ z.1.1.2.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := by
    rw [← extChartAt_source (𝓡 n)]; exact ha.2.1
  rw [mfderiv_comp z.1.1.1 (mdifferentiableAt_extChartAt hx₁) hslice,
    mfderiv_comp z.1.1.2.1 (mdifferentiableAt_extChartAt hx₂) hψq] at hAB'
  exact sup_range_eq_top_of_comp_mfderiv_extChartAt heq ha.1 _ _ hAB'

end

section

variable (hΦ : ContMDiff ((𝓡 r).prod (𝓡 N)) (𝓡 n) ∞ Φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) (hU : IsOpen U)
  (hsub : ∀ p, ∀ b ∈ U, Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b' => Φ (p, b')) b))

def projectionCriticalValues (hn : n ≤ r + s + N) (x₀ : V) : Set (EuclideanSpace ℝ (Fin N)) :=
  let _inst := isSmoothRegularValue_incidenceMapRestrict hΦ hψ hU hsub hn x₀
  (fun w : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) =>
      (w.1.1.2.2 : EuclideanSpace ℝ (Fin N))) ''
    CriticalValue.criticalSet (𝓡 (r + s + N - n))
      (fun w : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) =>
        (w.1.1.2.2 : EuclideanSpace ℝ (Fin N)))

include hsub in
theorem volume_projectionCriticalValues_eq_zero [SecondCountableTopology P] [SecondCountableTopology Q] (hrs : r + s ≤ n)
    (hn : n ≤ r + s + N) (x₀ : V) :
    volume (projectionCriticalValues hΦ hψ hU hsub hn x₀) = 0 := by
  let _inst := isSmoothRegularValue_incidenceMapRestrict hΦ hψ hU hsub hn x₀
  have hπ : ContMDiff (𝓡 (r + s + N - n)) (𝓡 N) 1
      (fun w : ↥((incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) ⁻¹' {0}) =>
        (w.1.1.2.2 : EuclideanSpace ℝ (Fin N))) := by
    have h1 : ContMDiff ((𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (𝓡 N) ∞ (fun a : AmbientProduct P Q N => a.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    have h2 := (h1.comp (contMDiff_subtype_val (U := incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀))).comp
      (RegularValueLevelSet.contMDiff_val_preimage (I := (𝓡 r).prod ((𝓡 s).prod (𝓡 N))) (e := r + s + N - n)
        (F := incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀) (y := 0))
    exact h2.of_le (by simp)
  exact CriticalValue.volume_image_criticalSet_eq_zero hπ (by omega)

include hsub in
theorem mem_projectionCriticalValues (hn : n ≤ r + s + N) (x₀ : V) {b : EuclideanSpace ℝ (Fin N)} (hb : b ∈ U) {p : P} {q : Q}
    (hpq : Φ (p, b) = ψ q)
    (hq : ψ q ∈ (extChartAt (𝓡 n) x₀).source)
    (hnt : ¬ (LinearMap.range (mfderiv (𝓡 r) (𝓡 n) (fun p' => Φ (p', b)) p).toLinearMap ⊔
      LinearMap.range (mfderiv (𝓡 s) (𝓡 n) ψ q).toLinearMap = ⊤)) :
    b ∈ projectionCriticalValues hΦ hψ hU hsub hn x₀ := by
  let _inst := isSmoothRegularValue_incidenceMapRestrict hΦ hψ hU hsub hn x₀
  have ha : ((p, (q, b)) : AmbientProduct P Q N) ∈ incidenceChartDomain (n := n) hΦ.continuous hψ.continuous hU x₀ := ⟨hpq ▸ hq, hq, hb⟩
  have hG : incidenceMapRestrict (n := n) hΦ.continuous hψ.continuous hU x₀ ⟨(p, (q, b)), ha⟩ ∈
      ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
    simp [incidenceMapRestrict, chartIncidenceMap, hpq]
  refine ⟨⟨⟨(p, (q, b)), ha⟩, hG⟩, ?_, rfl⟩
  by_contra hz
  exact hnt (sup_range_eq_top_of_notMem_criticalSet hΦ hψ hU hsub x₀ ⟨⟨(p, (q, b)), ha⟩, hG⟩ hz)

include hΦ hψ hU hsub in
theorem volume_setOf_not_isTransverse_eq_zero [SecondCountableTopology P] [SecondCountableTopology Q]
    [SecondCountableTopology V]
    (hrs : r + s ≤ n) :
    volume {b ∈ U | ¬ IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) (fun p => Φ (p, b)) ψ} = 0 := by
  classical
  by_cases hn : n ≤ r + s + N
  swap
  · suffices h : {b ∈ U | ¬ IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) (fun p => Φ (p, b)) ψ} = ∅ by
      rw [h, measure_empty]
    refine eq_empty_iff_forall_notMem.2 fun b hb => hb.2 fun p q _ => ?_
    exfalso
    have hL := LinearMap.range_eq_top.2 (hsub p b hb.1)
    have hle := LinearMap.finrank_range_le (mfderiv (𝓡 N) (𝓡 n) (fun b' => Φ (p, b')) b).toLinearMap
    rw [hL, finrank_top] at hle
    have h1 : Module.finrank ℝ (TangentSpace (𝓡 n) (Φ (p, b))) = n := finrank_euclideanSpace_fin
    have h2 : Module.finrank ℝ (TangentSpace (𝓡 N) b) = N := finrank_euclideanSpace_fin
    omega
  obtain ⟨Dc, hDc, hcov⟩ : ∃ Dc : Set V, Dc.Countable ∧
      ⋃ x ∈ Dc, (chartAt (EuclideanSpace ℝ (Fin n)) x).source = univ :=
    TopologicalSpace.countable_cover_nhds fun x =>
      (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
  have hsubset : {b ∈ U | ¬ IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) (fun p => Φ (p, b)) ψ} ⊆
      ⋃ x₀ ∈ Dc, projectionCriticalValues hΦ hψ hU hsub hn x₀ := by
    rintro b ⟨hbU, hnt⟩
    simp only [IsTransverse, not_forall] at hnt
    obtain ⟨p, q, hpq, hnt⟩ := hnt
    have hx : ψ q ∈ ⋃ x ∈ Dc, (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by rw [hcov]; exact mem_univ _
    obtain ⟨x₀, hx₀, hqx₀⟩ := mem_iUnion₂.1 hx
    refine mem_iUnion₂.2 ⟨x₀, hx₀, mem_projectionCriticalValues hΦ hψ hU hsub hn x₀ hbU hpq ?_ hnt⟩
    rwa [extChartAt_source]
  exact measure_mono_null hsubset
    ((measure_biUnion_null_iff hDc).2 fun x₀ _ => volume_projectionCriticalValues_eq_zero hΦ hψ hU hsub hrs hn x₀)

include hΦ hψ hU hsub in
theorem exists_mem_isTransverse [SecondCountableTopology P] [SecondCountableTopology Q] [SecondCountableTopology V]
    (hrs : r + s ≤ n) (hne : U.Nonempty) :
    ∃ b ∈ U, IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) (fun p => Φ (p, b)) ψ := by
  by_contra h
  push Not at h
  have hU0 : volume U = 0 := by
    have := volume_setOf_not_isTransverse_eq_zero hΦ hψ hU hsub hrs
    rwa [show {b ∈ U | ¬ IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) (fun p => Φ (p, b)) ψ} = U from
      Set.ext fun b => ⟨fun hb => hb.1, fun hb => ⟨hb, h b hb⟩⟩] at this
  exact (hU.measure_pos volume hne).ne' hU0

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ParametricTransversality
