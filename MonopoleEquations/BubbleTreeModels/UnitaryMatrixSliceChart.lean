import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryMatrixSliceChart

theorem exists_openPartialHomeomorph_of_injective_fderiv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (F : X → X) (hF : ContDiff ℝ ∞ F) (a : X) (ha : Function.Injective (fderiv ℝ F a)) :
    ∃ h : OpenPartialHomeomorph X X, (⇑h = F) ∧ a ∈ h.source ∧ ContDiffOn ℝ ∞ h.symm h.target := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have key : ∀ x, Function.Injective (fderiv ℝ F x) →
      ∃ f' : X ≃L[ℝ] X, HasFDerivAt F (f' : X →L[ℝ] X) x := by
    intro x hx
    refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap hx).toContinuousLinearEquiv, ?_⟩
    have h1 : HasFDerivAt F (fderiv ℝ F x) x :=
      ((hF.differentiable (by simp)) x).hasFDerivAt
    convert h1 using 1
    ext v; simp
  obtain ⟨f', hf'⟩ := key a ha
  have hV : IsOpen {x | Function.Injective (fderiv ℝ F x)} :=
    ContinuousLinearMap.isOpen_injective.preimage (hF.continuous_fderiv (by simp))
  let h0 := hF.contDiffAt.toOpenPartialHomeomorph F hf' (by simp)
  refine ⟨h0.restrOpen _ hV, rfl, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp), ha⟩
  · intro y hy
    have hs := (h0.restrOpen _ hV).map_target hy
    rw [OpenPartialHomeomorph.restrOpen_source] at hs
    obtain ⟨g', hg'⟩ := key _ hs.2
    exact ((h0.restrOpen _ hV).contDiffAt_symm hy hg' hF.contDiffAt).contDiffWithinAt

theorem mem_unitary_of_star_mul_self {r : ℕ} {g : StandardInnerSpaceEnd r} (h : star g * g = 1) : g ∈ unitary (StandardInnerSpaceEnd r) := by
  have : IsArtinianRing (StandardInnerSpaceEnd r) := IsArtinianRing.of_finite ℝ (StandardInnerSpaceEnd r)
  exact ⟨h, mul_eq_one_comm.mp h⟩

theorem isCompact_unitary (r : ℕ) : IsCompact (unitary (StandardInnerSpaceEnd r) : Set (StandardInnerSpaceEnd r)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
  refine (isBounded_closedBall (x := (0 : StandardInnerSpaceEnd r)) (r := ‖(1 : StandardInnerSpaceEnd r)‖)).subset ?_
  intro g hg
  have := CStarRing.norm_mem_unitary_mul (1 : StandardInnerSpaceEnd r) hg
  simp only [mul_one] at this
  simp [this]

theorem contDiff_star (r : ℕ) : ContDiff ℝ ∞ (fun g : StandardInnerSpaceEnd r => star g) :=
  (starL' ℝ : StandardInnerSpaceEnd r ≃L[ℝ] StandardInnerSpaceEnd r).contDiff

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E)

def IsOrbitNormal (e₀ v : E) : Prop := ∀ ξ : StandardInnerSpaceEnd r, star ξ = -ξ → ⟪fderiv ℝ R.toFun 1 ξ e₀, v⟫ = 0

theorem toFun_mul_apply (g h : StandardInnerSpaceEnd r) (e : E) : R.toFun (g * h) e = R.toFun g (R.toFun h e) := by
  rw [R.map_mul]; rfl

theorem toFun_one_apply (e : E) : R.toFun 1 e = e := by rw [R.map_one]; rfl

theorem toFun_star_apply_toFun_apply {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (e : E) :
    R.toFun (star g) (R.toFun g e) = e := by
  rw [← toFun_mul_apply, hg.1, toFun_one_apply]

theorem toFun_apply_toFun_star_apply {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (e : E) :
    R.toFun g (R.toFun (star g) e) = e := by
  rw [← toFun_mul_apply, hg.2, toFun_one_apply]

theorem inner_toFun_apply_toFun_apply {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (x y : E) :
    ⟪R.toFun g x, R.toFun g y⟫ = ⟪x, y⟫ :=
  (LinearIsometry.mk (R.toFun g).toLinearMap (R.norm_map_of_mem_unitary g hg)).inner_map_map x y

theorem fderiv_toFun_one_star_mul_mul {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (ξ : StandardInnerSpaceEnd r) :
    fderiv ℝ R.toFun 1 (star g * ξ * g) = R.toFun (star g) * fderiv ℝ R.toFun 1 ξ * R.toFun g := by
  have hd : HasFDerivAt R.toFun (fderiv ℝ R.toFun 1) 1 := (R.contDiff.differentiable (by simp) 1).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add (1 : StandardInnerSpaceEnd r)
  have h2 : HasDerivAt (fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • (star g * ξ * g)) (star g * ξ * g) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (star g * ξ * g)).const_add (1 : StandardInnerSpaceEnd r)
  have h3 := hd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h4 := hd.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have h5 := (h3.const_mul (R.toFun (star g))).mul_const (R.toFun g)
  have he : (R.toFun ∘ fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • (star g * ξ * g)) =
      fun y => R.toFun (star g) * (R.toFun ∘ fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • ξ) y * R.toFun g := by
    funext t
    simp only [Function.comp]
    rw [← R.map_mul, ← R.map_mul]
    congr 1
    simp [mul_add, add_mul, hg.1]
  rw [he] at h4
  exact h4.unique h5

theorem isOrbitNormal_toFun_apply {e₀ v : E} {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (h0 : R.toFun g e₀ = e₀)
    (hv : IsOrbitNormal R e₀ v) : IsOrbitNormal R e₀ (R.toFun g v) := by
  intro ξ hξ
  have h := hv (star g * ξ * g) (by simp [hξ, mul_assoc])
  rw [fderiv_toFun_one_star_mul_mul R hg] at h
  simp only [mul_apply_eq_comp, h0] at h
  rw [← inner_toFun_apply_toFun_apply R hg, toFun_apply_toFun_star_apply R hg] at h
  exact h

theorem exists_skew_map_eq_zero_iff_isOrbitNormal [FiniteDimensional ℝ E] {e₀ : E} (hf : R.HasDiscreteStabilizer e₀) :
    ∃ A : E →L[ℝ] StandardInnerSpaceEnd r, (∀ v, star (A v) = -A v) ∧ ∀ v, A v = 0 ↔ IsOrbitNormal R e₀ v := by
  let K : Submodule ℝ (StandardInnerSpaceEnd r) :=
    { carrier := {ξ | star ξ = -ξ}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq] at *
        rw [star_add, ha, hb, neg_add]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [mem_ofPred_eq] at *
        rw [star_smul, ha]; simp }
  let L : K →ₗ[ℝ] E :=
    ((ContinuousLinearMap.apply ℝ E e₀).toLinearMap ∘ₗ (fderiv ℝ R.toFun 1).toLinearMap) ∘ₗ K.subtype
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ξ h
    exact Subtype.ext (hf ξ ξ.2 h)
  let q := LinearEquiv.ofInjective L hi
  let A : E →ₗ[ℝ] StandardInnerSpaceEnd r := K.subtype ∘ₗ q.symm.toLinearMap ∘ₗ
    (LinearMap.range L).orthogonalProjectionOnto.toLinearMap
  have hA : ∀ v, A v = (q.symm ((LinearMap.range L).orthogonalProjectionOnto v) : K) := fun _ => rfl
  refine ⟨LinearMap.toContinuousLinearMap A, fun v => ?_, fun v => ?_⟩
  · exact (q.symm ((LinearMap.range L).orthogonalProjectionOnto v)).2
  · rw [LinearMap.coe_toContinuousLinearMap', hA, Submodule.coe_eq_zero, q.symm.map_eq_zero_iff,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
    constructor
    · intro h ξ hξ
      exact h _ ⟨⟨ξ, hξ⟩, rfl⟩
    · rintro h _ ⟨ξ, rfl⟩
      exact h ξ ξ.2

def sliceChartMap (A : E →L[ℝ] StandardInnerSpaceEnd r) (e₀ : E) (p : StandardInnerSpaceEnd r × E) : StandardInnerSpaceEnd r × E :=
  (star p.1 * p.1 + A (p.2 - e₀), R.toFun p.1 p.2)

theorem contDiff_sliceChartMap (A : E →L[ℝ] StandardInnerSpaceEnd r) (e₀ : E) : ContDiff ℝ ∞ (sliceChartMap R A e₀) := by
  unfold sliceChartMap
  refine ContDiff.prodMk ?_ ((R.contDiff.comp contDiff_fst).clm_apply contDiff_snd)
  exact (((contDiff_star r).comp contDiff_fst).mul contDiff_fst).add
    (A.contDiff.comp (contDiff_snd.sub contDiff_const))

theorem skew_eq_zero_of_add_eq_selfAdjoint {s a : StandardInnerSpaceEnd r} (hs : star s = s) (ha : star a = -a) {c : StandardInnerSpaceEnd r} (hc : star c = c)
    (h : s + a = c) : a = 0 := by
  have h2 := congrArg star h
  rw [star_add, hs, ha, hc, ← h] at h2
  have h3 : (2 : ℝ) • a = 0 := by
    rw [two_smul]
    have := add_left_cancel h2
    nth_rewrite 1 [← this]
    simp
  simpa using h3

theorem fderiv_sliceChartMap_apply (A : E →L[ℝ] StandardInnerSpaceEnd r) (e₀ : E) (ξ : StandardInnerSpaceEnd r) (v : E) :
    fderiv ℝ (sliceChartMap R A e₀) (1, e₀) (ξ, v) = (star ξ + ξ + A v, fderiv ℝ R.toFun 1 ξ e₀ + v) := by
  have hd : HasFDerivAt R.toFun (fderiv ℝ R.toFun 1) 1 := (R.contDiff.differentiable (by simp) 1).hasFDerivAt
  have hP : HasFDerivAt (sliceChartMap R A e₀) (fderiv ℝ (sliceChartMap R A e₀) (1, e₀)) (1, e₀) :=
    ((contDiff_sliceChartMap R A e₀).differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add (1 : StandardInnerSpaceEnd r)
  have h1' : HasDerivAt (fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • star ξ) (star ξ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (star ξ)).const_add (1 : StandardInnerSpaceEnd r)
  have h2 : HasDerivAt (fun t : ℝ => e₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add e₀
  have h2' : HasDerivAt (fun t : ℝ => t • A v) (A v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A v))
  have h3 := hP.comp_hasDerivAt_of_eq (0 : ℝ) (h1.prodMk h2) (by simp)
  have h4 := (hd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).clm_apply h2
  have h5 := ((h1'.fun_mul h1).fun_add h2').prodMk h4
  have he : (sliceChartMap R A e₀ ∘ fun t : ℝ => ((1 : StandardInnerSpaceEnd r) + t • ξ, e₀ + t • v)) =
      fun t : ℝ => (((1 : StandardInnerSpaceEnd r) + t • star ξ) * (1 + t • ξ) + t • A v,
        (R.toFun ∘ fun t : ℝ => (1 : StandardInnerSpaceEnd r) + t • ξ) t (e₀ + t • v)) := by
    funext t
    simp [sliceChartMap]
  rw [he] at h3
  rw [h3.unique h5]
  simp [R.map_one]

theorem injective_fderiv_sliceChartMap {e₀ : E} (hf : R.HasDiscreteStabilizer e₀) (A : E →L[ℝ] StandardInnerSpaceEnd r) (h1 : ∀ v, star (A v) = -A v)
    (h2 : ∀ v, A v = 0 ↔ IsOrbitNormal R e₀ v) :
    Function.Injective (fderiv ℝ (sliceChartMap R A e₀) (1, e₀)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨ξ, v⟩ h
  rw [fderiv_sliceChartMap_apply, Prod.mk_eq_zero] at h
  have ha : A v = 0 := skew_eq_zero_of_add_eq_selfAdjoint (by simp [add_comm]) (h1 v) (star_zero _) h.1
  have hξ : star ξ = -ξ := by
    have := h.1
    rw [ha, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hn := (h2 v).1 ha ξ hξ
  have h3 : fderiv ℝ R.toFun 1 ξ e₀ = -v := eq_neg_of_add_eq_zero_left h.2
  have hv : v = 0 := by
    rw [h3, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at hn
    exact hn
  rw [hv, neg_zero] at h3
  rw [hf ξ hξ h3, hv]; rfl

theorem sliceChartMap_eq_one_iff {e₀ : E} (A : E →L[ℝ] StandardInnerSpaceEnd r) (h1 : ∀ v, star (A v) = -A v) (g : StandardInnerSpaceEnd r) (x e : E) :
    sliceChartMap R A e₀ (g, x) = (1, e) ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ A (x - e₀) = 0 ∧ R.toFun g x = e := by
  unfold sliceChartMap
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨a, b⟩
    have ha : A (x - e₀) = 0 := skew_eq_zero_of_add_eq_selfAdjoint (by simp) (h1 _) (star_one _) a
    simp only [ha, add_zero] at a
    exact ⟨mem_unitary_of_star_mul_self a, ha, b⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by simp only [b, add_zero]; exact a.1, c⟩

end UnitaryMatrixSliceChart
end MonopoleEquations
