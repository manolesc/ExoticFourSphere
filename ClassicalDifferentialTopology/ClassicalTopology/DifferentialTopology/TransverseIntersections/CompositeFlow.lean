import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.VectorFieldFlowIsotopy
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.SpanningVectorFields
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Filter Function Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {n : ℕ} {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
  [IsManifold (𝓡 n) ∞ V] [T2Space V] [CompactSpace V]

section

variable (X : (v : V) → TangentSpace (𝓡 n) v)
  (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun v => (⟨v, X v⟩ : TangentBundle (𝓡 n) V)))
include hX

omit [T2Space V] [CompactSpace V] in
theorem contMDiff_tangent_const_smul (c : ℝ) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun v => (⟨v, (c • X) v⟩ : TangentBundle (𝓡 n) V)) :=
  hX.const_smul_section

theorem flow_const_smul (c t : ℝ) (v : V) :
    flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (c • X) (contMDiff_tangent_const_smul X hX c)) t v =
      flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace X hX) (t * c) v := by
  have hγ : IsMIntegralCurve (fun s => flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace X hX) (s * c) v) (c • X) := by
    have := (isMIntegralCurve_flow (hc := SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace X hX) v).comp_mul c
    simpa [Function.comp_def] using this
  have h := eq_flow_of_isMIntegralCurve (hc := SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (c • X) (contMDiff_tangent_const_smul X hX c))
    ((contMDiff_tangent_const_smul X hX c).of_le (by simp)) hγ t
  simpa [flow_zero] using h.symm

end

section

variable {N : ℕ} (X : Fin N → (v : V) → TangentSpace (𝓡 n) v)
  (hX : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun v => (⟨v, X i v⟩ : TangentBundle (𝓡 n) V)))

def multiFlowOfList (L : List (Fin N)) (b : EuclideanSpace ℝ (Fin N)) (v : V) : V :=
  L.foldr (fun i w => flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) (b i) w) v

def multiFlow (b : EuclideanSpace ℝ (Fin N)) (v : V) : V := multiFlowOfList X hX (List.finRange N) b v

@[simp] theorem multiFlowOfList_nil (b : EuclideanSpace ℝ (Fin N)) (v : V) : multiFlowOfList X hX [] b v = v := rfl

theorem multiFlowOfList_cons (i : Fin N) (L : List (Fin N)) (b : EuclideanSpace ℝ (Fin N)) (v : V) :
    multiFlowOfList X hX (i :: L) b v = flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) (b i) (multiFlowOfList X hX L b v) := rfl

theorem contMDiff_multiFlowOfList (L : List (Fin N)) :
    ContMDiff ((𝓡 n).prod (𝓡 N)) (𝓡 n) ∞ (fun vb : V × EuclideanSpace ℝ (Fin N) => multiFlowOfList X hX L vb.2 vb.1) := by
  induction L with
  | nil => exact contMDiff_fst
  | cons i L ih =>
    have hfl := contMDiff_flow_uncurry (hc := SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) (hX i) (by simp)
    have hbi : ContMDiff ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, ℝ) ∞ (fun vb : V × EuclideanSpace ℝ (Fin N) => vb.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).contMDiff.comp contMDiff_snd
    exact hfl.comp (hbi.prodMk ih)

theorem contMDiff_multiFlow :
    ContMDiff ((𝓡 n).prod (𝓡 N)) (𝓡 n) ∞ (fun vb : V × EuclideanSpace ℝ (Fin N) => multiFlow X hX vb.2 vb.1) :=
  contMDiff_multiFlowOfList X hX _

theorem contMDiff_multiFlow_right (v : V) : ContMDiff (𝓡 N) (𝓡 n) ∞ (fun b => multiFlow X hX b v) :=
  (contMDiff_multiFlow X hX).comp (contMDiff_const.prodMk contMDiff_id)

theorem multiFlowOfList_eq_self_of_forall_eq_zero (L : List (Fin N)) {b : EuclideanSpace ℝ (Fin N)} (hb : ∀ i ∈ L, b i = 0) (v : V) :
    multiFlowOfList X hX L b v = v := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [multiFlowOfList_cons, hb i (List.mem_cons_self), flow_zero, ih fun j hj => hb j (List.mem_cons_of_mem _ hj)]

@[simp] theorem multiFlow_zero (v : V) : multiFlow X hX 0 v = v :=
  multiFlowOfList_eq_self_of_forall_eq_zero X hX _ (fun _ _ => rfl) v

def multiFlowDiffeotopyOfList (L : List (Fin N)) (b : EuclideanSpace ℝ (Fin N)) : SmoothIdentityIsotopy n V :=
  L.foldr (fun i H => H.trans (SmoothIdentityIsotopy.ofVectorField ((b i) • X i) (contMDiff_tangent_const_smul (X i) (hX i) (b i))))
    SmoothIdentityIsotopy.refl

def multiFlowDiffeotopy (b : EuclideanSpace ℝ (Fin N)) : SmoothIdentityIsotopy n V :=
  multiFlowDiffeotopyOfList X hX (List.finRange N) b

theorem multiFlowDiffeotopyOfList_apply (L : List (Fin N)) (b : EuclideanSpace ℝ (Fin N)) (t : ℝ) (v : V) :
    (multiFlowDiffeotopyOfList X hX L b).toFun t v = multiFlowOfList X hX L (t • b) v := by
  induction L generalizing v with
  | nil => rfl
  | cons i L ih =>
    change (SmoothIdentityIsotopy.ofVectorField ((b i) • X i) (contMDiff_tangent_const_smul (X i) (hX i) (b i))).toFun t
      ((multiFlowDiffeotopyOfList X hX L b).toFun t v) = _
    rw [ih, multiFlowOfList_cons, SmoothIdentityIsotopy.ofVectorField_apply, flow_const_smul (X i) (hX i)]
    simp

theorem multiFlowDiffeotopy_one (b : EuclideanSpace ℝ (Fin N)) (v : V) :
    (multiFlowDiffeotopy X hX b).toFun 1 v = multiFlow X hX b v := by
  rw [multiFlowDiffeotopy, multiFlowDiffeotopyOfList_apply, one_smul]; rfl

theorem multiFlow_single (i : Fin N) (t : ℝ) (v : V) :
    multiFlow X hX (EuclideanSpace.single i t) v = flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) t v := by
  classical
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem (List.mem_finRange i)
  have hnd : (L₁ ++ i :: L₂).Nodup := hL ▸ List.nodup_finRange N
  rw [List.nodup_append] at hnd
  have h1 : i ∉ L₁ := fun h => hnd.2.2 i h i List.mem_cons_self rfl
  have h2 : i ∉ L₂ := (List.nodup_cons.1 hnd.2.1).1
  have hz : ∀ j, j ≠ i → (EuclideanSpace.single i t : EuclideanSpace ℝ (Fin N)) j = 0 := fun j hj => by simp [hj]
  have hpeel : ∀ (L : List (Fin N)) (w : V), i ∉ L → multiFlowOfList X hX L (EuclideanSpace.single i t) w = w :=
    fun L w hL' => multiFlowOfList_eq_self_of_forall_eq_zero X hX L (fun j hj => hz j (fun h => hL' (h ▸ hj))) w
  have key : ∀ L : List (Fin N), i ∉ L →
      multiFlowOfList X hX (L ++ i :: L₂) (EuclideanSpace.single i t) v = flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) t v := by
    intro L hLi
    induction L with
    | nil => rw [List.nil_append, multiFlowOfList_cons, hpeel L₂ v h2]; simp
    | cons j L ih =>
      have hj : j ≠ i := fun h => hLi (h ▸ List.mem_cons_self)
      rw [List.cons_append, multiFlowOfList_cons, hz j hj, flow_zero]
      exact ih fun h => hLi (List.mem_cons_of_mem _ h)
  unfold multiFlow
  rw [hL]
  exact key L₁ h1

theorem mdifferentiableAt_multiFlow_right (v : V) (b : EuclideanSpace ℝ (Fin N)) :
    MDifferentiableAt (𝓡 N) (𝓡 n) (fun b => multiFlow X hX b v) b :=
  (contMDiff_multiFlow_right X hX v b).mdifferentiableAt (by simp)

theorem mfderiv_multiFlow_zero_single (i : Fin N) (v : V) :
    mfderiv (𝓡 N) (𝓡 n) (fun b => multiFlow X hX b v) 0 (EuclideanSpace.single i 1) = X i v := by
  set ℓ : ℝ → EuclideanSpace ℝ (Fin N) := fun t => t • EuclideanSpace.single i (1 : ℝ) with hℓ
  have hℓ' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 N) ℓ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).hasMFDerivAt
  have hℓ0 : ℓ 0 = 0 := by simp [hℓ]
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) ((fun b => multiFlow X hX b v) ∘ ℓ) 0
      ((mfderiv (𝓡 N) (𝓡 n) (fun b => multiFlow X hX b v) 0).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))) := by
    have := (mdifferentiableAt_multiFlow_right X hX v (ℓ 0)).hasMFDerivAt.comp 0 hℓ'
    rwa [hℓ0] at this
  have hcurve : (fun b => multiFlow X hX b v) ∘ ℓ = fun t => flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) t v := by
    funext t
    simp only [Function.comp_apply, hℓ]
    rw [show t • EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single i t by
      ext j; by_cases h : j = i <;> simp [h]]
    exact multiFlow_single X hX i t v
  have hflow := (isMIntegralCurve_flow (hc := SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (X i) (hX i)) v) 0
  rw [hcurve] at hcomp
  have heq := hcomp.mfderiv.symm.trans hflow.mfderiv
  have := congrArg (fun L : ℝ →L[ℝ] _ => L 1) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at this
  rw [this, flow_zero]
  change ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • X i v = X i v
  simp

theorem surjective_mfderiv_multiFlow_zero (hspan : ∀ v, Submodule.span ℝ (Set.range fun i => X i v) = ⊤) (v : V) :
    Function.Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b => multiFlow X hX b v) 0) := by
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] TangentSpace (𝓡 n) v :=
    (mfderiv (𝓡 N) (𝓡 n) (fun b => multiFlow X hX b v) 0).toLinearMap
  suffices h : LinearMap.range L = ⊤ from LinearMap.range_eq_top.1 h
  rw [eq_top_iff, ← hspan v, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨EuclideanSpace.single i 1, mfderiv_multiFlow_zero_single X hX i v⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
