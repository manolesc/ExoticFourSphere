import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LensVectorFieldModel
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.CompositeFlow
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormMapDeriv
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ImmersionOfInjectiveDerivative
import Mathlib.Geometry.Manifold.SmoothEmbedding
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Metric Topology Function Filter
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.DiscEmbedding

open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LensVectorFieldModel ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

variable {n p q : ℕ} {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
  [IsManifold (𝓡 n) ∞ V] [CompactSpace V] [T2Space V]

def appendCoords (c : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (p + q)) :=
  (EuclideanSpace.equiv (Fin (p + q)) ℝ).symm (Fin.append (c.1 : Fin p → ℝ) (c.2 : Fin q → ℝ))

lemma appendCoords_apply_castAdd (c : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    appendCoords c (Fin.castAdd q i) = c.1 i := by simp [appendCoords]
lemma appendCoords_apply_natAdd (c : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    appendCoords c (Fin.natAdd p j) = c.2 j := by simp [appendCoords]
@[simp] lemma appendCoords_zero : appendCoords ((0, 0) : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) = 0 := by
  ext i; simp only [appendCoords, PiLp.zero_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

def appendCoordsCLM : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] EuclideanSpace ℝ (Fin (p + q)) :=
  LinearMap.toContinuousLinearMap
    { toFun := appendCoords
      map_add' := fun c c' => by
        ext i; simp only [appendCoords, PiLp.add_apply]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun r c => by
        ext i; simp only [appendCoords, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp }

@[simp] lemma appendCoordsCLM_apply (c : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : appendCoordsCLM c = appendCoords c := rfl

lemma contDiff_appendCoords : ContDiff ℝ ∞ (appendCoords : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → _) := appendCoordsCLM.contDiff

lemma appendCoords_injective : Injective (appendCoords : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → _) := by
  intro c c' h
  refine Prod.ext ?_ ?_ <;> ext i
  · simpa [appendCoords_apply_castAdd] using congrArg (fun v => v (Fin.castAdd q i)) h
  · simpa [appendCoords_apply_natAdd] using congrArg (fun v => v (Fin.natAdd p i)) h

variable (n p q V) in
structure DiscFrameData where
  disc : EuclideanSpace ℝ (Fin 2) → V
  discDomain : Set (EuclideanSpace ℝ (Fin 2))
  isOpen_discDomain : IsOpen discDomain
  parabolicLens_subset : parabolicLens ⊆ discDomain
  contMDiffOn_disc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 n) ∞ disc discDomain
  injOn_disc : InjOn disc parabolicLens
  frameField : Fin (p + q) → (v : V) → TangentSpace (𝓡 n) v
  contMDiff_frameField : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun v => (⟨v, frameField i v⟩ : TangentBundle (𝓡 n) V))
  dim_eq : n = 2 + (p + q)
  linearIndependent_frame : ∀ w ∈ parabolicLens, LinearIndependent ℝ
    (Fin.append (fun i : Fin 2 => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 n) disc w (EuclideanSpace.single i (1 : ℝ))) (fun i => frameField i (disc w)) :
      Fin (2 + (p + q)) → TangentSpace (𝓡 n) (disc w))

namespace DiscFrameData

variable (Φ : DiscFrameData n p q V)

def discFlowMap (z : ModelSpace p q) : V := multiFlow Φ.frameField Φ.contMDiff_frameField (appendCoords z.2) (Φ.disc z.1)

@[simp] lemma discFlowMap_mk_zero_zero (w : EuclideanSpace ℝ (Fin 2)) : Φ.discFlowMap (w, 0, 0) = Φ.disc w := by
  simp [discFlowMap]

def productDomain : Set (ModelSpace p q) := Φ.discDomain ×ˢ univ

omit [CompactSpace V] [T2Space V] in
lemma isOpen_productDomain : IsOpen Φ.productDomain := Φ.isOpen_discDomain.prod isOpen_univ

omit [CompactSpace V] [T2Space V] in
lemma contMDiffOn_disc_prod_appendCoords : ContMDiffOn 𝓘(ℝ, ModelSpace p q) ((𝓡 n).prod (𝓡 (p + q))) ∞
    (fun z : ModelSpace p q => (Φ.disc z.1, appendCoords z.2)) Φ.productDomain := by
  refine ContMDiffOn.prodMk ?_ ?_
  · exact Φ.contMDiffOn_disc.comp (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn fun z hz => hz.1
  · exact ((contMDiff_iff_contDiff.2 (contDiff_appendCoords.comp contDiff_snd)).contMDiffOn : ContMDiffOn 𝓘(ℝ, ModelSpace p q) (𝓡 (p + q)) ∞ _ Φ.productDomain)

theorem contMDiffOn_discFlowMap : ContMDiffOn 𝓘(ℝ, ModelSpace p q) (𝓡 n) ∞ Φ.discFlowMap Φ.productDomain :=
  (contMDiff_multiFlow Φ.frameField Φ.contMDiff_frameField).comp_contMDiffOn Φ.contMDiffOn_disc_prod_appendCoords

theorem contMDiffAt_discFlowMap {z : ModelSpace p q} (hz : z.1 ∈ Φ.discDomain) : ContMDiffAt 𝓘(ℝ, ModelSpace p q) (𝓡 n) ∞ Φ.discFlowMap z :=
  (Φ.contMDiffOn_discFlowMap z ⟨hz, mem_univ _⟩).contMDiffAt (Φ.isOpen_productDomain.mem_nhds ⟨hz, mem_univ _⟩)

end DiscFrameData

namespace DiscFrameData

variable (Φ : DiscFrameData n p q V)

def discDeriv (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 n) Φ.disc w

def frameFieldAt (i : Fin (p + q)) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) := Φ.frameField i (Φ.disc w)

def frameMap (w : EuclideanSpace ℝ (Fin 2)) : ModelSpace p q →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Φ.discDeriv w).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) _) +
    ∑ i : Fin (p + q), ((EuclideanSpace.proj i).comp (appendCoordsCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _))).smulRight (Φ.frameFieldAt i w)

omit [CompactSpace V] [T2Space V] in
lemma frameMap_apply (w : EuclideanSpace ℝ (Fin 2)) (ζ : ModelSpace p q) :
    Φ.frameMap w ζ = Φ.discDeriv w ζ.1 + ∑ i : Fin (p + q), (appendCoords ζ.2) i • Φ.frameFieldAt i w := by
  simp [frameMap]

lemma mfderiv_multiFlow_zero_apply (v : V) (c : EuclideanSpace ℝ (Fin (p + q))) :
    mfderiv (𝓡 (p + q)) (𝓡 n) (fun c => multiFlow Φ.frameField Φ.contMDiff_frameField c v) 0 c = ∑ i, c i • Φ.frameField i v := by
  have hc : c = ∑ i, c i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin (p + q)) ℝ).sum_repr c).symm
  set L := mfderiv (𝓡 (p + q)) (𝓡 n) (fun c => multiFlow Φ.frameField Φ.contMDiff_frameField c v) 0 with hL
  have hLi : ∀ i, L (EuclideanSpace.single i 1) = Φ.frameField i v := fun i => mfderiv_multiFlow_zero_single Φ.frameField Φ.contMDiff_frameField i v
  calc L c = L (∑ i, c i • EuclideanSpace.single i (1 : ℝ)) := by rw [← hc]
    _ = ∑ i, c i • L (EuclideanSpace.single i (1 : ℝ)) := by simp only [map_sum, map_smul]
    _ = ∑ i, c i • Φ.frameField i v := by simp only [hLi]

theorem hasMFDerivAt_discFlowMap {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Φ.discDomain) :
    HasMFDerivAt 𝓘(ℝ, ModelSpace p q) (𝓡 n) Φ.discFlowMap ((w, 0, 0) : ModelSpace p q) (Φ.frameMap w) := by
  let g : ModelSpace p q → V × EuclideanSpace ℝ (Fin (p + q)) := fun z => (Φ.disc z.1, appendCoords z.2)
  let m : V × EuclideanSpace ℝ (Fin (p + q)) → V := fun vc => multiFlow Φ.frameField Φ.contMDiff_frameField vc.2 vc.1
  have hΘ : Φ.discFlowMap = m ∘ g := rfl
  have hDd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 n) Φ.disc w :=
    ((Φ.contMDiffOn_disc w hw).contMDiffAt (Φ.isOpen_discDomain.mem_nhds hw)).mdifferentiableAt (by simp)
  have hfst : HasMFDerivAt 𝓘(ℝ, ModelSpace p q) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun z : ModelSpace p q => z.1) ((w, 0, 0) : ModelSpace p q)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :=
    hasFDerivAt_fst.hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℝ, ModelSpace p q) (𝓡 (p + q)) (fun z : ModelSpace p q => appendCoords z.2) ((w, 0, 0) : ModelSpace p q)
      (appendCoordsCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))) :=
    (appendCoordsCLM.hasFDerivAt.comp _ hasFDerivAt_snd).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ, ModelSpace p q) ((𝓡 n).prod (𝓡 (p + q))) g ((w, 0, 0) : ModelSpace p q)
      (((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 n) Φ.disc w).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) _)).prod
        (appendCoordsCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _))) :=
    (hDd.hasMFDerivAt.comp _ hfst).prodMk hsnd
  have hm : MDifferentiableAt ((𝓡 n).prod (𝓡 (p + q))) (𝓡 n) m (g (w, 0, 0)) :=
    (contMDiff_multiFlow Φ.frameField Φ.contMDiff_frameField (g (w, 0, 0))).mdifferentiableAt (by simp)
  have hg2 : (g ((w, 0, 0) : ModelSpace p q)).2 = 0 := appendCoords_zero
  have hcomp := hm.hasMFDerivAt.comp ((w, 0, 0) : ModelSpace p q) hg
  rw [hΘ]
  refine hcomp.congr_mfderiv ?_
  ext ζ
  change mfderiv ((𝓡 n).prod (𝓡 (p + q))) (𝓡 n) m (g (w, 0, 0)) (Φ.discDeriv w ζ.1, appendCoords ζ.2) = Φ.frameMap w ζ
  rw [mfderiv_prod_eq_add_apply hm, frameMap_apply]
  have h1 : (fun v : V => m (v, (g ((w, 0, 0) : ModelSpace p q)).2)) = id := by
    funext v; rw [hg2]; exact multiFlow_zero Φ.frameField Φ.contMDiff_frameField v
  have h2 : mfderiv (𝓡 (p + q)) (𝓡 n) (fun c => m ((g ((w, 0, 0) : ModelSpace p q)).1, c)) (g ((w, 0, 0) : ModelSpace p q)).2 (appendCoords ζ.2) =
      ∑ i, (appendCoords ζ.2) i • Φ.frameFieldAt i w := by
    rw [hg2]; exact Φ.mfderiv_multiFlow_zero_apply (Φ.disc w) (appendCoords ζ.2)
  change mfderiv (𝓡 n) (𝓡 n) (fun v : V => m (v, (g ((w, 0, 0) : ModelSpace p q)).2)) (g ((w, 0, 0) : ModelSpace p q)).1 (Φ.discDeriv w ζ.1) +
    mfderiv (𝓡 (p + q)) (𝓡 n) (fun c => m ((g ((w, 0, 0) : ModelSpace p q)).1, c)) (g ((w, 0, 0) : ModelSpace p q)).2 (appendCoords ζ.2) = _
  rw [h1, mfderiv_id, h2]
  rfl

end DiscFrameData

section

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma isInvertible_of_isInvertible_comp {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁]
    [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₃] [AddCommGroup E₃] [Module ℝ E₃]
    {A : E₂ →L[ℝ] E₃} {B : E₁ →L[ℝ] E₂}
    (hAB : (A.comp B).IsInvertible) (hA : A.IsInvertible) : B.IsInvertible := by
  obtain ⟨eA, heA⟩ := hA
  obtain ⟨eAB, heAB⟩ := hAB
  refine ⟨eAB.trans eA.symm, ?_⟩
  ext x
  have h1 : eAB x = A (B x) := by
    have := congrArg (fun T : E₁ →L[ℝ] E₃ => T x) heAB
    simpa using this
  have h2 : eA (B x) = A (B x) := by
    have := congrArg (fun T : E₂ →L[ℝ] E₃ => T (B x)) heA
    simpa using this
  simp [h1, ← h2]

omit [CompleteSpace F'] in
lemma isInvertible_mfderiv_iff_isInvertible_fderiv {g : F' → E'} {x : F'} :
    (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E') g x).IsInvertible ↔ (fderiv ℝ g x).IsInvertible := by
  rw [mfderiv_eq_fderiv]

theorem eventually_isInvertible_mfderiv {f : F' → M} {U : Set F'} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, F') I ∞ f U)
    {x₀ : F'} (hx₀ : x₀ ∈ U) (h : (mfderiv 𝓘(ℝ, F') I f x₀).IsInvertible) :
    ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ (mfderiv 𝓘(ℝ, F') I f x).IsInvertible := by
  have hfx₀ : ContMDiffAt 𝓘(ℝ, F') I ∞ f x₀ := (hf x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  set χ := extChartAt I (f x₀) with hχ
  set g : F' → E' := χ ∘ f with hg
  obtain ⟨L, hgC, hgL⟩ := exists_hasStrictFDerivAt_extChartAt_comp_of_isInvertible_mfderiv hfx₀ h
  have hcont : ContinuousAt (fderiv ℝ g) x₀ := hgC.continuousAt_fderiv (by simp)
  have hinv0 : fderiv ℝ g x₀ ∈ range ((↑) : (F' ≃L[ℝ] E') → F' →L[ℝ] E') := ⟨L, hgL.hasFDerivAt.fderiv.symm⟩
  have hinv : ∀ᶠ x in 𝓝 x₀, (fderiv ℝ g x).IsInvertible := by
    have := hcont.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hinv0)
    exact Filter.mem_of_superset this fun x ⟨e, he⟩ => ⟨e, he⟩
  have hsm : ∀ᶠ x in 𝓝 x₀, x ∈ U := hU.mem_nhds hx₀
  have hsrc : ∀ᶠ x in 𝓝 x₀, f x ∈ (chartAt H (f x₀)).source :=
    hfx₀.continuousAt.preimage_mem_nhds ((chartAt H (f x₀)).open_source.mem_nhds (mem_chart_source H (f x₀)))
  filter_upwards [hinv, hsm, hsrc] with x hx hxU hsrcx
  have hsx : ContMDiffAt 𝓘(ℝ, F') I ∞ f x := (hf x hxU).contMDiffAt (hU.mem_nhds hxU)
  refine ⟨hxU, ?_⟩
  have hχd : MDifferentiableAt I 𝓘(ℝ, E') χ (f x) := mdifferentiableAt_extChartAt hsrcx
  have h1 : mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E') g x = (mfderiv I 𝓘(ℝ, E') χ (f x)).comp (mfderiv 𝓘(ℝ, F') I f x) :=
    mfderiv_comp x hχd (hsx.mdifferentiableAt (by simp))
  have h2 : (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E') g x).IsInvertible := isInvertible_mfderiv_iff_isInvertible_fderiv.2 hx
  rw [h1] at h2
  have hsrc' : f x ∈ (extChartAt I (f x₀)).source := by rwa [extChartAt_source]
  exact isInvertible_of_isInvertible_comp h2 (isInvertible_mfderiv_extChartAt hsrc')

end

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

theorem exists_isOpen_injOn_of_isCompact {f : X → Y} {K S : Set X} (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S)
    (hcont : ContinuousOn f S) (hinj : InjOn f K) (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ InjOn f W := by
  let good : Set (X × X) → Prop := fun N => ∀ a ∈ N, f a.1 = f a.2 → a.1 = a.2
  have hcover : ∀ a ∈ K ×ˢ K, ∃ N : Set (X × X), IsOpen N ∧ a ∈ N ∧ good N := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨U, hU, hU'⟩ := hloc x hx
      obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
      exact ⟨U' ×ˢ U', hU'o.prod hU'o, ⟨hxU', hxU'⟩, fun a ha h => hU' (hU'U ha.1) (hU'U ha.2) h⟩
    · have hne : f x ≠ f y := fun h => hxy (hinj hx hy h)
      obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
      refine ⟨(S ∩ f ⁻¹' A) ×ˢ (S ∩ f ⁻¹' B), (hcont.isOpen_inter_preimage hS hA).prod (hcont.isOpen_inter_preimage hS hB),
        ⟨⟨hKS hx, hxA⟩, ⟨hKS hy, hyB⟩⟩, fun a ha h => ?_⟩
      exact absurd h (fun h' => disjoint_left.1 hAB ha.1.2 (h' ▸ ha.2.2))
  choose! N hNo hNa hNg using hcover
  let G : Set (X × X) := ⋃ a ∈ K ×ˢ K, N a
  have hGo : IsOpen G := isOpen_biUnion fun a _ => hNo a ‹_›
  have hKG : K ×ˢ K ⊆ G := fun a ha => mem_biUnion ha (hNa a ha)
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK hGo hKG
  refine ⟨u ∩ v, hu.inter hv, subset_inter hKu hKv, fun x hx y hy hxy => ?_⟩
  have : (x, y) ∈ G := huv ⟨hx.1, hy.2⟩
  obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.1 this
  exact hNg a ha (x, y) hmem hxy

end

namespace DiscFrameData

variable (Φ : DiscFrameData n p q V)

omit [IsManifold (𝓡 n) ∞ V] [CompactSpace V] [T2Space V] in
lemma isCompact_parabolicLens : IsCompact (parabolicLens : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 0 := (LensVectorFieldModel.contDiff_planeCoord 0).continuous
  have h1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 := (LensVectorFieldModel.contDiff_planeCoord 1).continuous
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le ((h0.pow 2).sub continuous_const) h1).inter (isClosed_le h1 continuous_const)) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2, fun w ⟨h1w, h2w⟩ => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hx : w 0 ^ 2 ≤ 1 := by linarith
  have hxa : |w 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hx
  have hy : |w 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w 0)]
  have := LensVectorFieldModel.dist_le_abs_add_abs w 0
  rw [dist_zero_right] at this
  simp only [PiLp.zero_apply, sub_zero] at this
  linarith

def lensZeroSection : Set (ModelSpace p q) := (parabolicLens : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ (({0} : Set (EuclideanSpace ℝ (Fin p))) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin q))))

omit [IsManifold (𝓡 n) ∞ V] [CompactSpace V] [T2Space V] in
lemma isCompact_lensZeroSection : IsCompact (lensZeroSection : Set (ModelSpace p q)) :=
  isCompact_parabolicLens.prod (isCompact_singleton.prod isCompact_singleton)

omit [CompactSpace V] [T2Space V] in
lemma lensZeroSection_subset_productDomain : (lensZeroSection : Set (ModelSpace p q)) ⊆ Φ.productDomain := fun _ hz => ⟨Φ.parabolicLens_subset hz.1, mem_univ _⟩

omit [IsManifold (𝓡 n) ∞ V] [CompactSpace V] [T2Space V] in
lemma mem_lensZeroSection {z : ModelSpace p q} : z ∈ (lensZeroSection : Set (ModelSpace p q)) ↔ z.1 ∈ parabolicLens ∧ z.2 = 0 := by
  simp only [lensZeroSection, mem_prod, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

omit [CompactSpace V] [T2Space V] in
lemma frameMap_injective_of_mem_parabolicLens {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ parabolicLens) : Injective (Φ.frameMap w) := by
  have hli := Φ.linearIndependent_frame w hw
  rw [Fintype.linearIndependent_iff] at hli
  intro ζ ζ' h
  rw [← sub_eq_zero] at h ⊢
  rw [← map_sub] at h
  set ξ := ζ - ζ' with hξ
  let coeff : Fin (2 + (p + q)) → ℝ := Fin.append (fun i : Fin 2 => ξ.1 i) (fun i => appendCoords ξ.2 i)
  have hsum : ∑ k, coeff k • (Fin.append (fun i : Fin 2 => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 n) Φ.disc w (EuclideanSpace.single i (1 : ℝ)))
      (fun i => Φ.frameField i (Φ.disc w)) k : EuclideanSpace ℝ (Fin n)) = Φ.frameMap w ξ := by
    rw [Fin.sum_univ_add, frameMap_apply]
    congr 1
    · simp only [coeff, Fin.append_left]
      have hx : ξ.1 = ∑ i : Fin 2, ξ.1 i • EuclideanSpace.single i (1 : ℝ) := by
        simpa using ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr ξ.1).symm
      conv_rhs => rw [hx]
      rw [map_sum]
      simp only [map_smul]
      rfl
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [coeff, Fin.append_right]
      rfl
  rw [← hsum] at h
  have h0 := hli coeff h
  have h1 : ξ.1 = 0 := by
    ext i; have := h0 (Fin.castAdd (p + q) i); simpa [coeff] using this
  have h2 : appendCoords ξ.2 = 0 := by
    ext i; have := h0 (Fin.natAdd 2 i); simpa [coeff] using this
  have h2' : ξ.2 = 0 := appendCoords_injective (by rw [h2]; exact appendCoords_zero.symm)
  exact Prod.ext h1 h2'

omit [CompactSpace V] [T2Space V] in
lemma isInvertible_frameMap_of_mem_parabolicLens {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ parabolicLens) : (Φ.frameMap w).IsInvertible := by
  have hinj := Φ.frameMap_injective_of_mem_parabolicLens hw
  have hdim : Module.finrank ℝ (ModelSpace p q) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp [ModelSpace, Φ.dim_eq]
  have hsurj : Surjective (Φ.frameMap w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  refine ⟨ContinuousLinearEquiv.ofBijective (Φ.frameMap w) ?_ ?_, rfl⟩
  · exact LinearMap.ker_eq_bot.2 hinj
  · exact LinearMap.range_eq_top.2 hsurj

lemma isInvertible_mfderiv_discFlowMap_of_mem_parabolicLens {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ parabolicLens) :
    (mfderiv 𝓘(ℝ, ModelSpace p q) (𝓡 n) Φ.discFlowMap ((w, 0, 0) : ModelSpace p q)).IsInvertible := by
  rw [(Φ.hasMFDerivAt_discFlowMap (Φ.parabolicLens_subset hw)).mfderiv]
  exact Φ.isInvertible_frameMap_of_mem_parabolicLens hw

def invertibleDerivSet : Set (ModelSpace p q) := {z | z ∈ Φ.productDomain ∧ (mfderiv 𝓘(ℝ, ModelSpace p q) (𝓡 n) Φ.discFlowMap z).IsInvertible}

lemma isOpen_invertibleDerivSet : IsOpen Φ.invertibleDerivSet := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hinv⟩
  exact eventually_isInvertible_mfderiv Φ.isOpen_productDomain Φ.contMDiffOn_discFlowMap hz hinv

lemma lensZeroSection_subset_invertibleDerivSet : (lensZeroSection : Set (ModelSpace p q)) ⊆ Φ.invertibleDerivSet := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := mem_lensZeroSection.1 hz
  refine ⟨Φ.lensZeroSection_subset_productDomain hz, ?_⟩
  have : z = ((z.1, 0, 0) : ModelSpace p q) := by
    refine Prod.ext rfl ?_; rw [hz2]; rfl
  rw [this]; exact Φ.isInvertible_mfderiv_discFlowMap_of_mem_parabolicLens hz1

theorem exists_isOpen_injOn_discFlowMap : ∃ 𝒩 : Set (ModelSpace p q), IsOpen 𝒩 ∧ lensZeroSection ⊆ 𝒩 ∧ 𝒩 ⊆ Φ.invertibleDerivSet ∧ InjOn Φ.discFlowMap 𝒩 := by
  have hloc : ∀ z ∈ (lensZeroSection : Set (ModelSpace p q)), ∃ U ∈ 𝓝 z, InjOn Φ.discFlowMap U := fun z hz =>
    exists_nhds_injOn_of_isInvertible_mfderiv (Φ.contMDiffAt_discFlowMap (Φ.lensZeroSection_subset_productDomain hz).1) (Φ.lensZeroSection_subset_invertibleDerivSet hz).2
  have hinj : InjOn Φ.discFlowMap lensZeroSection := by
    intro z hz z' hz' h
    obtain ⟨hz1, hz2⟩ := mem_lensZeroSection.1 hz
    obtain ⟨hz1', hz2'⟩ := mem_lensZeroSection.1 hz'
    have e1 : Φ.discFlowMap z = Φ.disc z.1 := by
      rw [show z = ((z.1, 0, 0) : ModelSpace p q) from Prod.ext rfl (by rw [hz2]; rfl)]; exact Φ.discFlowMap_mk_zero_zero _
    have e2 : Φ.discFlowMap z' = Φ.disc z'.1 := by
      rw [show z' = ((z'.1, 0, 0) : ModelSpace p q) from Prod.ext rfl (by rw [hz2']; rfl)]; exact Φ.discFlowMap_mk_zero_zero _
    rw [e1, e2] at h
    exact Prod.ext (Φ.injOn_disc hz1 hz1' h) (by rw [hz2, hz2'])
  obtain ⟨W, hWo, hKW, hW⟩ := exists_isOpen_injOn_of_isCompact isCompact_lensZeroSection Φ.isOpen_productDomain Φ.lensZeroSection_subset_productDomain
    Φ.contMDiffOn_discFlowMap.continuousOn hinj hloc
  exact ⟨Φ.invertibleDerivSet ∩ W, Φ.isOpen_invertibleDerivSet.inter hWo, subset_inter Φ.lensZeroSection_subset_invertibleDerivSet hKW, inter_subset_left, hW.mono inter_subset_right⟩

def invertibleNbhd : Set (ModelSpace p q) := Φ.exists_isOpen_injOn_discFlowMap.choose

lemma isOpen_invertibleNbhd : IsOpen Φ.invertibleNbhd := Φ.exists_isOpen_injOn_discFlowMap.choose_spec.1
lemma invertibleNbhd_subset_invertibleDerivSet : Φ.invertibleNbhd ⊆ Φ.invertibleDerivSet := Φ.exists_isOpen_injOn_discFlowMap.choose_spec.2.2.1
lemma injOn_discFlowMap_invertibleNbhd : InjOn Φ.discFlowMap Φ.invertibleNbhd := Φ.exists_isOpen_injOn_discFlowMap.choose_spec.2.2.2
lemma invertibleNbhd_subset_productDomain : Φ.invertibleNbhd ⊆ Φ.productDomain := fun _ hz => (Φ.invertibleNbhd_subset_invertibleDerivSet hz).1
lemma isInvertible_mfderiv_of_mem_invertibleNbhd {z : ModelSpace p q} (hz : z ∈ Φ.invertibleNbhd) :
    (mfderiv 𝓘(ℝ, ModelSpace p q) (𝓡 n) Φ.discFlowMap z).IsInvertible := (Φ.invertibleNbhd_subset_invertibleDerivSet hz).2
lemma contMDiffAt_discFlowMap_of_mem_invertibleNbhd {z : ModelSpace p q} (hz : z ∈ Φ.invertibleNbhd) : ContMDiffAt 𝓘(ℝ, ModelSpace p q) (𝓡 n) ∞ Φ.discFlowMap z :=
  Φ.contMDiffAt_discFlowMap (Φ.invertibleNbhd_subset_productDomain hz).1
lemma contMDiffOn_discFlowMap_invertibleNbhd : ContMDiffOn 𝓘(ℝ, ModelSpace p q) (𝓡 n) ∞ Φ.discFlowMap Φ.invertibleNbhd := Φ.contMDiffOn_discFlowMap.mono Φ.invertibleNbhd_subset_productDomain

lemma isOpen_discFlowMap_image {U : Set (ModelSpace p q)} (hU : IsOpen U) (hU𝒩 : U ⊆ Φ.invertibleNbhd) : IsOpen (Φ.discFlowMap '' U) :=
  isOpen_image_of_isInvertible_mfderiv hU (fun _ hz => Φ.contMDiffAt_discFlowMap_of_mem_invertibleNbhd (hU𝒩 hz))
    (fun _ hz => Φ.isInvertible_mfderiv_of_mem_invertibleNbhd (hU𝒩 hz))

def discFlowPartialHomeomorph : OpenPartialHomeomorph (ModelSpace p q) V :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (Φ.injOn_discFlowMap_invertibleNbhd.toPartialEquiv Φ.discFlowMap Φ.invertibleNbhd) Φ.contMDiffOn_discFlowMap_invertibleNbhd.continuousOn
    (by
      intro U hU
      obtain ⟨U', hU'o, hU'⟩ := isOpen_induced_iff.1 hU
      have : (Φ.injOn_discFlowMap_invertibleNbhd.toPartialEquiv Φ.discFlowMap Φ.invertibleNbhd).source.domRestrict (Φ.injOn_discFlowMap_invertibleNbhd.toPartialEquiv Φ.discFlowMap Φ.invertibleNbhd) '' U = Φ.discFlowMap '' (U' ∩ Φ.invertibleNbhd) := by
        ext v; constructor
        · rintro ⟨⟨z, hz⟩, hzU, rfl⟩
          rw [← hU'] at hzU
          exact ⟨z, ⟨hzU, hz⟩, rfl⟩
        · rintro ⟨z, ⟨hzU, hz⟩, rfl⟩
          refine ⟨⟨z, hz⟩, by rw [← hU']; exact hzU, rfl⟩
      rw [this]
      exact Φ.isOpen_discFlowMap_image (hU'o.inter Φ.isOpen_invertibleNbhd) inter_subset_right)
    Φ.isOpen_invertibleNbhd

@[simp] lemma coe_discFlowPartialHomeomorph : ⇑Φ.discFlowPartialHomeomorph = Φ.discFlowMap := rfl
@[simp] lemma discFlowPartialHomeomorph_source : Φ.discFlowPartialHomeomorph.source = Φ.invertibleNbhd := rfl

end DiscFrameData

namespace DiscFrameData

variable (Φ : DiscFrameData n p q V)

def fieldFlow (i : Fin (p + q)) (t : ℝ) (v : V) : V := flow (SmoothIdentityIsotopy.exists_isMIntegralCurve_of_compactSpace (Φ.frameField i) (Φ.contMDiff_frameField i)) t v

lemma multiFlowOfList_cons (i : Fin (p + q)) (L : List (Fin (p + q))) (c : EuclideanSpace ℝ (Fin (p + q))) (v : V) :
    multiFlowOfList Φ.frameField Φ.contMDiff_frameField (i :: L) c v = Φ.fieldFlow i (c i) (multiFlowOfList Φ.frameField Φ.contMDiff_frameField L c v) := rfl

section

variable (P Q : Type*) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (1 + p))) P] [IsManifold (𝓡 (1 + p)) ∞ P]
  [CompactSpace P] [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin (1 + q))) Q] [IsManifold (𝓡 (1 + q)) ∞ Q]
  [CompactSpace Q]

structure InvariantSheetPair where
  axisSheet : P → V
  isSmoothEmbedding_axisSheet : Manifold.IsSmoothEmbedding (𝓡 (1 + p)) (𝓡 n) ∞ axisSheet
  parabolaSheet : Q → V
  isSmoothEmbedding_parabolaSheet : Manifold.IsSmoothEmbedding (𝓡 (1 + q)) (𝓡 n) ∞ parabolaSheet
  disc_mem_range_axisSheet_iff : ∀ w ∈ Φ.discDomain, (Φ.disc w ∈ range axisSheet ↔ w 1 = 0)
  disc_mem_range_parabolaSheet_iff : ∀ w ∈ Φ.discDomain, (Φ.disc w ∈ range parabolaSheet ↔ w 1 = w 0 ^ 2 - 1)
  axisSheet_flowInvariant_near_axis : ∃ 𝒪 : Set V, IsOpen 𝒪 ∧ (∀ w ∈ parabolicLens, w 1 = 0 → Φ.disc w ∈ 𝒪) ∧
    ∀ i : Fin p, ∀ γ : ℝ → V, IsMIntegralCurve γ (Φ.frameField (Fin.castAdd q i)) → ∀ t, (∀ s ∈ uIcc 0 t, γ s ∈ 𝒪) →
      γ 0 ∈ range axisSheet → γ t ∈ range axisSheet
  parabolaSheet_flowInvariant_near_parabola : ∃ 𝒪 : Set V, IsOpen 𝒪 ∧ (∀ w ∈ parabolicLens, w 1 = w 0 ^ 2 - 1 → Φ.disc w ∈ 𝒪) ∧
    ∀ j : Fin q, ∀ γ : ℝ → V, IsMIntegralCurve γ (Φ.frameField (Fin.natAdd p j)) → ∀ t, (∀ s ∈ uIcc 0 t, γ s ∈ 𝒪) →
      γ 0 ∈ range parabolaSheet → γ t ∈ range parabolaSheet
  avoidedSet : Set V
  isClosed_avoidedSet : IsClosed avoidedSet
  disc_notMem_avoidedSet : ∀ w ∈ parabolicLens, Φ.disc w ∉ avoidedSet

end

end DiscFrameData

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.DiscEmbedding
