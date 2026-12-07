import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.Basic
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.FirstCoordinateEquiv
import Mathlib.Analysis.Convex.Contractible

open scoped Manifold ContDiff Topology
open Set Function
open Fact.Manifold

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology

namespace ProductWithInterval

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar (dropFirstCoord consCoordEquiv)

section

variable (n : ℕ)

def prodCoordSpaceEquiv : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons (p.2 0) (WithLp.ofLp p.1))
      invFun := fun y => (dropFirstCoord n y, WithLp.toLp 2 fun _ => y 0)
      map_add' := fun p q => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => by
        ext i
        · simp
        · simp [Fin.fin_one_eq_zero i]
      right_inv := fun y => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

@[simp] lemma prodCoordSpaceEquiv_apply_zero (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    prodCoordSpaceEquiv n p 0 = p.2 0 := rfl

@[simp] lemma prodCoordSpaceEquiv_apply_succ (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
    (i : Fin n) : prodCoordSpaceEquiv n p i.succ = p.1 i := by
  simp [prodCoordSpaceEquiv]

@[simp] lemma prodCoordSpaceEquiv_symm_apply_fst (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((prodCoordSpaceEquiv n).symm y).1 = dropFirstCoord n y := rfl

@[simp] lemma prodCoordSpaceEquiv_symm_apply_snd (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin 1) :
    ((prodCoordSpaceEquiv n).symm y).2 i = y 0 := rfl

lemma prodCoordSpaceEquiv_apply_eq_consCoordEquiv (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    prodCoordSpaceEquiv n p = consCoordEquiv n (p.1, p.2 0) := rfl

def modelProdHomeomorph : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (n + 1) where
  toFun q := ⟨prodCoordSpaceEquiv n (q.1, q.2.val), (q.2.prop : 0 ≤ q.2.val 0)⟩
  invFun y := (((prodCoordSpaceEquiv n).symm y.val).1, ⟨((prodCoordSpaceEquiv n).symm y.val).2, (y.prop : 0 ≤ y.val 0)⟩)
  left_inv q := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change ((prodCoordSpaceEquiv n).symm (prodCoordSpaceEquiv n (q.1, q.2.val))).1 = q.1
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · change ((prodCoordSpaceEquiv n).symm (prodCoordSpaceEquiv n (q.1, q.2.val))).2 = q.2.val
      rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv y := Subtype.ext (by
    change prodCoordSpaceEquiv n (((prodCoordSpaceEquiv n).symm y.val).1, ((prodCoordSpaceEquiv n).symm y.val).2) = y.val
    rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply])
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (prodCoordSpaceEquiv n).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have h : Continuous fun y : EuclideanHalfSpace (n + 1) => (prodCoordSpaceEquiv n).symm y.val :=
      (prodCoordSpaceEquiv n).symm.continuous.comp continuous_subtype_val
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).subtype_mk _)

@[simp] lemma modelProdHomeomorph_apply_val (q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :
    (modelProdHomeomorph n q).val = prodCoordSpaceEquiv n (q.1, q.2.val) := rfl

lemma modelProdHomeomorph_comm (q : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :
    (𝓡∂ (n + 1)) (modelProdHomeomorph n q) = prodCoordSpaceEquiv n (((𝓡 n).prod (𝓡∂ 1)) q) := rfl

@[simp] lemma modelProdHomeomorph_symm_apply_fst (y : EuclideanHalfSpace (n + 1)) :
    ((modelProdHomeomorph n).symm y).1 = dropFirstCoord n y.val := rfl

@[simp] lemma modelProdHomeomorph_symm_apply_snd_val (y : EuclideanHalfSpace (n + 1)) :
    ((modelProdHomeomorph n).symm y).2.val = WithLp.toLp 2 fun _ => y.val 0 := rfl

lemma halfSpaceModel_symm_apply_val (k : ℕ) [NeZero k]
    (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    ((𝓡∂ k).symm y).val i = if i = 0 then max (y 0) 0 else y i := by
  change (WithLp.toLp 2 (update (WithLp.ofLp y : Fin k → ℝ) 0 (max (y 0) 0 : ℝ)) :
    EuclideanSpace ℝ (Fin k)) i = _
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

lemma modelProdHomeomorph_symm_comm (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (modelProdHomeomorph n).symm ((𝓡∂ (n + 1)).symm y) = ((𝓡 n).prod (𝓡∂ 1)).symm ((prodCoordSpaceEquiv n).symm y) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext i
    rw [modelProdHomeomorph_symm_apply_fst, ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar.dropFirstCoord_apply,
      halfSpaceModel_symm_apply_val, if_neg (Fin.succ_ne_zero i)]
    rfl
  · ext i
    rw [modelProdHomeomorph_symm_apply_snd_val, halfSpaceModel_symm_apply_val,
      if_pos rfl]
    change _ = ((𝓡∂ 1).symm ((prodCoordSpaceEquiv n).symm y).2).val i
    rw [halfSpaceModel_symm_apply_val, if_pos (Fin.fin_one_eq_zero i)]
    rfl

lemma range_modelWithCorners_prod_eq : range ((𝓡 n).prod (𝓡∂ 1)) = {p | 0 ≤ p.2 0} := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
    range_modelWithCornersEuclideanHalfSpace, univ_prod]
  rfl

lemma preimage_range_modelWithCorners_prod :
    (prodCoordSpaceEquiv n).symm ⁻¹' range ((𝓡 n).prod (𝓡∂ 1)) = range (𝓡∂ (n + 1)) := by
  rw [range_modelWithCorners_prod_eq, range_modelWithCornersEuclideanHalfSpace]
  rfl

lemma mem_range_halfSpaceModel_iff (y : EuclideanSpace ℝ (Fin (n + 1))) :
    y ∈ range (𝓡∂ (n + 1)) ↔ (prodCoordSpaceEquiv n).symm y ∈ range ((𝓡 n).prod (𝓡∂ 1)) := by
  rw [← preimage_range_modelWithCorners_prod]; rfl

end

section

variable {n : ℕ} {V : Type u} [TopologicalSpace V]

lemma extend_transHomeomorph_apply
    (e : OpenPartialHomeomorph (V × (Icc (0 : ℝ) 1 : Set ℝ))
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)))
    (q : V × (Icc (0 : ℝ) 1 : Set ℝ)) :
    (e.transHomeomorph (modelProdHomeomorph n)).extend (𝓡∂ (n + 1)) q =
      prodCoordSpaceEquiv n (e.extend (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) q) := rfl

instance instChartedSpaceHalfSpaceProdUnitInterval (V : Type u) [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (V × (Icc (0 : ℝ) 1 : Set ℝ)) where
  atlas := (fun e => e.transHomeomorph (modelProdHomeomorph n)) ''
    atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (V × (Icc (0 : ℝ) 1 : Set ℝ))
  chartAt p := (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p).transHomeomorph
    (modelProdHomeomorph n)
  mem_chart_source p := mem_chart_source (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p
  chart_mem_atlas p := mem_image_of_mem _
    (chart_mem_atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p)

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]

lemma chartAt_eq_transHomeomorph (p : V × (Icc (0 : ℝ) 1 : Set ℝ)) :
    chartAt (EuclideanHalfSpace (n + 1)) p =
      (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p).transHomeomorph
        (modelProdHomeomorph n) := rfl

variable {m : WithTop ℕ∞}

instance instIsManifoldProdUnitInterval [IsManifold (𝓡 n) m V] :
    IsManifold (𝓡∂ (n + 1)) m (V × (Icc (0 : ℝ) 1 : Set ℝ)) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hold : ContDiffOn ℝ m (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1) ∘ (e.symm ≫ₕ e') ∘
      (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).symm)
      ((ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).symm ⁻¹' (e.symm ≫ₕ e').source ∩
        range (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))) := by
    have h := HasGroupoid.compatible
      (G := contDiffGroupoid m (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))) he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    exact h.1
  have hnew := (prodCoordSpaceEquiv n).contDiff.comp_contDiffOn
    (hold.comp (prodCoordSpaceEquiv n).symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine hnew.congr_mono (fun y _ => ?_) ?_
  · change (𝓡∂ (n + 1)) (modelProdHomeomorph n (e' (e.symm ((modelProdHomeomorph n).symm ((𝓡∂ (n + 1)).symm y))))) =
      prodCoordSpaceEquiv n (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
        (e' (e.symm ((ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).symm ((prodCoordSpaceEquiv n).symm y)))))
    rw [modelProdHomeomorph_symm_comm]
    rfl
  · rintro y ⟨hy, hyr⟩
    refine ⟨?_, (mem_range_halfSpaceModel_iff n y).1 hyr⟩
    simp only [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_source,
      mem_inter_iff] at hy ⊢
    change (modelProdHomeomorph n).symm ((𝓡∂ (n + 1)).symm y) ∈ e.target ∧
      e.symm ((modelProdHomeomorph n).symm ((𝓡∂ (n + 1)).symm y)) ∈ e'.source at hy
    rw [modelProdHomeomorph_symm_comm] at hy
    exact hy

end

section

variable {n : ℕ} {V : Type u}

def bottomInclusion (v : V) : V × (Icc (0 : ℝ) 1 : Set ℝ) := (v, ⊥)

def topInclusion (v : V) : V × (Icc (0 : ℝ) 1 : Set ℝ) := (v, ⊤)

@[simp] lemma bottomInclusion_apply (v : V) : bottomInclusion v = (v, ⊥) := rfl
@[simp] lemma topInclusion_apply (v : V) : topInclusion v = (v, ⊤) := rfl

end

end ProductWithInterval

end ClassicalDifferentialTopology.ClassicalTopology

end
