import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace SmoothHandleModel

universe u v

namespace LinearModelChange

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {e : H ≃ₜ H'} {L : E ≃L[ℝ] E'}

structure IsLinear (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (e : H ≃ₜ H') (L : E ≃L[ℝ] E') : Prop where
  comm : ∀ x : H, I' (e x) = L (I x)

namespace IsLinear

variable (h : IsLinear I I' e L)
include h

lemma range_eq : range I' = L '' range I := by
  ext y; constructor
  · rintro ⟨x', rfl⟩
    refine ⟨I (e.symm x'), mem_range_self _, ?_⟩
    rw [← h.comm, Homeomorph.apply_symm_apply]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, h.comm x⟩

lemma symm_mem_range_iff (y : E') : L.symm y ∈ range I ↔ y ∈ range I' := by
  rw [h.range_eq]; constructor
  · intro hy; exact ⟨L.symm y, hy, L.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩; rwa [L.symm_apply_apply]

lemma symm_comm {y : E'} (hy : y ∈ range I') : e.symm (I'.symm y) = I.symm (L.symm y) := by
  obtain ⟨x', rfl⟩ := hy
  rw [I'.left_inv]
  have : L.symm (I' x') = I (e.symm x') := by
    rw [← L.symm_apply_apply (I (e.symm x')), ← h.comm, Homeomorph.apply_symm_apply]
  rw [this, I.left_inv]

end IsLinear

section

variable (e) (M : Type u) [TopologicalSpace M] [cs : ChartedSpace H M]

@[reducible] def chartedSpace : ChartedSpace H' M where
  atlas := (fun c => c.transHomeomorph e) '' atlas H M
  chartAt p := (chartAt H p).transHomeomorph e
  mem_chart_source p := mem_chart_source H p
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas H p)

variable {e M}

omit cs in
lemma extend_transHomeomorph_apply (h : IsLinear I I' e L) (c : OpenPartialHomeomorph M H) (q : M) :
    (c.transHomeomorph e).extend I' q = L (c.extend I q) := h.comm _

omit cs in
lemma extend_transHomeomorph_source (c : OpenPartialHomeomorph M H) :
    ((c.transHomeomorph e).extend I').source = (c.extend I).source := by
  rw [OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.transHomeomorph_source]

omit cs in
lemma extend_transHomeomorph_symm_apply (h : IsLinear I I' e L) (c : OpenPartialHomeomorph M H) {y : E'} (hy : y ∈ range I') :
    ((c.transHomeomorph e).extend I').symm y = (c.extend I).symm (L.symm y) := by
  change c.symm (e.symm (I'.symm y)) = c.symm (I.symm (L.symm y))
  rw [h.symm_comm hy]

omit cs in
lemma extend_transHomeomorph_target (h : IsLinear I I' e L) (c : OpenPartialHomeomorph M H) :
    ((c.transHomeomorph e).extend I').target = L.symm ⁻¹' (c.extend I).target := by
  ext y
  simp only [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.transHomeomorph_target, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (h.symm_mem_range_iff y).2 h2⟩
    change e.symm (I'.symm y) ∈ c.target at h1
    rwa [h.symm_comm h2] at h1
  · rintro ⟨h1, h2⟩
    have hy := (h.symm_mem_range_iff y).1 h2
    refine ⟨?_, hy⟩
    show e.symm (I'.symm y) ∈ c.target
    rwa [h.symm_comm hy]

lemma extChartAt_chartedSpace_eq (p : M) :
    (letI := chartedSpace e M; extChartAt I' p) = ((chartAt H p).transHomeomorph e).extend I' := rfl

variable {m : WithTop ℕ∞}

theorem isManifold_chartedSpace (h : IsLinear I I' e L) [IsManifold I m M] : letI := chartedSpace e M; IsManifold I' m M := by
  let _ := chartedSpace e M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have hold : ContDiffOn ℝ m (I ∘ (c.symm ≫ₕ c') ∘ I.symm) (I.symm ⁻¹' (c.symm ≫ₕ c').source ∩ range I) := by
    have hg := HasGroupoid.compatible (G := contDiffGroupoid m I) hc hc'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
    exact hg.1
  have hnew := L.contDiff.comp_contDiffOn (hold.comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine hnew.congr_mono (fun y hy => ?_) ?_
  · obtain ⟨-, hyr⟩ := hy
    change I' (e (c' (c.symm (e.symm (I'.symm y))))) = L (I (c' (c.symm (I.symm (L.symm y)))))
    rw [h.symm_comm hyr, h.comm]
  · rintro y ⟨hy, hyr⟩
    refine ⟨?_, (h.symm_mem_range_iff y).2 hyr⟩
    simp only [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_source, mem_inter_iff] at hy ⊢
    change e.symm (I'.symm y) ∈ c.target ∧ c.symm (e.symm (I'.symm y)) ∈ c'.source at hy
    rw [h.symm_comm hyr] at hy
    exact hy

theorem contMDiff_id_from_chartedSpace (h : IsLinear I I' e L) [IsManifold I m M] :
    letI := chartedSpace e M; ContMDiff I' I m (id : M → M) := by
  let _ := chartedSpace e M
  have := isManifold_chartedSpace (M := M) (m := m) h
  rw [contMDiff_iff]
  refine ⟨continuous_id, fun x y => ?_⟩
  have hc := (contDiffOn_ext_coord_change (I := I) (n := m) y x).comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
  refine hc.congr_mono (fun z hz => ?_) ?_
  · have hzr : z ∈ range I' := extChartAt_target_subset_range (I := I') x hz.1
    simp only [comp_apply, id]
    rw [extChartAt_chartedSpace_eq, extend_transHomeomorph_symm_apply h _ hzr]
    rfl
  · intro z hz
    simp only [mem_inter_iff, mem_preimage, PartialEquiv.trans_source, PartialEquiv.symm_source, preimage_id_eq, id] at hz ⊢
    obtain ⟨hz1, hz2⟩ := hz
    have hzr : z ∈ range I' := extChartAt_target_subset_range (I := I') x hz1
    rw [extChartAt_chartedSpace_eq] at hz1 hz2
    rw [extend_transHomeomorph_target h] at hz1
    rw [extend_transHomeomorph_symm_apply h _ hzr] at hz2
    exact ⟨hz1, hz2⟩

theorem contMDiff_id_to_chartedSpace (h : IsLinear I I' e L) [IsManifold I m M] :
    letI := chartedSpace e M; ContMDiff I I' m (id : M → M) := by
  let _ := chartedSpace e M
  have := isManifold_chartedSpace (M := M) (m := m) h
  rw [contMDiff_iff]
  refine ⟨continuous_id, fun x y => ?_⟩
  have hc := L.contDiff.comp_contDiffOn (contDiffOn_ext_coord_change (I := I) (n := m) y x)
  refine hc.congr_mono (fun z _ => ?_) ?_
  · simp only [comp_apply, id]
    rw [extChartAt_chartedSpace_eq]
    exact extend_transHomeomorph_apply h _ _
  · intro z hz
    rw [extChartAt_chartedSpace_eq (I' := I') (e := e), extend_transHomeomorph_source (I := I) (I' := I')] at hz
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage, preimage_id_eq, id] at hz ⊢
    exact hz

def idDiffeomorph (h : IsLinear I I' e L) [IsManifold I m M] :
    letI := chartedSpace e M; Diffeomorph I I' M M m :=
  letI := chartedSpace e M
  { toEquiv := Equiv.refl M
    contMDiff_toFun := contMDiff_id_to_chartedSpace h
    contMDiff_invFun := contMDiff_id_from_chartedSpace h }

end

end LinearModelChange

namespace RealCoordinateSpaceProd

variable (a b c : ℕ)

def appendContinuousLinearEquiv (h : a + b = c) :
    (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ] EuclideanSpace ℝ (Fin c) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 fun i =>
        Sum.elim (WithLp.ofLp p.1) (WithLp.ofLp p.2) (finSumFinEquiv.symm (Fin.cast h.symm i))
      invFun := fun y => (WithLp.toLp 2 fun i => y (Fin.cast h (Fin.castAdd b i)),
        WithLp.toLp 2 fun j => y (Fin.cast h (Fin.natAdd a j)))
      map_add' := fun p q => PiLp.ext fun i => by
        simp only [PiLp.add_apply]
        cases finSumFinEquiv.symm (Fin.cast h.symm i) <;> simp
      map_smul' := fun r p => PiLp.ext fun i => by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        cases finSumFinEquiv.symm (Fin.cast h.symm i) <;> simp
      left_inv := fun p => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
        · have : Fin.cast h.symm (Fin.cast h (Fin.castAdd b i)) = Fin.castAdd b i := Fin.ext rfl
          simp [this]
        · have : Fin.cast h.symm (Fin.cast h (Fin.natAdd a i)) = Fin.natAdd a i := Fin.ext rfl
          simp [this]
      right_inv := fun y => PiLp.ext fun i => by
        simp only
        rcases hs : finSumFinEquiv.symm (Fin.cast h.symm i) with j | j
        · have : Fin.cast h.symm i = Fin.castAdd b j := by
            rw [← finSumFinEquiv_apply_left, ← hs, Equiv.apply_symm_apply]
          have hi : i = Fin.cast h (Fin.castAdd b j) := by rw [← this]; exact Fin.ext rfl
          simp only [Sum.elim_inl]
          rw [hi]
        · have : Fin.cast h.symm i = Fin.natAdd a j := by
            rw [← finSumFinEquiv_apply_right, ← hs, Equiv.apply_symm_apply]
          have hi : i = Fin.cast h (Fin.natAdd a j) := by rw [← this]; exact Fin.ext rfl
          simp only [Sum.elim_inr]
          rw [hi] }

lemma appendContinuousLinearEquiv_apply (h : a + b = c) (p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) (i : Fin c) :
    appendContinuousLinearEquiv a b c h p i = Sum.elim (WithLp.ofLp p.1) (WithLp.ofLp p.2) (finSumFinEquiv.symm (Fin.cast h.symm i)) := rfl

lemma appendContinuousLinearEquiv_apply_castAdd (h : a + b = c) (p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) (i : Fin a) :
    appendContinuousLinearEquiv a b c h p (Fin.cast h (Fin.castAdd b i)) = p.1 i := by
  have : Fin.cast h.symm (Fin.cast h (Fin.castAdd b i)) = Fin.castAdd b i := Fin.ext rfl
  rw [appendContinuousLinearEquiv_apply, this, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

def modelProdHomeomorph (h : a + b = c) : ModelProd (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b)) ≃ₜ EuclideanSpace ℝ (Fin c) :=
  (appendContinuousLinearEquiv a b c h).toHomeomorph

lemma isLinear_modelProdHomeomorph (h : a + b = c) : LinearModelChange.IsLinear ((𝓡 a).prod (𝓡 b)) (𝓡 c) (modelProdHomeomorph a b c h) (appendContinuousLinearEquiv a b c h) :=
  ⟨fun _ => rfl⟩

variable {a b c} (h : a + b = c) (M : Type u) (N : Type v) [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin a)) M] [ChartedSpace (EuclideanSpace ℝ (Fin b)) N]

@[reducible] def prodChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin c)) (M × N) :=
  LinearModelChange.chartedSpace (modelProdHomeomorph a b c h) (M × N)

variable {m : WithTop ℕ∞}

theorem prodChartedSpace_isManifold [IsManifold (𝓡 a) m M] [IsManifold (𝓡 b) m N] :
    letI := prodChartedSpace h M N; IsManifold (𝓡 c) m (M × N) :=
  LinearModelChange.isManifold_chartedSpace (isLinear_modelProdHomeomorph a b c h)

def prodIdDiffeomorph [IsManifold (𝓡 a) m M] [IsManifold (𝓡 b) m N] :
    letI := prodChartedSpace h M N; Diffeomorph ((𝓡 a).prod (𝓡 b)) (𝓡 c) (M × N) (M × N) m :=
  LinearModelChange.idDiffeomorph (isLinear_modelProdHomeomorph a b c h)

end RealCoordinateSpaceProd

namespace HalfSpaceProd

variable (a b c : ℕ) [NeZero a] [NeZero c]

lemma appendContinuousLinearEquiv_apply_zero (h : a + b = c) (p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h p 0 = p.1 0 := by
  have : (0 : Fin c) = Fin.cast h (Fin.castAdd b (0 : Fin a)) := Fin.ext (by simp)
  rw [this, RealCoordinateSpaceProd.appendContinuousLinearEquiv_apply_castAdd]

def modelProdToHalfSpace (h : a + b = c) (q : ModelProd (EuclideanHalfSpace a) (EuclideanSpace ℝ (Fin b))) : EuclideanHalfSpace c :=
  ⟨RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h (q.1.val, q.2), by rw [appendContinuousLinearEquiv_apply_zero]; exact q.1.2⟩

lemma appendContinuousLinearEquiv_symm_fst_zero_nonneg (h : a + b = c) (y : EuclideanHalfSpace c) :
    0 ≤ ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val).1 0 := by
  have := appendContinuousLinearEquiv_apply_zero a b c h ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val)
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [← this]; exact y.2

def halfSpaceToModelProd (h : a + b = c) (y : EuclideanHalfSpace c) : ModelProd (EuclideanHalfSpace a) (EuclideanSpace ℝ (Fin b)) :=
  (⟨((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val).1, appendContinuousLinearEquiv_symm_fst_zero_nonneg a b c h y⟩, ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val).2)

def modelProdHomeomorph (h : a + b = c) : ModelProd (EuclideanHalfSpace a) (EuclideanSpace ℝ (Fin b)) ≃ₜ EuclideanHalfSpace c where
  toFun := modelProdToHalfSpace a b c h
  invFun := halfSpaceToModelProd a b c h
  left_inv q := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm (RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h (q.1.val, q.2))).1 = q.1.val
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · show ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm (RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h (q.1.val, q.2))).2 = q.2
      rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv y := Subtype.ext (by
    show RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h (((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val).1,
      ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val).2) = y.val
    rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply])
  continuous_toFun := ((RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun y : EuclideanHalfSpace c => (RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm y.val :=
      (RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h).symm.continuous.comp continuous_subtype_val
    exact ((continuous_fst.comp hc).subtype_mk _).prodMk (continuous_snd.comp hc)

lemma isLinear_modelProdHomeomorph (h : a + b = c) :
    LinearModelChange.IsLinear ((𝓡∂ a).prod (𝓡 b)) (𝓡∂ c) (modelProdHomeomorph a b c h) (RealCoordinateSpaceProd.appendContinuousLinearEquiv a b c h) :=
  ⟨fun _ => rfl⟩

variable {a b c} (h : a + b = c) (M : Type u) (N : Type v) [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace a) M] [ChartedSpace (EuclideanSpace ℝ (Fin b)) N]

@[reducible] def prodChartedSpace : ChartedSpace (EuclideanHalfSpace c) (M × N) :=
  LinearModelChange.chartedSpace (modelProdHomeomorph a b c h) (M × N)

variable {m : WithTop ℕ∞}

theorem prodChartedSpace_isManifold [IsManifold (𝓡∂ a) m M] [IsManifold (𝓡 b) m N] :
    letI := prodChartedSpace h M N; IsManifold (𝓡∂ c) m (M × N) := by
  have _heq := prodChartedSpace.eq_1 h M N
  exact LinearModelChange.isManifold_chartedSpace (isLinear_modelProdHomeomorph a b c h)

end HalfSpaceProd

end SmoothHandleModel

end
