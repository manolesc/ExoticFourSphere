import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.SmoothBoundaryCollar
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped Topology Manifold ContDiff
open Set Function Filter TopologicalSpace

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {m : WithTop ℕ∞}

theorem contMDiffWithinAt_codRestrict_opens_iff {U : Opens N} {f : M → N} (hf : ∀ y, f y ∈ U)
    {s : Set M} {x : M} :
    ContMDiffWithinAt IM IN m (fun y => (⟨f y, hf y⟩ : U)) s x ↔ ContMDiffWithinAt IM IN m f s x := by
  constructor
  · intro h
    rw [contMDiffWithinAt_iff_target] at h ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.1 h.1, h.2⟩
  · intro h
    rw [contMDiffWithinAt_iff_target] at h ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩

theorem ContMDiffOn.codRestrict_opens {U : Opens N} {f : M → N} (hf : ∀ y, f y ∈ U) {s : Set M}
    (h : ContMDiffOn IM IN m f s) : ContMDiffOn IM IN m (fun y => (⟨f y, hf y⟩ : U)) s :=
  fun x hx => (contMDiffWithinAt_codRestrict_opens_iff hf).2 (h x hx)

theorem ContMDiff.codRestrict_opens {U : Opens N} {f : M → N} (hf : ∀ y, f y ∈ U)
    (h : ContMDiff IM IN m f) : ContMDiff IM IN m (fun y => (⟨f y, hf y⟩ : U)) :=
  fun x => (contMDiffWithinAt_codRestrict_opens_iff hf).2 (h x)

theorem contMDiffWithinAt_halfSpace_iff {k : ℕ} [NeZero k] {f : M → EuclideanHalfSpace k}
    {s : Set M} {x : M} :
    ContMDiffWithinAt IM (𝓡∂ k) m f s x ↔ ContinuousWithinAt f s x ∧
      ContMDiffWithinAt IM 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) m (Subtype.val ∘ f) s x := by
  rw [contMDiffWithinAt_iff_target, extChartAt_self_eq]
  exact Iff.rfl

end

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

theorem ContMDiffWithinAt.codRestrict_boundary {EX : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {m : WithTop ℕ∞}
    {g : X → W} (hmem : ∀ y, g y ∈ (𝓡∂ (n + 1)).boundary W) {s : Set X} {x : X}
    (hg : ContMDiffWithinAt J (modelWithCornersEuclideanHalfSpace (n + 1)) m g s x) :
    ContMDiffWithinAt J (𝓡 n) m (fun y => (⟨g y, hmem y⟩ : ManifoldBoundary n W)) s x := by
  rw [contMDiffWithinAt_iff_target] at hg ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hg.1, ?_⟩
  have heq : (extChartAt (𝓡 n) (⟨g x, hmem x⟩ : ManifoldBoundary n W)) ∘ (fun y => (⟨g y, hmem y⟩ : ManifoldBoundary n W)) =
      dropFirstCoord n ∘ ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (g x)) ∘ g) := by
    funext y
    simp only [comp_apply, extChartAt, chartAt_eq_boundaryChart, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, id_eq, boundaryChart_apply]
    rfl
  rw [heq]
  exact (dropFirstCoord n).contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hg.2

theorem ContMDiff.codRestrict_boundary {EX : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {m : WithTop ℕ∞}
    {g : X → W} (hmem : ∀ y, g y ∈ (𝓡∂ (n + 1)).boundary W)
    (hg : ContMDiff J (modelWithCornersEuclideanHalfSpace (n + 1)) m g) :
    ContMDiff J (𝓡 n) m (fun y => (⟨g y, hmem y⟩ : ManifoldBoundary n W)) :=
  fun x => ContMDiffWithinAt.codRestrict_boundary hmem (hg x)

section

variable (ε : ℝ)

def collarParam (s : EuclideanHalfSpace 1) : ℝ := ε * (1 - Real.exp (-(s.val 0)))

def collarParamInv (r : ℝ) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 fun _ => max 0 (-Real.log (1 - r / ε)), by simp⟩

lemma collarParam_nonneg (hε : 0 ≤ ε) (s : EuclideanHalfSpace 1) : 0 ≤ collarParam ε s := by
  have : Real.exp (-(s.val 0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [s.2])
  unfold collarParam; nlinarith

lemma collarParam_lt (hε : 0 < ε) (s : EuclideanHalfSpace 1) : collarParam ε s < ε := by
  have := Real.exp_pos (-(s.val 0))
  unfold collarParam; nlinarith

lemma collarParam_mem_Ico (hε : 0 < ε) (s : EuclideanHalfSpace 1) : collarParam ε s ∈ Ico 0 ε :=
  ⟨collarParam_nonneg ε hε.le s, collarParam_lt ε hε s⟩

lemma collarParamInv_val_zero (r : ℝ) :
    (collarParamInv ε r).val 0 = max 0 (-Real.log (1 - r / ε)) := rfl

lemma collarParamInv_collarParam (hε : 0 < ε) (s : EuclideanHalfSpace 1) :
    collarParamInv ε (collarParam ε s) = s := by
  have h1 : 1 - collarParam ε s / ε = Real.exp (-(s.val 0)) := by
    unfold collarParam; field_simp; ring
  apply Subtype.ext
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [collarParamInv_val_zero, h1, Real.log_exp, neg_neg, max_eq_right s.2]

lemma collarParam_collarParamInv (hε : 0 < ε) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ε) :
    collarParam ε (collarParamInv ε r) = r := by
  have hpos : 0 < 1 - r / ε := by
    rw [sub_pos, div_lt_one hε]; exact hr
  have hle : 1 - r / ε ≤ 1 := by
    have : 0 ≤ r / ε := div_nonneg hr0 hε.le
    linarith
  have hlog : Real.log (1 - r / ε) ≤ 0 := Real.log_nonpos hpos.le hle
  unfold collarParam
  rw [collarParamInv_val_zero, max_eq_right (by linarith), neg_neg, Real.exp_log hpos]
  field_simp; ring

lemma contMDiff_collarParam : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (collarParam ε) := by
  have h0 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun s : EuclideanHalfSpace 1 => s.val 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff).comp
      (ModelWithCorners.contMDiff (𝓡∂ 1))
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => ε * (1 - Real.exp (-r))) :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))
  exact h1.comp_contMDiff h0

lemma contMDiffOn_collarParamInv (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (collarParamInv ε) (Ico 0 ε) := by
  intro r hr
  rw [contMDiffWithinAt_halfSpace_iff]
  have hsmooth : ContDiffOn ℝ ∞ (fun r : ℝ => -Real.log (1 - r / ε)) (Iio ε) := by
    refine ((contDiffOn_const.sub (contDiffOn_id.div_const ε)).log fun x hx => ?_).neg
    have : x / ε < 1 := (div_lt_one hε).2 hx
    show (1 : ℝ) - x / ε ≠ 0
    exact (sub_pos.2 this).ne'
  have heq : ∀ r' ∈ Ico (0 : ℝ) ε, (Subtype.val ∘ collarParamInv ε) r' =
      WithLp.toLp 2 (fun _ : Fin 1 => -Real.log (1 - r' / ε)) := by
    intro r' hr'
    have hpos : 0 < 1 - r' / ε := by rw [sub_pos, div_lt_one hε]; exact hr'.2
    have hle : 1 - r' / ε ≤ 1 := by have := div_nonneg hr'.1 hε.le; linarith
    simp only [comp_apply, collarParamInv, max_eq_right (neg_nonneg.2 (Real.log_nonpos hpos.le hle))]
  have h2 : ContDiffOn ℝ ∞ (fun r' : ℝ => WithLp.toLp 2 fun _ : Fin 1 => -Real.log (1 - r' / ε))
      (Ico 0 ε) :=
    (PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.2 fun _ => hsmooth)).mono
      fun r' hr' => hr'.2
  have hval : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (Subtype.val ∘ collarParamInv ε) (Ico 0 ε) r :=
    ((h2 r hr).contMDiffWithinAt).congr (fun r' hr' => heq r' hr') (heq r hr)
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hval.continuousWithinAt, hval⟩

end

namespace SmoothBoundaryFlowEmbedding

variable [T2Space W] [CompactSpace W] (C : SmoothBoundaryFlowEmbedding n W)

def opens : Opens W :=
  ⟨boundaryDefiningFunction n ⁻¹' Iio C.width, isOpen_Iio.preimage contMDiff_boundaryDefiningFunction.continuous⟩

lemma mem_opens_iff {w : W} : w ∈ C.opens ↔ boundaryDefiningFunction n w < C.width := Iff.rfl

lemma mem_preimage_Icc_of_mem_opens {w : W} (hw : w ∈ C.opens) :
    w ∈ (boundaryDefiningFunction n ⁻¹' Icc 0 C.width : Set W) :=
  ⟨boundaryDefiningFunction_nonneg w, le_of_lt hw⟩

def toOpens (p : ManifoldBoundary n W × EuclideanHalfSpace 1) : C.opens :=
  ⟨C.map (p.1, collarParam C.width p.2), by
    rw [mem_opens_iff, C.boundaryDefiningFunction_map p.1 _ (Ico_subset_Icc_self (collarParam_mem_Ico C.width C.width_pos p.2))]
    exact collarParam_lt C.width C.width_pos p.2⟩

def ofOpens (w : C.opens) : ManifoldBoundary n W × EuclideanHalfSpace 1 :=
  (⟨C.footPoint w, C.footPoint_mem_boundary w (C.mem_preimage_Icc_of_mem_opens w.2)⟩,
    collarParamInv C.width (boundaryDefiningFunction n (w : W)))

@[simp] lemma toOpens_coe (p : ManifoldBoundary n W × EuclideanHalfSpace 1) :
    (C.toOpens p : W) = C.map (p.1, collarParam C.width p.2) := rfl

lemma ofOpens_toOpens (p : ManifoldBoundary n W × EuclideanHalfSpace 1) : C.ofOpens (C.toOpens p) = p := by
  obtain ⟨x, s⟩ := p
  have hmem : collarParam C.width s ∈ Icc 0 C.width :=
    Ico_subset_Icc_self (collarParam_mem_Ico C.width C.width_pos s)
  refine Prod.ext (Subtype.ext ?_) ?_
  · show C.footPoint (C.map (x, collarParam C.width s)) = x
    rw [C.footPoint_map x _ hmem]
  · show collarParamInv C.width (boundaryDefiningFunction n (C.map (x, collarParam C.width s))) = s
    rw [C.boundaryDefiningFunction_map x _ hmem, collarParamInv_collarParam C.width C.width_pos]

lemma toOpens_ofOpens (w : C.opens) : C.toOpens (C.ofOpens w) = w := by
  apply Subtype.ext
  show C.map (⟨C.footPoint w, _⟩, collarParam C.width (collarParamInv C.width (boundaryDefiningFunction n (w : W)))) = w
  rw [collarParam_collarParamInv C.width C.width_pos (boundaryDefiningFunction_nonneg _) w.2]
  exact C.map_footPoint w (C.mem_preimage_Icc_of_mem_opens w.2)

lemma contMDiff_toOpens :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ C.toOpens := by
  have h1 : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ManifoldBoundary n W × EuclideanHalfSpace 1 => (p.1, collarParam C.width p.2)) :=
    contMDiff_fst.prodMk ((contMDiff_collarParam C.width).comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) ∞
      (fun p : ManifoldBoundary n W × EuclideanHalfSpace 1 => C.map (p.1, collarParam C.width p.2)) :=
    C.contMDiffOn_map.comp_contMDiff h1 fun p =>
      ⟨mem_univ _, Ico_subset_Icc_self (collarParam_mem_Ico C.width C.width_pos p.2)⟩
  exact ContMDiff.codRestrict_opens _ h2

lemma contMDiff_ofOpens :
    ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ C.ofOpens := by
  have hβ : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : C.opens => boundaryDefiningFunction n (w : W)) :=
    contMDiff_boundaryDefiningFunction.comp contMDiff_subtype_val
  have hfoot : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ (fun w : C.opens => C.footPoint (w : W)) :=
    C.contMDiffOn_footPoint.comp_contMDiff contMDiff_subtype_val
      fun w => C.mem_preimage_Icc_of_mem_opens w.2
  refine (ContMDiff.codRestrict_boundary _ hfoot).prodMk ?_
  exact (contMDiffOn_collarParamInv C.width C.width_pos).comp_contMDiff hβ
    fun w => ⟨boundaryDefiningFunction_nonneg _, w.2⟩

def diffeomorph :
    Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) (modelWithCornersEuclideanHalfSpace (n + 1))
      (ManifoldBoundary n W × EuclideanHalfSpace 1) C.opens ∞ where
  toFun := C.toOpens
  invFun := C.ofOpens
  left_inv := C.ofOpens_toOpens
  right_inv := C.toOpens_ofOpens
  contMDiff_toFun := C.contMDiff_toOpens
  contMDiff_invFun := C.contMDiff_ofOpens

@[simp] lemma diffeomorph_apply_coe (p : ManifoldBoundary n W × EuclideanHalfSpace 1) :
    (C.diffeomorph p : W) = C.map (p.1, collarParam C.width p.2) := rfl

end SmoothBoundaryFlowEmbedding

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
