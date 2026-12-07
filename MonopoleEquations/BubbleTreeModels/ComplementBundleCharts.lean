import MonopoleEquations.BubbleTreeModels.EmbeddingIntoTrivialBundle
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.ChartDeterminantStabilization

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace EmbeddingIntoTrivial
variable (S : EmbeddingIntoTrivial K G)

def complementTotalSet : Set (Y × StandardInnerSpace r × G) :=
  {p | p.1 ∈ S.region ∧ ∀ i, p.1 ∈ (K.chart i).source → S.leftInverse i p.1 p.2.2 = 0}

abbrev ComplementTotalSpace : Type := S.complementTotalSet

def chartRegion (i : K.chartIndexType) : Set (ℝ × StandardInnerSpace r) := (K.chart i).target ∩ (K.chart i).symm ⁻¹' S.region

theorem isOpen_chartRegion (i : K.chartIndexType) : IsOpen (S.chartRegion i) := (K.chart i).isOpen_inter_preimage_symm S.isOpen

def chartInvFun (i : K.chartIndexType) (z : (ℝ × StandardInnerSpace r) × G) : Y × StandardInnerSpace r × G :=
  ((K.chart i).symm z.1, -S.leftInverse i ((K.chart i).symm z.1) z.2,
    z.2 - S.embedding i ((K.chart i).symm z.1) (S.leftInverse i ((K.chart i).symm z.1) z.2))

theorem chartInvFun_mem_complementTotalSet (i : K.chartIndexType) {z : (ℝ × StandardInnerSpace r) × G} (hz : z.1 ∈ S.chartRegion i) : S.chartInvFun i z ∈ S.complementTotalSet := by
  refine ⟨hz.2, fun j hj => ?_⟩
  have hi := (K.chart i).map_target hz.1
  rw [S.leftInverse_transition j i _ ⟨hj, hi⟩]
  simp [chartInvFun, S.leftInverse_embedding i _ hi hz.2]

open Classical in
def chartInvFunOrDefault (p0 : S.ComplementTotalSpace) (i : K.chartIndexType) (z : (ℝ × StandardInnerSpace r) × G) : S.ComplementTotalSpace :=
  if h : S.chartInvFun i z ∈ S.complementTotalSet then ⟨S.chartInvFun i z, h⟩ else p0

theorem inv_apply_val (p0 : S.ComplementTotalSpace) (i : K.chartIndexType) {z : (ℝ × StandardInnerSpace r) × G} (hz : z.1 ∈ S.chartRegion i) :
    (S.chartInvFunOrDefault p0 i z).1 = S.chartInvFun i z := by
  simp [chartInvFunOrDefault, S.chartInvFun_mem_complementTotalSet i hz]

theorem continuousOn_embedding (i : K.chartIndexType) : ContinuousOn (S.embedding i) (K.chart i).source :=
  (((S.contDiffOn_embedding i).continuousOn.comp (K.chart i).continuousOn (K.chart i).mapsTo)).congr fun z hz => by
    simp [(K.chart i).left_inv hz]

theorem contDiffOn_embedding_chart_symm (i : K.chartIndexType) : ContDiffOn ℝ ∞ (fun z : (ℝ × StandardInnerSpace r) × G => S.embedding i ((K.chart i).symm z.1))
    (S.chartRegion i ×ˢ univ) := (S.contDiffOn_embedding i).comp contDiff_fst.contDiffOn fun _ h => h.1.1

theorem contDiffOn_leftInverse_chart_symm (i : K.chartIndexType) : ContDiffOn ℝ ∞ (fun z : (ℝ × StandardInnerSpace r) × G => S.leftInverse i ((K.chart i).symm z.1) z.2)
    (S.chartRegion i ×ˢ univ) := ((S.contDiffOn_leftInverse_chart i).comp contDiff_fst.contDiffOn fun _ h => h.1).clm_apply
      contDiff_snd.contDiffOn

def complementChart (p0 : S.ComplementTotalSpace) (i : K.chartIndexType) : OpenPartialHomeomorph S.ComplementTotalSpace ((ℝ × StandardInnerSpace r) × G) where
  toFun p := (K.chart i p.1.1, p.1.2.2 - S.embedding i p.1.1 p.1.2.1)
  invFun := S.chartInvFunOrDefault p0 i
  source := {p | p.1.1 ∈ (K.chart i).source}
  target := S.chartRegion i ×ˢ univ
  map_source' p hp := ⟨⟨(K.chart i).map_source hp, by
    simp only [mem_preimage]; rw [(K.chart i).left_inv hp]; exact p.2.1⟩, trivial⟩
  map_target' z hz := by
    simp only [mem_ofPred_eq]; rw [S.inv_apply_val p0 i hz.1]; exact (K.chart i).map_target hz.1.1
  left_inv' p hp := by
    apply Subtype.ext
    rw [S.inv_apply_val p0 i ⟨(K.chart i).map_source hp, by
      simp only [mem_preimage]; rw [(K.chart i).left_inv hp]; exact p.2.1⟩]
    have hp' : p.1.1 ∈ (K.chart i).source := hp
    simp [chartInvFun, (K.chart i).left_inv hp', p.2.2 i hp', S.leftInverse_embedding i _ hp' p.2.1]
  right_inv' z hz := by
    rw [S.inv_apply_val p0 i hz.1]
    simp [chartInvFun, (K.chart i).right_inv hz.1.1]
  open_source := (K.chart i).open_source.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := (S.isOpen_chartRegion i).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : Continuous fun p : S.ComplementTotalSpace => p.1.1 := continuous_fst.comp continuous_subtype_val
    refine ((K.chart i).continuousOn.comp h1.continuousOn fun _ h => h).prodMk
      (ContinuousOn.sub (by fun_prop) (ContinuousOn.clm_apply
        ((S.continuousOn_embedding i).comp h1.continuousOn fun _ h => h) (by fun_prop)))
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := S.chartInvFun i) ?_ fun z hz => S.inv_apply_val p0 i hz.1
    refine ((K.chart i).continuousOn_symm.comp continuous_fst.continuousOn fun _ h => h.1.1).prodMk
      ((S.contDiffOn_leftInverse_chart_symm i).continuousOn.neg.prodMk (continuous_snd.continuousOn.sub
        ((S.contDiffOn_embedding_chart_symm i).continuousOn.clm_apply (S.contDiffOn_leftInverse_chart_symm i).continuousOn)))

theorem complementChart_symm_fst_eq_chartInvFun (p0 : S.ComplementTotalSpace) (i : K.chartIndexType) {z : (ℝ × StandardInnerSpace r) × G} (hz : z ∈ (S.complementChart p0 i).target) :
    ((S.complementChart p0 i).symm z).1 = S.chartInvFun i z := S.inv_apply_val p0 i hz.1

def fibreTransition (i j : K.chartIndexType) (x : ℝ × StandardInnerSpace r) : G →L[ℝ] G :=
  1 + S.embedding j ((K.chart j).symm x) ∘L ((K.transition j i ((K.chart j).symm x) - 1) ∘L S.leftInverse j ((K.chart j).symm x))

def transitionDomain (i j : K.chartIndexType) : Set (ℝ × StandardInnerSpace r) := S.chartRegion j ∩ (K.chart j).symm ⁻¹' (K.chart i).source

theorem isOpen_transitionDomain (i j : K.chartIndexType) : IsOpen (S.transitionDomain i j) := by
  have := (K.chart j).isOpen_inter_preimage_symm (S.isOpen.inter (K.chart i).open_source)
  rwa [preimage_inter, ← inter_assoc] at this

theorem contDiffOn_fibreTransition (i j : K.chartIndexType) : ContDiffOn ℝ ∞ (S.fibreTransition i j) (S.transitionDomain i j) :=
  contDiffOn_const.add (((S.contDiffOn_embedding j).mono fun _ h => h.1.1).clm_comp
    ((((contDiffOn_transition_comp_chart_symm K j i).mono fun _ h => ⟨h.1.1, h.2⟩).sub contDiffOn_const).clm_comp
      ((S.contDiffOn_leftInverse_chart j).mono fun _ h => h.1)))

def chartTransition (i j : K.chartIndexType) (z : (ℝ × StandardInnerSpace r) × G) : (ℝ × StandardInnerSpace r) × G :=
  ((K.chart i ∘ (K.chart j).symm) z.1, S.fibreTransition i j z.1 z.2)

theorem contDiffOn_chartTransition (i j : K.chartIndexType) : ContDiffOn ℝ ∞ (S.chartTransition i j) (S.transitionDomain i j ×ˢ univ) :=
  ((K.contDiffOn_chart_trans i j).comp contDiff_fst.contDiffOn fun _ h => ⟨h.1.1.1, h.1.2⟩).prodMk
    (((S.contDiffOn_fibreTransition i j).comp contDiff_fst.contDiffOn fun _ h => h.1).clm_apply contDiff_snd.contDiffOn)

theorem complementChart_target_inter_preimage_source_eq (p0 : S.ComplementTotalSpace) (i j : K.chartIndexType) :
    (S.complementChart p0 j).target ∩ (S.complementChart p0 j).symm ⁻¹' (S.complementChart p0 i).source = S.transitionDomain i j ×ˢ univ := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((S.complementChart p0 j).symm z).1.1 ∈ (K.chart i).source := h2
    rw [S.complementChart_symm_fst_eq_chartInvFun p0 j h1] at h3
    exact ⟨⟨h1.1, h3⟩, trivial⟩
  · rintro ⟨⟨h1, h2⟩, -⟩
    refine ⟨⟨h1, trivial⟩, ?_⟩
    change ((S.complementChart p0 j).symm z).1.1 ∈ (K.chart i).source
    rw [S.complementChart_symm_fst_eq_chartInvFun p0 j ⟨h1, trivial⟩]; exact h2

theorem complementChart_comp_symm_eq_chartTransition (p0 : S.ComplementTotalSpace) (i j : K.chartIndexType) {z : (ℝ × StandardInnerSpace r) × G} (hz : z ∈ S.transitionDomain i j ×ˢ (univ : Set G)) :
    S.complementChart p0 i ((S.complementChart p0 j).symm z) = S.chartTransition i j z := by
  change (K.chart i ((S.complementChart p0 j).symm z).1.1, ((S.complementChart p0 j).symm z).1.2.2 -
    S.embedding i ((S.complementChart p0 j).symm z).1.1 ((S.complementChart p0 j).symm z).1.2.1) = _
  rw [S.complementChart_symm_fst_eq_chartInvFun p0 j ⟨hz.1.1, trivial⟩]
  simp only [chartInvFun, chartTransition, fibreTransition, Function.comp, map_neg,
    S.embedding_transition i j _ ⟨hz.1.2, (K.chart j).map_target hz.1.1.1⟩]
  simp
  abel

theorem det_fderiv_chartTransition [FiniteDimensional ℝ G] (i j : K.chartIndexType) {z : (ℝ × StandardInnerSpace r) × G}
    (hz : z ∈ S.transitionDomain i j ×ˢ (univ : Set G)) : (fderiv ℝ (S.chartTransition i j) z).det =
      (fderiv ℝ (K.chart i ∘ (K.chart j).symm) z.1).det * (K.transition j i ((K.chart j).symm z.1)).det := by
  have hV := (S.isOpen_transitionDomain i j).mem_nhds hz.1
  have h1 : HasFDerivAt (K.chart i ∘ (K.chart j).symm) (fderiv ℝ (K.chart i ∘ (K.chart j).symm) z.1) z.1 :=
    ((((K.contDiffOn_chart_trans i j).mono fun _ h => ⟨h.1.1, h.2⟩).contDiffAt hV).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (S.fibreTransition i j) (fderiv ℝ (S.fibreTransition i j) z.1) z.1 :=
    (((S.contDiffOn_fibreTransition i j).contDiffAt hV).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h1.comp z hasFDerivAt_fst).prodMk
    ((h2.comp z hasFDerivAt_fst).clm_apply hasFDerivAt_snd)
  have h4 : HasFDerivAt (S.chartTransition i j) _ z := h3
  rw [h4.fderiv, det_eq_det_mul_det_of_lowerTriangular _ (fderiv ℝ (K.chart i ∘ (K.chart j).symm) z.1) (S.fibreTransition i j z.1) (by simp) (by simp)]
  congr 1
  rw [fibreTransition, det_one_add_comp_comm]
  congr 1
  ext1 v
  simp [S.leftInverse_embedding j _ ((K.chart j).map_target hz.1.1.1) hz.1.1.2]

end EmbeddingIntoTrivial
end MonopoleEquations.ChartDeterminantStabilization
