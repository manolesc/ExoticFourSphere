import MonopoleEquations.BubbleTreeModels.SliceDegree
import MonopoleEquations.BubbleTreeModels.EmbeddingIntoTrivialBundle
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy

variable {r : ℕ} {Y : Type} [TopologicalSpace Y]

theorem det_fderiv_eq_det_fderiv_slice_of_fst_eq (g : ℝ × StandardInnerSpace r → ℝ × StandardInnerSpace r) (t0 : ℝ) (u0 : StandardInnerSpace r) (hg : DifferentiableAt ℝ g (t0, u0))
    (h1 : ∀ᶠ x in 𝓝 (t0, u0), (g x).1 = x.1) :
    (fderiv ℝ g (t0, u0)).det = (fderiv ℝ (fun u => (g (t0, u)).2) u0).det := by
  have hD1 : ∀ a b, (fderiv ℝ g (t0, u0) (a, b)).1 = (1 : ℝ →L[ℝ] ℝ) a := by
    have e1 : HasFDerivAt (fun x => (g x).1)
        ((ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)).comp (fderiv ℝ g (t0, u0))) (t0, u0) :=
      (hasFDerivAt_fst).comp (t0, u0) hg.hasFDerivAt
    have e2 : HasFDerivAt (fun x => (g x).1) (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)) (t0, u0) :=
      hasFDerivAt_fst.congr_of_eventuallyEq h1
    intro a b
    have := congrArg (fun L => L (a, b)) (e1.unique e2)
    simpa using this
  have hD2 : ∀ b, (fderiv ℝ g (t0, u0) (0, b)).2 = fderiv ℝ (fun u => (g (t0, u)).2) u0 b := by
    have e : HasFDerivAt (fun u => (g (t0, u)).2) ((ContinuousLinearMap.snd ℝ ℝ (StandardInnerSpace r)).comp
        ((fderiv ℝ g (t0, u0)).comp (ContinuousLinearMap.inr ℝ ℝ (StandardInnerSpace r)))) u0 :=
      hasFDerivAt_snd.comp u0 (hg.hasFDerivAt.comp u0 (hasFDerivAt_prodMk_right t0 u0))
    intro b
    rw [e.fderiv]; simp
  rw [ChartDeterminantStabilization.det_eq_det_mul_det_of_lowerTriangular _ _ _ hD1 (fun b => hD2 b)]
  simp [ContinuousLinearMap.det]

variable (K : FibredBundleSection r Y) (a : ℝ)

def timeLevelSet : Set Y := {y | K.time y = a}
abbrev TimeSlice : Type := ↥(timeLevelSet K a)

theorem time_val_timeSlice (q : TimeSlice K a) : K.time q.1 = a := q.2

theorem chart_eq_mk_of_time_eq (i : K.chartIndexType) {y : Y} (hy : y ∈ (K.chart i).source) (ht : K.time y = a) :
    K.chart i y = (a, (K.chart i y).2) := Prod.ext ((K.chart_fst_eq_time i y hy).trans ht) rfl

theorem time_chart_symm_mk (i : K.chartIndexType) {u : StandardInnerSpace r} (hu : (a, u) ∈ (K.chart i).target) :
    K.time ((K.chart i).symm (a, u)) = a := by
  rw [← K.chart_fst_eq_time i _ ((K.chart i).map_target hu), (K.chart i).right_inv hu]

open Classical in
def sliceChartInv (q0 : TimeSlice K a) (i : K.chartIndexType) (x : ℝ × StandardInnerSpace r) : TimeSlice K a :=
  if h : K.time ((K.chart i).symm (a, x.2)) = a then ⟨_, h⟩ else q0

theorem sliceChartInv_coe_of_mem_target (q0 : TimeSlice K a) (i : K.chartIndexType) {x : ℝ × StandardInnerSpace r} (hx : (a, x.2) ∈ (K.chart i).target) :
    (sliceChartInv K a q0 i x).1 = (K.chart i).symm (a, x.2) := by
  simp [sliceChartInv, time_chart_symm_mk K a i hx]

theorem contDiff_const_prodMk_snd : ContDiff ℝ ∞ (fun x : ℝ × StandardInnerSpace r => (a, x.2)) := contDiff_const.prodMk contDiff_snd

def sliceChartTarget (i : K.chartIndexType) : Set (ℝ × StandardInnerSpace r) := (fun x : ℝ × StandardInnerSpace r => (a, x.2)) ⁻¹' (K.chart i).target

theorem isOpen_sliceChartTarget (i : K.chartIndexType) : IsOpen (sliceChartTarget K a i) :=
  (K.chart i).open_target.preimage (contDiff_const_prodMk_snd a).continuous

theorem mem_sliceChartTarget (i : K.chartIndexType) {y : Y} (hy : y ∈ (K.chart i).source) (ht : K.time y = a) (τ : ℝ) :
    (τ, (K.chart i y).2) ∈ sliceChartTarget K a i := by
  show (a, (K.chart i y).2) ∈ (K.chart i).target
  rw [← chart_eq_mk_of_time_eq K a i hy ht]; exact (K.chart i).map_source hy

def sliceProdChart (q0 : TimeSlice K a) (i : K.chartIndexType) : OpenPartialHomeomorph (TimeSlice K a × ℝ) (ℝ × StandardInnerSpace r) where
  toFun p := (p.2, (K.chart i p.1.1).2)
  invFun x := (sliceChartInv K a q0 i x, x.1)
  source := {p | p.1.1 ∈ (K.chart i).source}
  target := sliceChartTarget K a i
  map_source' p hp := mem_sliceChartTarget K a i hp (time_val_timeSlice K a p.1) p.2
  map_target' x hx := by
    show (sliceChartInv K a q0 i x).1 ∈ (K.chart i).source
    rw [sliceChartInv_coe_of_mem_target K a q0 i hx]; exact (K.chart i).map_target hx
  left_inv' p hp := by
    have hp' : p.1.1 ∈ (K.chart i).source := hp
    have hx : (a, (K.chart i p.1.1).2) ∈ (K.chart i).target := mem_sliceChartTarget K a i hp' (time_val_timeSlice K a p.1) p.2
    refine Prod.ext (Subtype.ext ?_) rfl
    show (sliceChartInv K a q0 i (p.2, (K.chart i p.1.1).2)).1 = p.1.1
    rw [sliceChartInv_coe_of_mem_target K a q0 i (x := (p.2, (K.chart i p.1.1).2)) hx, ← chart_eq_mk_of_time_eq K a i hp' (time_val_timeSlice K a p.1),
      (K.chart i).left_inv hp']
  right_inv' x hx := by
    show (x.1, (K.chart i (sliceChartInv K a q0 i x).1).2) = x
    rw [sliceChartInv_coe_of_mem_target K a q0 i hx, (K.chart i).right_inv hx]
  open_source := (K.chart i).open_source.preimage (continuous_subtype_val.comp continuous_fst)
  open_target := isOpen_sliceChartTarget K a i
  continuousOn_toFun := by
    refine continuous_snd.continuousOn.prodMk ?_
    exact continuous_snd.comp_continuousOn ((K.chart i).continuousOn.comp
      (continuous_subtype_val.comp continuous_fst).continuousOn fun _ h => h)
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ continuous_fst.continuousOn
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun x : ℝ × StandardInnerSpace r => (K.chart i).symm (a, x.2)) ?_ fun x hx => by
      simp only [Function.comp]; exact sliceChartInv_coe_of_mem_target K a q0 i hx
    exact (K.chart i).continuousOn_symm.comp (contDiff_const_prodMk_snd a).continuous.continuousOn fun _ h => h

theorem mem_sliceProdChart_transition_domain_iff (q0 : TimeSlice K a) (i j : K.chartIndexType) (x : ℝ × StandardInnerSpace r) :
    x ∈ (sliceProdChart K a q0 j).target ∩ (sliceProdChart K a q0 j).symm ⁻¹' (sliceProdChart K a q0 i).source ↔
    (a, x.2) ∈ (K.chart j).target ∩ (K.chart j).symm ⁻¹' (K.chart i).source := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (sliceChartInv K a q0 j x).1 ∈ (K.chart i).source := h2
    rwa [sliceChartInv_coe_of_mem_target K a q0 j h1] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show (sliceChartInv K a q0 j x).1 ∈ (K.chart i).source
    rw [sliceChartInv_coe_of_mem_target K a q0 j h1]; exact h2

theorem sliceProdChart_trans_apply (q0 : TimeSlice K a) (i j : K.chartIndexType) {x : ℝ × StandardInnerSpace r}
    (hx : x ∈ (sliceProdChart K a q0 j).target ∩ (sliceProdChart K a q0 j).symm ⁻¹' (sliceProdChart K a q0 i).source) :
    (sliceProdChart K a q0 i ∘ (sliceProdChart K a q0 j).symm) x = (x.1, ((K.chart i ∘ (K.chart j).symm) (a, x.2)).2) := by
  have h1 : (sliceChartInv K a q0 j x).1 = (K.chart j).symm (a, x.2) := sliceChartInv_coe_of_mem_target K a q0 j hx.1
  show (x.1, (K.chart i (sliceChartInv K a q0 j x).1).2) = _
  rw [h1]; rfl

end MonopoleEquations.SignedZeroCountHomotopy
