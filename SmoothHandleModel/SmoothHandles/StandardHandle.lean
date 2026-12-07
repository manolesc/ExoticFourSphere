import SmoothHandleModel.SmoothHandles.InteriorTubeComplement

open scoped Manifold ContDiff Topology
open Set Function Topology Metric

noncomputable section

namespace SmoothHandleModel

universe u

open ClassicalDifferentialTopology.ClassicalTopology ClassicalDifferentialTopology.ClassicalTopology.ProductWithInterval ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar SmoothOpenBallEmbedding OpenTubularNeighborhood
open scoped EuclideanSpace
open Fact.Manifold

section

variable (k : ℕ)

abbrev OpenBallThreeQuarters : Type := ↥(ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4))

variable {k}

lemma abs_apply_zero_lt_three_quarters (x : OpenBallThreeQuarters k) : |(x : EuclideanSpace ℝ (Fin (k + 1))) 0| < 3 / 4 :=
  lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin (k + 1))) 0)
    (mem_ball_zero_iff.1 x.2)

lemma add_unitVector_apply_zero (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (x + (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))) 0 = x 0 + 1 := by
  simp

lemma add_unitVector_apply_zero_pos (x : OpenBallThreeQuarters k) :
    0 < ((x : EuclideanSpace ℝ (Fin (k + 1))) +
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))) 0 := by
  rw [add_unitVector_apply_zero]; have := abs_apply_zero_lt_three_quarters x; rw [abs_lt] at this; linarith

instance instNonemptyOpenBallThreeQuarters : Nonempty (OpenBallThreeQuarters k) := ⟨⟨0, by simp⟩⟩

namespace OpenBallThreeQuarters

def chartToFun (x : OpenBallThreeQuarters k) : EuclideanHalfSpace (k + 1) :=
  ⟨(x : EuclideanSpace ℝ (Fin (k + 1))) +
    (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))), (add_unitVector_apply_zero_pos x).le⟩

open scoped Classical in
def chartInvFun (h : EuclideanHalfSpace (k + 1)) : OpenBallThreeQuarters k :=
  if hh : h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
      ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4) then
    ⟨h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))), hh⟩
  else ⟨0, by simp⟩

lemma chartInvFun_of_mem {h : EuclideanHalfSpace (k + 1)}
    (hh : h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
      ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)) :
    (chartInvFun h : OpenBallThreeQuarters k) =
      ⟨h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))), hh⟩ := by
  unfold chartInvFun; rw [dif_pos hh]

def translationChart : OpenPartialHomeomorph (OpenBallThreeQuarters k) (EuclideanHalfSpace (k + 1)) where
  toFun := chartToFun
  invFun := chartInvFun
  source := univ
  target := {h | h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
    ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)}
  map_source' x _ := by
    show (x : EuclideanSpace ℝ (Fin (k + 1))) +
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) -
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
        ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)
    rw [add_sub_cancel_right]; exact x.2
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    have hh : (chartToFun x).val -
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
        ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4) := by
      show (x : EuclideanSpace ℝ (Fin (k + 1))) +
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) -
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
          ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)
      rw [add_sub_cancel_right]; exact x.2
    rw [chartInvFun_of_mem hh]
    exact Subtype.ext (add_sub_cancel_right (x : EuclideanSpace ℝ (Fin (k + 1)))
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))))
  right_inv' h hh := by
    rw [chartInvFun_of_mem hh]; apply Subtype.ext
    show h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) +
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) = h.val
    rw [sub_add_cancel]
  open_source := isOpen_univ
  open_target := isOpen_ball.preimage (continuous_subtype_val.sub continuous_const)
  continuousOn_toFun := ((continuous_subtype_val.add continuous_const).subtype_mk _).continuousOn
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (continuous_subtype_val.sub continuous_const).continuousOn.congr fun h hh => by
      show ((chartInvFun h : OpenBallThreeQuarters k) : EuclideanSpace ℝ (Fin (k + 1))) =
        h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))
      rw [chartInvFun_of_mem hh]

@[simp] lemma translationChart_apply_coe (x : OpenBallThreeQuarters k) :
    (translationChart x).val = (x : EuclideanSpace ℝ (Fin (k + 1))) +
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) := rfl

@[simp] lemma translationChart_source :
    (translationChart : OpenPartialHomeomorph (OpenBallThreeQuarters k) (EuclideanHalfSpace (k + 1))).source = univ := rfl

lemma translationChart_target : (translationChart : OpenPartialHomeomorph (OpenBallThreeQuarters k) (EuclideanHalfSpace (k + 1))).target =
    {h | h.val - (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ∈
      ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)} := rfl

instance instChartedSpaceHalfSpace : ChartedSpace (EuclideanHalfSpace (k + 1)) (OpenBallThreeQuarters k) where
  atlas := {translationChart}
  chartAt _ := translationChart
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_singleton _

lemma chartAt_eq_translationChart (x : OpenBallThreeQuarters k) : chartAt (EuclideanHalfSpace (k + 1)) x = translationChart := rfl

instance instIsManifoldHalfSpace : IsManifold (𝓡∂ (k + 1)) ∞ (OpenBallThreeQuarters k) := by
  apply isManifold_of_contDiffOn
  rintro e e' (rfl : e = translationChart) (rfl : e' = translationChart)
  refine contDiffOn_id.congr fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := hy
  simp only [comp_apply, id]
  show (𝓡∂ (k + 1)) (translationChart (translationChart.symm ((𝓡∂ (k + 1)).symm y))) = y
  rw [translationChart.right_inv, (𝓡∂ (k + 1)).right_inv hy2]
  simpa [OpenPartialHomeomorph.trans_source] using hy1

lemma isInteriorPoint (x : OpenBallThreeQuarters k) : (𝓡∂ (k + 1)).IsInteriorPoint x := by
  show x ∈ (𝓡∂ (k + 1)).interior (OpenBallThreeQuarters k)
  rw [mem_interior_iff_of_mem_atlas (mem_singleton translationChart) (mem_univ x)]
  exact add_unitVector_apply_zero_pos x

lemma modelInterior_eq_univ : (𝓡∂ (k + 1)).interior (OpenBallThreeQuarters k) = univ :=
  eq_univ_of_forall fun x => isInteriorPoint x

lemma boundary_eq_empty : (𝓡∂ (k + 1)).boundary (OpenBallThreeQuarters k) = ∅ := by
  rw [← ModelWithCorners.compl_interior, modelInterior_eq_univ, compl_univ]

lemma contMDiff_translationChart :
    ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ (translationChart : OpenBallThreeQuarters k → EuclideanHalfSpace (k + 1)) := by
  have h := contMDiffOn_chart (I := (𝓡∂ (k + 1))) (n := ∞) (x := (⟨0, by simp⟩ : OpenBallThreeQuarters k))
  rw [chartAt_eq_translationChart, translationChart_source] at h
  exact contMDiffOn_univ.1 h

theorem contMDiff_subtypeVal : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
    (Subtype.val : OpenBallThreeQuarters k → EuclideanSpace ℝ (Fin (k + 1))) := by
  have h : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun x : OpenBallThreeQuarters k => (𝓡∂ (k + 1)) (translationChart x) -
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))) :=
    ((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (k + 1)))).sub
      (contDiff_const (c := (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (k + 1)))))).contMDiff.comp
      ((𝓡∂ (k + 1)).contMDiff.comp contMDiff_translationChart)
  refine h.congr fun x => ?_
  show (x : EuclideanSpace ℝ (Fin (k + 1))) = (x : EuclideanSpace ℝ (Fin (k + 1))) +
    (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) -
    (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))
  rw [add_sub_cancel_right]

open scoped Classical in
def restrictToBall (x : EuclideanSpace ℝ (Fin (k + 1))) : OpenBallThreeQuarters k :=
  if hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4) then ⟨x, hx⟩ else ⟨0, by simp⟩

lemma restrictToBall_of_mem {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)) :
    (restrictToBall x : OpenBallThreeQuarters k) = ⟨x, hx⟩ := by
  unfold restrictToBall; rw [dif_pos hx]

theorem contMDiffOn_restrictToBall : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡∂ (k + 1)) ∞
    (restrictToBall : EuclideanSpace ℝ (Fin (k + 1)) → OpenBallThreeQuarters k)
    (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)) := by
  rw [contMDiffOn_iff_target]
  refine ⟨?_, fun y => ?_⟩
  · refine (IsInducing.subtypeVal.continuousOn_iff).2 (continuousOn_id.congr fun x hx => ?_)
    show ((restrictToBall x : OpenBallThreeQuarters k) : EuclideanSpace ℝ (Fin (k + 1))) = x
    rw [restrictToBall_of_mem hx]
  · refine (((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (k + 1)))).add
      (contDiff_const (c := (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (k + 1)))))).contDiffOn.contMDiffOn).congr ?_
    rintro x ⟨hx, -⟩
    show (𝓡∂ (k + 1)) (translationChart (restrictToBall x : OpenBallThreeQuarters k)) =
      x + (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))
    rw [restrictToBall_of_mem hx]; rfl

@[simp] lemma coe_restrictToBall {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)) :
    ((restrictToBall x : OpenBallThreeQuarters k) : EuclideanSpace ℝ (Fin (k + 1))) = x := by
  rw [restrictToBall_of_mem hx]

end OpenBallThreeQuarters

end

section

variable {k b n : ℕ} (hn : k + b = n) (N : Type u) [TopologicalSpace N]

@[nolint unusedArguments]
def Handle (_hn : k + b = n) (N : Type u) : Type u :=
  ↥(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N

namespace Handle

instance instTopologicalSpace : TopologicalSpace (Handle hn N) :=
  inferInstanceAs (TopologicalSpace (↥(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N))

variable {hn N}

def mk (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : ‖x‖ ≤ 1) (y : N) : Handle hn N :=
  (⟨x, mem_closedBall_zero_iff.2 hx⟩, y)

def ballCoord (q : Handle hn N) : EuclideanSpace ℝ (Fin (k + 1)) :=
  ((q : ↥(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N).1 : EuclideanSpace ℝ (Fin (k + 1)))

def fiberCoord (q : Handle hn N) : N := (q : ↥(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N).2

omit [TopologicalSpace N] in
@[simp] lemma ballCoord_mk (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : ‖x‖ ≤ 1) (y : N) :
    ballCoord (mk x hx y : Handle hn N) = x := rfl

omit [TopologicalSpace N] in
@[simp] lemma fiberCoord_mk (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : ‖x‖ ≤ 1) (y : N) :
    fiberCoord (mk x hx y : Handle hn N) = y := rfl

omit [TopologicalSpace N] in
lemma norm_ballCoord_le_one (q : Handle hn N) : ‖ballCoord q‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (q : ↥(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N).1.2

omit [TopologicalSpace N] in
@[ext] lemma ext {q q' : Handle hn N} (h1 : ballCoord q = ballCoord q') (h2 : fiberCoord q = fiberCoord q') : q = q' :=
  Prod.ext (Subtype.ext h1) h2

omit [TopologicalSpace N] in
lemma mk_ballCoord_fiberCoord (q : Handle hn N) : mk (ballCoord q) (norm_ballCoord_le_one q) (fiberCoord q) = q := rfl

lemma continuous_ballCoord : Continuous (ballCoord : Handle hn N → EuclideanSpace ℝ (Fin (k + 1))) :=
  continuous_subtype_val.comp continuous_fst

lemma continuous_fiberCoord : Continuous (fiberCoord : Handle hn N → N) := continuous_snd

lemma continuous_mk {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin (k + 1))} {g : X → N}
    (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ 1)
    (hg : Continuous g) : Continuous fun x => (mk (f x) (h x) (g x) : Handle hn N) :=
  (hf.subtype_mk _).prodMk hg

def interiorInclusion (p : OpenBallThreeQuarters k × N) : Handle hn N :=
  mk (p.1 : EuclideanSpace ℝ (Fin (k + 1))) (by linarith [mem_ball_zero_iff.1 p.1.2]) p.2

omit [TopologicalSpace N] in
@[simp] lemma ballCoord_interiorInclusion (p : OpenBallThreeQuarters k × N) :
    ballCoord (interiorInclusion p : Handle hn N) = (p.1 : EuclideanSpace ℝ (Fin (k + 1))) := rfl

omit [TopologicalSpace N] in
@[simp] lemma fiberCoord_interiorInclusion (p : OpenBallThreeQuarters k × N) : fiberCoord (interiorInclusion p : Handle hn N) = p.2 := rfl

omit [TopologicalSpace N] in
lemma range_interiorInclusion : range (interiorInclusion : OpenBallThreeQuarters k × N → Handle hn N) = {q | ‖ballCoord q‖ < 3 / 4} := by
  ext q; constructor
  · rintro ⟨p, rfl⟩; exact mem_ball_zero_iff.1 p.1.2
  · intro hq; exact ⟨(⟨ballCoord q, mem_ball_zero_iff.2 hq⟩, fiberCoord q), rfl⟩

omit [TopologicalSpace N] in
lemma norm_ballCoord_lt_of_mem_range_interiorInclusion {q : Handle hn N} (h : q ∈ range (interiorInclusion : OpenBallThreeQuarters k × N → Handle hn N)) :
    ‖ballCoord q‖ < 3 / 4 := by
  rw [range_interiorInclusion] at h; exact h

lemma isOpen_range_interiorInclusion : IsOpen (range (interiorInclusion : OpenBallThreeQuarters k × N → Handle hn N)) := by
  rw [range_interiorInclusion]; exact isOpen_lt continuous_ballCoord.norm continuous_const

def interiorInclusionHomeomorph : OpenBallThreeQuarters k × N ≃ₜ ↥(range (interiorInclusion : OpenBallThreeQuarters k × N → Handle hn N)) where
  toFun p := ⟨interiorInclusion p, p, rfl⟩
  invFun q := (⟨ballCoord (q : Handle hn N), mem_ball_zero_iff.2 (norm_ballCoord_lt_of_mem_range_interiorInclusion q.2)⟩, fiberCoord (q : Handle hn N))
  left_inv _ := Prod.ext (Subtype.ext rfl) rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_mk (continuous_subtype_val.comp continuous_fst) _ continuous_snd).subtype_mk _
  continuous_invFun := ((continuous_ballCoord.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_fiberCoord.comp continuous_subtype_val)

lemma isOpenEmbedding_interiorInclusion : IsOpenEmbedding (interiorInclusion : OpenBallThreeQuarters k × N → Handle hn N) := by
  have : (interiorInclusion : OpenBallThreeQuarters k × N → Handle hn N) = Subtype.val ∘ interiorInclusionHomeomorph := rfl
  rw [this]; exact isOpen_range_interiorInclusion.isOpenEmbedding_subtypeVal.comp interiorInclusionHomeomorph.isOpenEmbedding

def collarBallCoord (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - (q.2 : ℝ)) • (q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))

omit [TopologicalSpace N] in
lemma norm_collarBallCoord (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    ‖collarBallCoord q‖ = 1 - (q.2 : ℝ) := by
  rw [collarBallCoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [q.2.2.2]), norm_eq_of_mem_sphere,
    mul_one]

def collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) :=
  ⟨{q | (q.2 : ℝ) < 1 / 2}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩

lemma mem_collarDomain_iff (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    q ∈ (collarDomain : TopologicalSpace.Opens
      (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) ↔
      (q.2 : ℝ) < 1 / 2 := Iff.rfl

instance instNonemptyCollarDomain [Nonempty N] :
    Nonempty (collarDomain : TopologicalSpace.Opens
      (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) :=
  ⟨⟨((northPole, Classical.arbitrary N), ⊥), by rw [mem_collarDomain_iff, Set.Icc.coe_bot]; norm_num⟩⟩

def collarInclusion (q : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)))) : Handle hn N :=
  mk (collarBallCoord (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)))
    (by
      rw [norm_collarBallCoord]
      linarith [(q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) ×
        (Icc (0 : ℝ) 1 : Set ℝ)).2.2.1])
    (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)).1.2

@[simp] lemma ballCoord_collarInclusion (q : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)))) :
    ballCoord (collarInclusion q : Handle hn N) =
      collarBallCoord (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) := rfl

@[simp] lemma fiberCoord_collarInclusion (q : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)))) :
    fiberCoord (collarInclusion q : Handle hn N) =
      (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)).1.2 := rfl

lemma half_lt_norm_ballCoord_collarInclusion (q : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)))) :
    1 / 2 < ‖ballCoord (collarInclusion q : Handle hn N)‖ := by
  rw [ballCoord_collarInclusion, norm_collarBallCoord]; linarith [(mem_collarDomain_iff _).1 q.2]

def collarPoint (x : EuclideanSpace ℝ (Fin (k + 1))) (h1 : 1 / 2 < ‖x‖) (h2 : ‖x‖ ≤ 1) (y : N) :
    ↥(collarDomain : TopologicalSpace.Opens
      (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) :=
  ⟨((radialProjection x, y), ⟨1 - ‖x‖, by constructor <;> linarith⟩), by
    rw [mem_collarDomain_iff]; show 1 - ‖x‖ < 1 / 2; linarith⟩

lemma collarBallCoord_collarPoint (x : EuclideanSpace ℝ (Fin (k + 1))) (h1 : 1 / 2 < ‖x‖) (h2 : ‖x‖ ≤ 1) (y : N) :
    collarBallCoord ((collarPoint x h1 h2 y : ↥collarDomain) :
      ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) = x := by
  have hx : x ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  show (1 - (1 - ‖x‖)) • ((radialProjection x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :
    EuclideanSpace ℝ (Fin (k + 1))) = x
  rw [sub_sub_cancel, radialProjection_coe hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

lemma range_collarInclusion : range (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N) =
    {q | 1 / 2 < ‖ballCoord q‖} := by
  ext q; constructor
  · rintro ⟨p, rfl⟩; exact half_lt_norm_ballCoord_collarInclusion p
  · intro hq
    refine ⟨collarPoint (ballCoord q) hq (norm_ballCoord_le_one q) (fiberCoord q), ?_⟩
    ext
    · rw [ballCoord_collarInclusion, collarBallCoord_collarPoint]
    · rfl

lemma half_lt_norm_ballCoord_of_mem_range_collarInclusion {q : Handle hn N} (h : q ∈ range (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N)) :
    1 / 2 < ‖ballCoord q‖ := by
  rw [range_collarInclusion] at h; exact h

lemma isOpen_range_collarInclusion : IsOpen (range (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N)) := by
  rw [range_collarInclusion]; exact isOpen_lt continuous_const continuous_ballCoord.norm

lemma injective_collarInclusion : Injective (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N) := by
  intro q q' h
  have h1 : collarBallCoord (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) =
      collarBallCoord (q' : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) :=
    congrArg ballCoord h
  have h2 : (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)).1.2 =
      (q' : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)).1.2 :=
    congrArg fiberCoord h
  have ht : ((q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) ×
      (Icc (0 : ℝ) 1 : Set ℝ)).2 : ℝ) =
      (q' : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)).2 := by
    have := congrArg norm h1; rw [norm_collarBallCoord, norm_collarBallCoord] at this; linarith
  have hpos : (0 : ℝ) < 1 - (q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) ×
      (Icc (0 : ℝ) 1 : Set ℝ)).2 := by
    linarith [(mem_collarDomain_iff _).1 q.2]
  have hv : ((q : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) ×
      (Icc (0 : ℝ) 1 : Set ℝ)).1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (q' : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)).1.1 := by
    rw [collarBallCoord, collarBallCoord, ← ht] at h1
    exact smul_right_injective (EuclideanSpace ℝ (Fin (k + 1))) hpos.ne' h1
  exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext hv) h2) (Subtype.ext ht))

def collarInclusionInv (q : ↥(range (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N))) :
    ↥(collarDomain : TopologicalSpace.Opens
      (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) :=
  collarPoint (ballCoord (q : Handle hn N)) (half_lt_norm_ballCoord_of_mem_range_collarInclusion q.2) (norm_ballCoord_le_one _) (fiberCoord (q : Handle hn N))

lemma collarInclusion_collarInclusionInv (q : ↥(range (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N))) :
    collarInclusion (collarInclusionInv q) = (q : Handle hn N) := by
  ext
  · rw [ballCoord_collarInclusion, collarInclusionInv, collarBallCoord_collarPoint]
  · rfl

def collarInclusionHomeomorph : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) ≃ₜ
    ↥(range (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
      (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) →
        Handle hn N)) where
  toFun := rangeFactorization collarInclusion
  invFun := collarInclusionInv
  left_inv q := injective_collarInclusion (collarInclusion_collarInclusionInv ⟨collarInclusion q, mem_range_self q⟩)
  right_inv q := Subtype.ext (collarInclusion_collarInclusionInv q)
  continuous_toFun := (continuous_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)) |>.comp continuous_subtype_val) _
    ((continuous_snd.comp continuous_fst).comp continuous_subtype_val)).rangeFactorization
  continuous_invFun := by
    have hpt : Continuous fun q : ↥(range (collarInclusion : ↥collarDomain → Handle hn N)) => ballCoord (q : Handle hn N) :=
      continuous_ballCoord.comp continuous_subtype_val
    have hne : ∀ q : ↥(range (collarInclusion : ↥collarDomain → Handle hn N)), ballCoord (q : Handle hn N) ≠ 0 := fun q h => by
      have h' := half_lt_norm_ballCoord_of_mem_range_collarInclusion q.2; rw [h, norm_zero] at h'; linarith
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_
      (continuous_fiberCoord.comp continuous_subtype_val))
      ((continuous_const.sub hpt.norm).subtype_mk _)) _
    exact contMDiffOn_radialProjection.continuousOn.comp_continuous hpt hne

lemma isOpenEmbedding_collarInclusion : IsOpenEmbedding (collarInclusion : ↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))) → Handle hn N) := by
  have : (collarInclusion : ↥collarDomain → Handle hn N) = Subtype.val ∘ collarInclusionHomeomorph := rfl
  rw [this]; exact isOpen_range_collarInclusion.isOpenEmbedding_subtypeVal.comp collarInclusionHomeomorph.isOpenEmbedding

variable [ChartedSpace (EuclideanSpace ℝ (Fin b)) N]

@[reducible] def sphereProdChartedSpace (hn : k + b = n) (N : Type u) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) :=
  RealCoordinateSpaceProd.prodChartedSpace hn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) N

@[reducible] def sphereProdIntervalChartedSpace (hn : k + b = n) (N : Type u) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] :
    ChartedSpace (EuclideanHalfSpace (n + 1))
      (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) :=
  letI := sphereProdChartedSpace hn N; inferInstance

lemma succ_add_eq_succ_of_add_eq (hn : k + b = n) : (k + 1) + b = n + 1 := by omega

@[reducible] def ballProdChartedSpace (hn : k + b = n) (N : Type u) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (OpenBallThreeQuarters k × N) :=
  HalfSpaceProd.prodChartedSpace (succ_add_eq_succ_of_add_eq hn) (OpenBallThreeQuarters k) N

variable [IsManifold (𝓡 b) ∞ N]

theorem isManifold_sphereProd : letI := sphereProdChartedSpace hn N;
    IsManifold (𝓡 n) ∞ ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) :=
  RealCoordinateSpaceProd.prodChartedSpace_isManifold hn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) N

theorem isManifold_sphereProdInterval : letI := sphereProdIntervalChartedSpace hn N; IsManifold (𝓡∂ (n + 1)) ∞
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)) := by
  let _ := sphereProdChartedSpace hn N; have := isManifold_sphereProd (hn := hn) (N := N); exact ProductWithInterval.instIsManifoldProdUnitInterval

theorem isManifold_ballProd : letI := ballProdChartedSpace hn N; IsManifold (𝓡∂ (n + 1)) ∞ (OpenBallThreeQuarters k × N) :=
  HalfSpaceProd.prodChartedSpace_isManifold (succ_add_eq_succ_of_add_eq hn) (OpenBallThreeQuarters k) N

variable [Nonempty N]

def interiorPiece : OpenSmoothPiece (𝓡∂ (n + 1)) (Handle hn N) :=
  letI := ballProdChartedSpace hn N; haveI := isManifold_ballProd (hn := hn) (N := N)
  ⟨OpenBallThreeQuarters k × N, interiorInclusion, isOpenEmbedding_interiorInclusion⟩

def collarPiece : OpenSmoothPiece (𝓡∂ (n + 1)) (Handle hn N) :=
  letI := sphereProdIntervalChartedSpace hn N; haveI := isManifold_sphereProdInterval (hn := hn) (N := N)
  ⟨↥(collarDomain : TopologicalSpace.Opens
    (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ))),
    collarInclusion, isOpenEmbedding_collarInclusion⟩

@[simp] lemma interiorPiece_embedding : (interiorPiece : OpenSmoothPiece (𝓡∂ (n + 1)) (Handle hn N)).embedding = interiorInclusion := rfl
@[simp] lemma collarPiece_embedding : (collarPiece : OpenSmoothPiece (𝓡∂ (n + 1)) (Handle hn N)).embedding = collarInclusion := rfl

def boundaryInclusion (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) : Handle hn N :=
  collarInclusion ⟨(v, ⊥), by rw [mem_collarDomain_iff, Set.Icc.coe_bot]; norm_num⟩

omit [IsManifold (𝓡 b) ∞ N] [Nonempty N] in
omit [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] in
@[simp] lemma ballCoord_boundaryInclusion (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) :
    ballCoord (boundaryInclusion v : Handle hn N) = (v.1 : EuclideanSpace ℝ (Fin (k + 1))) := by
  show collarBallCoord ((v, ⊥) : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) ×
    (Icc (0 : ℝ) 1 : Set ℝ)) = _
  rw [collarBallCoord, Set.Icc.coe_bot, sub_zero, one_smul]

omit [IsManifold (𝓡 b) ∞ N] [Nonempty N] in
omit [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] in
@[simp] lemma fiberCoord_boundaryInclusion (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) :
    fiberCoord (boundaryInclusion v : Handle hn N) = v.2 := rfl

omit [IsManifold (𝓡 b) ∞ N] [Nonempty N] in
omit [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] in
lemma boundaryInclusion_eq_collarInclusion_comp : (boundaryInclusion : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N → Handle hn N) =
    collarInclusion ∘ fun v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N =>
    (⟨bottomInclusion v, by rw [mem_collarDomain_iff, bottomInclusion_apply, Set.Icc.coe_bot]; norm_num⟩ :
      ↥(collarDomain : TopologicalSpace.Opens
        (((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × N) × (Icc (0 : ℝ) 1 : Set ℝ)))) := rfl

end Handle

end

end SmoothHandleModel

end
