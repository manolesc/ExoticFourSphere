import SmoothHandleModel.SmoothHandles.DiffeomorphismOntoOpenImage
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ProductWithInterval
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ManifoldInterior
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace SmoothHandleModel

section

open ClassicalDifferentialTopology.ClassicalTopology ClassicalDifferentialTopology.ClassicalTopology.ProductWithInterval Metric
open scoped EuclideanSpace
open Fact.Manifold

variable {n : ℕ}

structure SmoothOpenBallEmbedding (n : ℕ) (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] where
  parametrization : EuclideanSpace ℝ (Fin (n + 1)) → W
  contMDiff : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 1)) ∞ parametrization
  isOpenEmbedding : IsOpenEmbedding parametrization
  contMDiffOn_symm :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (isOpenEmbedding.toOpenPartialHomeomorph parametrization).symm (range parametrization)
  range_subset_interior : range parametrization ⊆ (𝓡∂ (n + 1)).interior W

namespace SmoothOpenBallEmbedding

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] (B : SmoothOpenBallEmbedding n W)

def toOpenPartialHomeomorph : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) W :=
  B.isOpenEmbedding.toOpenPartialHomeomorph B.parametrization

@[simp] lemma toOpenPartialHomeomorph_apply (y : EuclideanSpace ℝ (Fin (n + 1))) : B.toOpenPartialHomeomorph y = B.parametrization y := rfl
@[simp] lemma toOpenPartialHomeomorph_target : B.toOpenPartialHomeomorph.target = range B.parametrization := B.isOpenEmbedding.toOpenPartialHomeomorph_target _
@[simp] lemma toOpenPartialHomeomorph_symm_apply_apply (y : EuclideanSpace ℝ (Fin (n + 1))) : B.toOpenPartialHomeomorph.symm (B.parametrization y) = y :=
  B.isOpenEmbedding.toOpenPartialHomeomorph_left_inv _
lemma parametrization_toOpenPartialHomeomorph_symm {w : W} (hw : w ∈ range B.parametrization) : B.parametrization (B.toOpenPartialHomeomorph.symm w) = w :=
  B.isOpenEmbedding.toOpenPartialHomeomorph_right_inv _ hw
lemma parametrization_injective : Injective B.parametrization := B.isOpenEmbedding.injective
lemma continuous_parametrization : Continuous B.parametrization := B.isOpenEmbedding.continuous
lemma isOpenMap_parametrization : IsOpenMap B.parametrization := B.isOpenEmbedding.isOpenMap
lemma continuousOn_toOpenPartialHomeomorph_symm : ContinuousOn B.toOpenPartialHomeomorph.symm (range B.parametrization) := by
  rw [← B.toOpenPartialHomeomorph_target]; exact B.toOpenPartialHomeomorph.continuousOn_symm

lemma parametrization_mem_image_iff {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    B.parametrization y ∈ B.parametrization '' s ↔ y ∈ s := B.parametrization_injective.mem_set_image

def innerBall : Set W := B.parametrization '' ball 0 1

abbrev BallComplement : Type := ↥(B.innerBallᶜ)

lemma parametrization_mem_innerBall_compl_iff {y : EuclideanSpace ℝ (Fin (n + 1))} : B.parametrization y ∈ B.innerBallᶜ ↔ 1 ≤ ‖y‖ := by
  rw [mem_compl_iff, innerBall, B.parametrization_mem_image_iff, mem_ball_zero_iff, not_lt]

variable [T2Space W]

lemma isClosed_parametrization_image_closedBall : IsClosed (B.parametrization '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).image B.continuous_parametrization).isClosed

def outsideClosedBall : TopologicalSpace.Opens W :=
  ⟨(B.parametrization '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)ᶜ, B.isClosed_parametrization_image_closedBall.isOpen_compl⟩

lemma mem_outsideClosedBall_iff (w : W) : w ∈ B.outsideClosedBall ↔ w ∉ B.parametrization '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := Iff.rfl

lemma parametrization_mem_outsideClosedBall_iff (y : EuclideanSpace ℝ (Fin (n + 1))) : B.parametrization y ∈ B.outsideClosedBall ↔ 1 < ‖y‖ := by
  rw [mem_outsideClosedBall_iff, B.parametrization_mem_image_iff, mem_closedBall_zero_iff, not_le]

lemma outsideClosedBall_subset_innerBall_compl : (B.outsideClosedBall : Set W) ⊆ B.innerBallᶜ :=
  compl_subset_compl.2 (image_mono ball_subset_closedBall)

def normTwoVector : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (2 : ℝ)

@[simp] lemma norm_normTwoVector : ‖(normTwoVector : EuclideanSpace ℝ (Fin (n + 1)))‖ = 2 := by
  rw [normTwoVector, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos two_pos]

instance instNonemptyOutsideClosedBall : Nonempty B.outsideClosedBall :=
  ⟨⟨B.parametrization normTwoVector, by rw [parametrization_mem_outsideClosedBall_iff, norm_normTwoVector]; norm_num⟩⟩

def outsideClosedBallInclusion : B.outsideClosedBall → B.BallComplement := Set.inclusion B.outsideClosedBall_subset_innerBall_compl

@[simp] lemma coe_outsideClosedBallInclusion (a : B.outsideClosedBall) : ((B.outsideClosedBallInclusion a : B.BallComplement) : W) = a := rfl

lemma range_outsideClosedBallInclusion : range B.outsideClosedBallInclusion = {x : B.BallComplement | (x : W) ∈ B.outsideClosedBall} := by
  ext x; constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

lemma isOpenEmbedding_outsideClosedBallInclusion : IsOpenEmbedding B.outsideClosedBallInclusion :=
  ⟨IsEmbedding.inclusion B.outsideClosedBall_subset_innerBall_compl, by
    rw [range_outsideClosedBallInclusion]; exact B.outsideClosedBall.2.preimage continuous_subtype_val⟩

def polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (1 + (q.2 : ℝ)) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))

lemma norm_polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    ‖polarMap q‖ = 1 + (q.2 : ℝ) := by
  rw [polarMap, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.2.1]), norm_eq_of_mem_sphere, mul_one]

lemma one_le_norm_polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    1 ≤ ‖polarMap q‖ := by rw [norm_polarMap]; linarith [q.2.2.1]

lemma polarMap_injective : Injective (polarMap : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ) → EuclideanSpace ℝ (Fin (n + 1))) := by
  intro q q' h
  have hn := congrArg norm h
  rw [norm_polarMap, norm_polarMap, add_right_inj] at hn
  have ht : q.2 = q'.2 := Subtype.ext hn
  have hv : (q.1 : EuclideanSpace ℝ (Fin (n + 1))) = q'.1 := by
    have h' := h; rw [polarMap, polarMap, hn] at h'
    exact smul_right_injective _ (by linarith [q'.2.2.1] : (1 + (q'.2 : ℝ)) ≠ 0) h'
  exact Prod.ext (Subtype.ext hv) ht

lemma contMDiff_polarMap : ContMDiff (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
    (polarMap : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ) →
      EuclideanSpace ℝ (Fin (n + 1))) := by
  have h1 : ContMDiff (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ) =>
        1 + (q.2 : ℝ)) :=
    contMDiff_const.add (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have h2 : ContMDiff (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ) =>
        (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).comp contMDiff_fst
  exact h1.smul h2

lemma continuous_polarMap : Continuous (polarMap : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ) → EuclideanSpace ℝ (Fin (n + 1))) := contMDiff_polarMap.continuous

def sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ)) := ⟨{q | q.2 < ⊤}, isOpen_lt continuous_snd continuous_const⟩

omit B in
lemma mem_sphereProdIco_iff (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    q ∈ (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) ↔ (q.2 : ℝ) < 1 := by
  change q.2 < ⊤ ↔ _
  rw [← Subtype.coe_lt_coe, Set.Icc.coe_top]

def northPole : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

instance instNonemptySphereProdIco :
    Nonempty (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) :=
  ⟨⟨(northPole, ⊥), (mem_sphereProdIco_iff _).2 (by rw [Set.Icc.coe_bot]; norm_num)⟩⟩

lemma norm_polarMap_lt_two (q : (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ)))) :
    ‖polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ))‖ < 2 := by
  rw [norm_polarMap]; linarith [(mem_sphereProdIco_iff _).1 q.2]

def sphereProdIcoOfNorm (y : EuclideanSpace ℝ (Fin (n + 1))) (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ < 2) :
    (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) :=
  have hn0 : ‖y‖ ≠ 0 := by intro h; rw [h] at h1; linarith
  ⟨(⟨‖y‖⁻¹ • y, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]⟩,
    ⟨‖y‖ - 1, ⟨by linarith, by linarith⟩⟩), (mem_sphereProdIco_iff _).2 (by show ‖y‖ - 1 < 1; linarith)⟩

omit B in
@[simp] lemma sphereProdIcoOfNorm_coe_fst (y : EuclideanSpace ℝ (Fin (n + 1))) (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ < 2) :
    (((sphereProdIcoOfNorm y h1 h2 : sphereProdIco) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ)).1 : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := rfl
omit B in
@[simp] lemma sphereProdIcoOfNorm_coe_snd (y : EuclideanSpace ℝ (Fin (n + 1))) (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ < 2) :
    (((sphereProdIcoOfNorm y h1 h2 : sphereProdIco) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ)).2 : ℝ) = ‖y‖ - 1 := rfl

omit B in
lemma polarMap_sphereProdIcoOfNorm (y : EuclideanSpace ℝ (Fin (n + 1))) (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ < 2) :
    polarMap ((sphereProdIcoOfNorm y h1 h2 : sphereProdIco) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ)) = y := by
  have hn0 : ‖y‖ ≠ 0 := by intro h; rw [h] at h1; linarith
  show (1 + (‖y‖ - 1)) • ‖y‖⁻¹ • y = y
  rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hn0, one_smul]

def collarMap (q : (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ)))) : B.BallComplement :=
  ⟨B.parametrization (polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ))),
    (B.parametrization_mem_innerBall_compl_iff).2 (one_le_norm_polarMap _)⟩

omit [T2Space W] in
@[simp] lemma collarMap_coe (q : (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ)))) : ((B.collarMap q : B.BallComplement) : W) = B.parametrization (polarMap q) := rfl

omit [T2Space W] in
lemma continuous_collarMap : Continuous B.collarMap :=
  (B.continuous_parametrization.comp (continuous_polarMap.comp continuous_subtype_val)).subtype_mk _

omit [T2Space W] in
lemma range_collarMap : range B.collarMap =
    {x : B.BallComplement | (x : W) ∈ B.parametrization '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2} := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    exact ⟨polarMap q, mem_ball_zero_iff.2 (norm_polarMap_lt_two q), rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [mem_ball_zero_iff] at hy
    have h1 : 1 ≤ ‖y‖ := by rw [← B.parametrization_mem_innerBall_compl_iff, hyx]; exact x.2
    refine ⟨sphereProdIcoOfNorm y h1 hy, Subtype.ext ?_⟩
    rw [collarMap_coe, ← hyx, polarMap_sphereProdIcoOfNorm]

omit [T2Space W] in
lemma mem_image_of_mem_range_collarMap {x : B.BallComplement} (hx : x ∈ range B.collarMap) :
    (x : W) ∈ B.parametrization '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 := by
  rw [range_collarMap] at hx; exact hx

omit [T2Space W] in
lemma isOpen_range_collarMap : IsOpen (range B.collarMap) := by
  rw [range_collarMap]; exact (B.isOpenMap_parametrization _ isOpen_ball).preimage continuous_subtype_val

def collarInv (x : range B.collarMap) : (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ))) :=
  have hx : ((x : B.BallComplement) : W) ∈ B.parametrization '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 :=
    B.mem_image_of_mem_range_collarMap x.2
  let y : EuclideanSpace ℝ (Fin (n + 1)) := B.toOpenPartialHomeomorph.symm ((x : B.BallComplement) : W)
  have hy : B.parametrization y = ((x : B.BallComplement) : W) := B.parametrization_toOpenPartialHomeomorph_symm (image_subset_range _ _ hx)
  have h1 : 1 ≤ ‖y‖ := by rw [← B.parametrization_mem_innerBall_compl_iff, hy]; exact (x : B.BallComplement).2
  have h2 : ‖y‖ < 2 := by
    obtain ⟨y', hy', h'⟩ := hx
    rw [← hy, B.parametrization_injective.eq_iff] at h'; rw [← h']; exact mem_ball_zero_iff.1 hy'
  sphereProdIcoOfNorm y h1 h2

omit [T2Space W] in
lemma collarInv_collarMap (q : (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ)))) : B.collarInv ⟨B.collarMap q, mem_range_self q⟩ = q := by
  have hy : B.toOpenPartialHomeomorph.symm (B.parametrization (polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ)))) = polarMap q := B.toOpenPartialHomeomorph_symm_apply_apply _
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    show ‖B.toOpenPartialHomeomorph.symm (B.parametrization (polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
        (Icc (0 : ℝ) 1 : Set ℝ))))‖⁻¹ •
      B.toOpenPartialHomeomorph.symm (B.parametrization (polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
        (Icc (0 : ℝ) 1 : Set ℝ)))) = _
    rw [hy, norm_polarMap, polarMap, smul_smul,
      inv_mul_cancel₀ (by linarith [(q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
        (Icc (0 : ℝ) 1 : Set ℝ)).2.2.1]), one_smul]
  · apply Subtype.ext
    show ‖B.toOpenPartialHomeomorph.symm (B.parametrization (polarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
        (Icc (0 : ℝ) 1 : Set ℝ))))‖ - 1 = _
    rw [hy, norm_polarMap, add_sub_cancel_left]

omit [T2Space W] in
lemma continuous_collarInv : Continuous B.collarInv := by
  have hy : Continuous fun x : range B.collarMap => B.toOpenPartialHomeomorph.symm ((x : B.BallComplement) : W) := by
    exact B.continuousOn_toOpenPartialHomeomorph_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun x =>
      image_subset_range _ _ (B.mem_image_of_mem_range_collarMap x.2)
  have hy0 : ∀ x : range B.collarMap, B.toOpenPartialHomeomorph.symm ((x : B.BallComplement) : W) ≠ 0 := by
    intro x h
    have hx := B.mem_image_of_mem_range_collarMap x.2
    have h1 : 1 ≤ ‖B.toOpenPartialHomeomorph.symm ((x : B.BallComplement) : W)‖ := by
      rw [← B.parametrization_mem_innerBall_compl_iff, B.parametrization_toOpenPartialHomeomorph_symm (image_subset_range _ _ hx)]; exact (x : B.BallComplement).2
    rw [h, norm_zero] at h1; linarith
  have hn : Continuous fun x : range B.collarMap => ‖B.toOpenPartialHomeomorph.symm ((x : B.BallComplement) : W)‖ := hy.norm
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact ((hn.inv₀ fun x => norm_ne_zero_iff.2 (hy0 x)).smul hy).subtype_mk _
  · exact (hn.sub continuous_const).subtype_mk _

def collarHomeomorph : (sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ))) ≃ₜ range B.collarMap where
  toFun := rangeFactorization B.collarMap
  invFun := B.collarInv
  left_inv q := B.collarInv_collarMap q
  right_inv x := by
    obtain ⟨_, q, rfl⟩ := x
    show rangeFactorization B.collarMap (B.collarInv ⟨B.collarMap q, _⟩) = _
    rw [collarInv_collarMap]; rfl
  continuous_toFun := B.continuous_collarMap.rangeFactorization
  continuous_invFun := B.continuous_collarInv

omit [T2Space W] in
lemma isOpenEmbedding_collarMap : IsOpenEmbedding B.collarMap := by
  have : B.collarMap = ((↑) : range B.collarMap → B.BallComplement) ∘ B.collarHomeomorph := rfl
  rw [this]
  exact (B.isOpen_range_collarMap.isOpenEmbedding_subtypeVal).comp B.collarHomeomorph.isOpenEmbedding

def radialProjection (y : EuclideanSpace ℝ (Fin (n + 1))) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  if h : y = 0 then northPole else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

lemma radialProjection_coe {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    (radialProjection y : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := by
  rw [radialProjection, dif_neg hy]

def puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨{y | y ≠ 0}, isOpen_ne⟩

instance instNonemptyPuncturedRealVectorSpace :
    Nonempty (puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨⟨normTwoVector, by
  show (normTwoVector : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0
  intro h; have := norm_normTwoVector (n := n); rw [h, norm_zero] at this; norm_num at this⟩⟩

lemma contMDiffOn_radialProjection : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) ∞
    (radialProjection : EuclideanSpace ℝ (Fin (n + 1)) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    {y | y ≠ 0} := by
  have hval : IsDiffeomorphismOntoOpen 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : ↥(puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) →
        EuclideanSpace ℝ (Fin (n + 1))) :=
    IsDiffeomorphismOntoOpen.subtypeVal _
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun y : (puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) =>
        ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hv := contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (n := ∞)
      (U := puncturedSpace (n := n))
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
        (fun y : (puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) =>
          ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖) := fun y =>
      ((contDiffAt_norm ℝ y.2).contMDiffAt).comp y hv.contMDiffAt
    exact (h1.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul hv
  have hmem : ∀ y : (puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1))) ∈
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2)]
  have hcod := hg.codRestrict_sphere (n := n) hmem
  have heq : (radialProjection : EuclideanSpace ℝ (Fin (n + 1)) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ∘
      (Subtype.val : ↥(puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) →
        EuclideanSpace ℝ (Fin (n + 1))) =
      Set.codRestrict _ _ hmem := by
    funext y; apply Subtype.ext; rw [comp_apply, radialProjection_coe y.2]; rfl
  have h := (hval.contMDiffOn_range_iff (g := (radialProjection : EuclideanSpace ℝ (Fin (n + 1)) →
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))).2 (heq ▸ hcod)
  rw [Subtype.range_coe] at h
  exact h

end SmoothOpenBallEmbedding

end

section

open ClassicalDifferentialTopology.ClassicalTopology ClassicalDifferentialTopology.ClassicalTopology.ProductWithInterval Metric
open scoped EuclideanSpace
open Fact.Manifold

variable {n : ℕ}

namespace SmoothOpenBallEmbedding

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] (B : SmoothOpenBallEmbedding n W)

def outsideClosedBallPiece : OpenSmoothPiece (𝓡∂ (n + 1)) B.BallComplement := ⟨B.outsideClosedBall, B.outsideClosedBallInclusion, B.isOpenEmbedding_outsideClosedBallInclusion⟩

def collarPiece : OpenSmoothPiece (𝓡∂ (n + 1)) B.BallComplement :=
  ⟨↥(sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ))), B.collarMap, B.isOpenEmbedding_collarMap⟩

@[simp] lemma outsideClosedBallPiece_embedding : B.outsideClosedBallPiece.embedding = B.outsideClosedBallInclusion := rfl
omit [T2Space W] [IsManifold (𝓡∂ (n + 1)) ∞ W] in
@[simp] lemma collarPiece_embedding : B.collarPiece.embedding = B.collarMap := rfl

def boundarySphere (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) : B.BallComplement :=
  B.collarMap ⟨(v, ⊥), (mem_sphereProdIco_iff _).2 (by rw [Set.Icc.coe_bot]; norm_num)⟩

omit [T2Space W] [IsManifold (𝓡∂ (n + 1)) ∞ W] in
@[simp] lemma boundarySphere_coe (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    ((B.boundarySphere v : B.BallComplement) : W) = B.parametrization v := by
  show B.parametrization (polarMap ((v, ⊥) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
    (Icc (0 : ℝ) 1 : Set ℝ))) = B.parametrization v
  rw [polarMap, Set.Icc.coe_bot, add_zero, one_smul]

omit [T2Space W] [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma boundarySphere_eq_collarMap_comp : B.boundarySphere = B.collarMap ∘ fun v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =>
    (⟨bottomInclusion v, (mem_sphereProdIco_iff _).2 (by rw [bottomInclusion_apply, Set.Icc.coe_bot]; norm_num)⟩ :
      ↥(sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ×
        (Icc (0 : ℝ) 1 : Set ℝ)))) := rfl

section

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]

def liftOfAvoidsClosedBall (g : Y → W) (hg : ∀ y, g y ∈ B.outsideClosedBall) : Y → B.BallComplement := B.outsideClosedBallInclusion ∘ fun y => ⟨g y, hg y⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [TopologicalSpace Y] in
@[simp] lemma liftOfAvoidsClosedBall_coe (g : Y → W) (hg : ∀ y, g y ∈ B.outsideClosedBall) (y : Y) :
    ((B.liftOfAvoidsClosedBall g hg y : B.BallComplement) : W) = g y := rfl

end

end SmoothOpenBallEmbedding

end

end SmoothHandleModel

end
