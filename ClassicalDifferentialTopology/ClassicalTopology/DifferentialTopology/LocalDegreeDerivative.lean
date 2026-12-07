import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LocalHomologyDegree
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Determinant

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ)

section

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy Asymptotics
open scoped unitInterval

variable {n}

lemma smul_add_smul_ne_zero_of_norm_sub_le {L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hc : c * ‖(L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ < 1) (hc0 : 0 ≤ c)
    {w y : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) (hy : ‖y - L w‖ ≤ c * ‖w‖) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • L w + t • y ≠ 0 := by
  intro h
  have hLw : L w ≠ 0 := fun h0 => hw (by simpa using congrArg L.symm h0)
  have hLw_pos : 0 < ‖L w‖ := norm_pos_iff.2 hLw
  have hw_le : ‖w‖ ≤ ‖(L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ * ‖L w‖ := by
    have := (L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))).le_opNorm (L w)
    simpa using this
  have heq : (1 - t) • L w + t • y = L w + t • (y - L w) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [heq] at h
  have h1 : ‖L w‖ = ‖t • (y - L w)‖ := by
    have : L w = -(t • (y - L w)) := eq_neg_of_add_eq_zero_left h
    exact (congrArg norm this).trans (norm_neg _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h1
  have h2 : ‖L w‖ ≤ c * ‖w‖ := by
    rw [h1]; exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hy
  have h3 : c * ‖w‖ ≤ c * ‖(L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ * ‖L w‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw_le hc0
  have : ‖L w‖ < ‖L w‖ := by
    calc ‖L w‖ ≤ c * ‖(L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ * ‖L w‖ := h2.trans h3
      _ < 1 * ‖L w‖ := mul_lt_mul_of_pos_right hc hLw_pos
      _ = ‖L w‖ := one_mul _
  exact lt_irrefl _ this

theorem relativeSingularHomologyMap_eq_of_hasFDerivAt {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g U)
    {L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))} (hd : HasFDerivAt g (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) x) (hgx : g x = 0) :
    ∃ r > 0, closedBall x r ⊆ U ∧
      ∃ (hmg : MapsTo (fun v : ↥(closedBall x r) => g v.1) {v | v.1 ≠ x} (puncturedSpace n))
        (hmL : MapsTo (fun v : ↥(closedBall x r) => L (v.1 - x)) {v | v.1 ≠ x} (puncturedSpace n))
        (hcg : Continuous fun v : ↥(closedBall x r) => g v.1), ∀ k : ℕ,
        relativeSingularHomologyMapOfMapsTo C R ⟨fun v : ↥(closedBall x r) => g v.1, hcg⟩ hmg k =
          relativeSingularHomologyMapOfMapsTo C R ⟨fun v : ↥(closedBall x r) => L (v.1 - x),
            L.continuous.comp (continuous_subtype_val.sub continuous_const)⟩ hmL k := by
  set c : ℝ := (2 * (‖(L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c * ‖(L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))‖ < 1 := by
    rw [hc]
    have hK := norm_nonneg (L.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))
    rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def hc0
  rw [hgx] at hlo
  simp only [sub_zero] at hlo
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1 hlo
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hU x hx
  set r := min r₁ r₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hsubU : closedBall x r ⊆ U := fun v hv => hball₂ (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hv) (by
    rw [hr]; have := min_le_right r₁ r₂; linarith)))
  have hest : ∀ v ∈ closedBall x r, ‖g v - L (v - x)‖ ≤ c * ‖v - x‖ := by
    intro v hv
    have hw : v - x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      exact lt_of_le_of_lt (mem_closedBall.1 hv) (by rw [hr]; have := min_le_left r₁ r₂; linarith)
    have := hball₁ _ hw
    simpa using this
  refine ⟨r, hr0, hsubU, fun v hv h0 => ?_, fun v hv h0 => ?_, hg.comp_continuous continuous_subtype_val fun v => hsubU v.2, fun k => ?_⟩
  · have := smul_add_smul_ne_zero_of_norm_sub_le (L := L) hc1 hc0.le (sub_ne_zero.2 hv) (hest v.1 v.2) 1 zero_le_one le_rfl
    apply this; simpa using h0
  · exact (sub_ne_zero.2 hv) (by simpa using congrArg L.symm (show L (v.1 - x) = 0 from h0))
  · symm
    refine relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R _ _ _ _
      { toFun := fun q => (1 - (q.1 : ℝ)) • L (q.2.1 - x) + (q.1 : ℝ) • g q.2.1
        continuous_toFun := ?_
        map_zero_left := fun v => by simp
        map_one_left := fun v => by simp } (fun t v hv => ?_) k
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (L.continuous.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((hg.comp_continuous continuous_subtype_val fun v => hsubU v.2).comp continuous_snd))
    · exact smul_add_smul_ne_zero_of_norm_sub_le (L := L) hc1 hc0.le (sub_ne_zero.2 hv) (hest v.1 v.2) t (unitInterval.nonneg t) (unitInterval.le_one t)

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
open scoped unitInterval

variable {n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

def radialHomotopyCoeff (r : ℝ) (t : I) (v : E) : ℝ := (1 - (t : ℝ)) * (r * ‖v‖⁻¹) + t

omit [NormedSpace ℝ E] in
lemma radialHomotopyCoeff_pos (hr : 0 < r) (t : I) {v : E} (hv : v ≠ 0) : 0 < radialHomotopyCoeff r t v := by
  unfold radialHomotopyCoeff
  have hnpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rcases eq_or_lt_of_le (unitInterval.le_one t) with h1 | h1
  · rw [h1]; norm_num
  · have : 0 < (1 - (t : ℝ)) * (r * ‖v‖⁻¹) := mul_pos (by linarith) (mul_pos hr (inv_pos.2 hnpos))
    linarith [unitInterval.nonneg t]

lemma radialHomotopyCoeff_smul_ne_zero (hr : 0 < r) (t : I) {v : E} (hv : v ≠ 0) : radialHomotopyCoeff r t v • v ≠ 0 :=
  smul_ne_zero (radialHomotopyCoeff_pos hr t hv).ne' hv

lemma norm_radialHomotopyCoeff_smul (hr : 0 < r) (t : I) {v : E} (hv : v ≠ 0) :
    ‖radialHomotopyCoeff r t v • v‖ = (1 - (t : ℝ)) * r + t * ‖v‖ := by
  have hnpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radialHomotopyCoeff_pos hr t hv), radialHomotopyCoeff, add_mul, mul_assoc, mul_assoc,
    inv_mul_cancel₀ hnpos.ne', mul_one]

lemma continuous_radialHomotopyCoeff_smul {S : Set E} (hS : ∀ v ∈ S, v ≠ (0 : E)) :
    Continuous fun q : I × ↥S => radialHomotopyCoeff r q.1 (q.2 : E) • (q.2 : E) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun q => norm_ne_zero_iff.2 (hS _ q.2.2)))).add
    (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy Matrix

variable {n}

def closedBallSubCenter (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : C(↥(closedBall x r), EuclideanSpace ℝ (Fin n)) :=
  ⟨fun v => v.1 - x, continuous_subtype_val.sub continuous_const⟩

lemma closedBallSubCenter_mapsTo_puncturedSpace (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MapsTo (closedBallSubCenter x r) {v | v.1 ≠ x} (puncturedSpace n) :=
  fun _ hv h0 => hv (sub_eq_zero.1 h0)

def toMatrix (L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toLpLin (p := 2) (q := 2) (R := ℝ)).symm (L : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))

lemma matrixContinuousMap_toMatrix (L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) : matrixContinuousMap (toMatrix L) v = L v := by
  rw [matrixContinuousMap_apply, toMatrix, LinearEquiv.apply_symm_apply]; rfl

lemma det_toMatrix (L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) :
    (toMatrix L).det = LinearMap.det (L : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n))) := by
  have h : Matrix.toLpLin 2 2 (toMatrix L) = (L : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n))) := by
    rw [toMatrix, LinearEquiv.apply_symm_apply]
  rw [← h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

lemma det_toMatrix_ne_zero (L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) : (toMatrix L).det ≠ 0 := by
  rw [det_toMatrix]; exact (LinearEquiv.isUnit_det' (L : (EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))).ne_zero

theorem exists_relativeHomologyMap_eq_sign_det_smul {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g U)
    {L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))} (hd : HasFDerivAt g (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) x) (hgx : g x = 0) :
    ∃ r > 0, closedBall x r ⊆ U ∧
      ∃ (hmg : MapsTo (fun v : ↥(closedBall x r) => g v.1) {v | v.1 ≠ x} (puncturedSpace n)) (hcg : Continuous fun v : ↥(closedBall x r) => g v.1),
        relativeSingularHomologyMapOfMapsTo C R ⟨fun v : ↥(closedBall x r) => g v.1, hcg⟩ hmg n =
          (SignType.sign (LinearMap.det (L : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))) : ℤ) •
            relativeSingularHomologyMapOfMapsTo C R (closedBallSubCenter x r) (closedBallSubCenter_mapsTo_puncturedSpace x r) n := by
  obtain ⟨r, hr, hsub, hmg, hmL, hcg, heq⟩ := relativeSingularHomologyMap_eq_of_hasFDerivAt C R hU hx hg hd hgx
  refine ⟨r, hr, hsub, hmg, hcg, ?_⟩
  rw [heq n]
  have hcomp : (⟨fun v : ↥(closedBall x r) => L (v.1 - x), L.continuous.comp (continuous_subtype_val.sub continuous_const)⟩ :
      C(↥(closedBall x r), EuclideanSpace ℝ (Fin n))) = (matrixContinuousMap (toMatrix L)).comp (closedBallSubCenter x r) := by
    ext v : 1; show L (v.1 - x) = matrixContinuousMap (toMatrix L) (v.1 - x); rw [matrixContinuousMap_toMatrix]
  rw [relativeSingularHomologyMapOfMapsTo_congr C R hcomp _ ((matrixContinuousMap_mapsTo_puncturedSpace (det_toMatrix_ne_zero L)).comp (closedBallSubCenter_mapsTo_puncturedSpace x r)) n,
    relativeSingularHomologyMapOfMapsTo_comp C R _ _ _ (matrixContinuousMap_mapsTo_puncturedSpace (det_toMatrix_ne_zero L))]
  have hlin := localHomologyMapOfMatrix_eq_signDet_smul C R (det_toMatrix_ne_zero L)
  rw [localHomologyMapOfMatrix] at hlin
  rw [hlin, Preadditive.comp_zsmul, Category.comp_id, signDet, det_toMatrix]

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology
