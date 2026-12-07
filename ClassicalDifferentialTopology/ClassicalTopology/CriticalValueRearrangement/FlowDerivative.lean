import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CompleteVectorFieldOfSlab
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LinearizedNormalFormFlow
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M) {b : ℝ}

lemma levelProjection_eq_flow_crossingTime : S.levelProjection b = fun x => S.cutoffFlow (S.crossingTime b x) x := rfl

theorem mfderiv_levelProjection_apply (hb : S.RegularInteriorLevel b) {w : M} (hw : w ∈ S.orbitsMeetingLevel b) (v : TangentSpace I w) :
    mfderiv I I (fun x => S.cutoffFlow (S.crossingTime b x) x) w v =
      (realMfderiv I (S.crossingTime b) w v) • S.cutoffField (S.cutoffFlow (S.crossingTime b w) w) + mfderiv I I (S.cutoffFlow (S.crossingTime b w)) w v := by
  have hτ : MDifferentiableAt I 𝓘(ℝ, ℝ) (S.crossingTime b) w := (hb.contMDiffAt_crossingTime hw).mdifferentiableAt (by simp)
  have hpair : HasMFDerivAt I (𝓘(ℝ, ℝ).prod I) (fun x => (S.crossingTime b x, x)) w
      ((mfderiv I 𝓘(ℝ, ℝ) (S.crossingTime b) w).prod (ContinuousLinearMap.id ℝ (TangentSpace I w))) :=
    hτ.hasMFDerivAt.prodMk (hasMFDerivAt_id (I := I) w)
  have hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M => S.toCompleteVectorField.flowMap p.1 p.2) (S.crossingTime b w, w) :=
    (S.toCompleteVectorField.contMDiff_uncurry_flow (S.crossingTime b w, w)).mdifferentiableAt (by simp)
  have hcomp := (HasMFDerivAt.comp w (f := fun x => (S.crossingTime b x, x))
    (g := fun p : ℝ × M => S.toCompleteVectorField.flowMap p.1 p.2) hΦ.hasMFDerivAt hpair).mfderiv
  have heq : ((fun p : ℝ × M => S.toCompleteVectorField.flowMap p.1 p.2) ∘ fun x => (S.crossingTime b x, x)) = fun x => S.cutoffFlow (S.crossingTime b x) x := by
    ext x; rfl
  rw [heq] at hcomp
  rw [hcomp]
  show (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M => S.toCompleteVectorField.flowMap p.1 p.2) (S.crossingTime b w, w))
      ((mfderiv I 𝓘(ℝ, ℝ) (S.crossingTime b) w v, v)) = _
  rw [S.toCompleteVectorField.mfderiv_uncurry_flow]
  rfl

def mfderivFlow (t : ℝ) (x : M) : E →L[ℝ] E := mfderiv I I (S.cutoffFlow t) x

lemma mfderivFlow_apply (t : ℝ) (x : M) (v : E) : S.mfderivFlow t x v = mfderiv I I (S.cutoffFlow t) x v := rfl

lemma coe_mfderivFlow (t : ℝ) (x : M) : (S.mfderivFlow t x : E →ₗ[ℝ] E) = (mfderiv I I (S.cutoffFlow t) x).toLinearMap := rfl

lemma mfderivFlow_cutoffField (t : ℝ) (x : M) : S.mfderivFlow t x (S.cutoffField x) = S.cutoffField (S.cutoffFlow t x) := S.toCompleteVectorField.mfderiv_flow_vectorField t x

def cutoffFieldInModel (x : M) : E := S.cutoffField x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma cutoffFieldInModel_eq (x : M) : S.cutoffFieldInModel x = S.cutoffField x := rfl

lemma mfderivFlow_cutoffFieldInModel (t : ℝ) (x : M) : S.mfderivFlow t x (S.cutoffFieldInModel x) = S.cutoffFieldInModel (S.cutoffFlow t x) := S.mfderivFlow_cutoffField t x

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
