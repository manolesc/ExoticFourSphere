import MonopoleEquations.APrioriEstimates.UniformContDiffBound
import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.UniformDerivativeBounds

section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame}

theorem uniformContDiffBound_frame {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) : UniformContDiffBound l U k e :=
  ⟨K, by filter_upwards [hS, hB] with n hs hb using
    ⟨hs.isOpen, hs.contDiffOn, fun j hj y hy => (hb y hy).2 j hj⟩⟩

theorem isOpen_of_frame_isSmoothOn (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n)) :
    ∀ᶠ n in l, IsOpen (U n) := by
  filter_upwards [hS] with n hs using hs.isOpen

variable [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem uniformContDiffBound_coframe {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) : UniformContDiffBound l U k (fun n => (e n).coframe) := by
  have he : UniformContDiffBound l U k e := uniformContDiffBound_frame hS hB
  let S : Set ((RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace)) :=
    {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ K ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_fst.norm continuous_const).inter
        ((isClosed_le continuous_snd.norm continuous_const).inter
        ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace))) (r := K)).subset
        fun p hp => ?_
      simp only [mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have hKO : Prod.fst '' S ⊆ range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨ContinuousLinearEquiv.equivOfInverse' p.1 p.2 hp.2.2.1 hp.2.2.2, rfl⟩
  have hsm : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (RealFourSpace →L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)
      (range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) := by
    rintro _ ⟨M, rfl⟩
    exact (contDiffAt_map_inverse M).contDiffWithinAt
  have hmaps : ∀ᶠ n in l, MapsTo (e n) (U n) (Prod.fst '' S) := by
    filter_upwards [hS, hB] with n hs hb x hx
    obtain ⟨M, hM⟩ := hs.isInvertible x hx
    have h0 := (hb x hx).2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    refine ⟨(e n x, (e n).coframe x), ⟨h0, (hb x hx).1, ?_, ?_⟩, rfl⟩ <;>
      · simp only [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]
        ext v; simp
  exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) l U k e).2.1 _ _ _
    ContinuousLinearEquiv.isOpen (hSc.image continuous_fst) hKO hsm he hmaps

theorem uniformContDiffBound_basisVector {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) (i : Fin 4) : UniformContDiffBound l U k (fun n => (e n).basisVector i) :=
  uniformContDiffBound_continuousLinearMap_comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) (uniformContDiffBound_frame hS hB)

theorem uniformContDiffBound_structureCoeff {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) (i j m : Fin 4) :
    UniformContDiffBound l U k (fun n => (e n).structureCoeff i j m) := by
  have hv := uniformContDiffBound_basisVector hS hB
  have hco : UniformContDiffBound l U k (fun n => (e n).coframe) := uniformContDiffBound_mono (uniformContDiffBound_coframe hS hB) (Nat.le_succ k)
  have hbr := uniformContDiffBound_sub (uniformContDiffBound_fderiv_apply (hv j) (uniformContDiffBound_mono (hv i) (Nat.le_succ k)))
    (uniformContDiffBound_fderiv_apply (hv i) (uniformContDiffBound_mono (hv j) (Nat.le_succ k)))
  have := uniformContDiffBound_continuousLinearMap_comp (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ)
    (uniformContDiffBound_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) hco hbr)
  exact this

end
end MonopoleEquations.UniformDerivativeBounds

namespace MonopoleEquations.UniformDerivativeBounds
section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame}
variable [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

def imICLM : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun q => q.imI, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }

theorem uniformContDiffBound_connectionCoeff {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) (i j m : Fin 4) :
    UniformContDiffBound l U k (fun n => (e n).connectionCoeff i j m) := by
  have h := uniformContDiffBound_continuousLinearMap_comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (uniformContDiffBound_sub (uniformContDiffBound_sub (uniformContDiffBound_structureCoeff hS hB i j m) (uniformContDiffBound_structureCoeff hS hB i m j)) (uniformContDiffBound_structureCoeff hS hB j m i))
  refine uniformContDiffBound_congr h (Eventually.of_forall fun n x _ => ?_)
  simp [Frame.connectionCoeff]; ring

theorem uniformContDiffBound_selfDualConnectionForm {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) (i : Fin 4) :
    UniformContDiffBound l U k (fun n x => (e n).selfDualConnectionForm x i) := by
  have hU := isOpen_of_frame_isSmoothOn hS
  have h := uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hU fun j _ =>
    uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hU fun m _ =>
      uniformContDiffBound_smul (uniformContDiffBound_mul (uniformContDiffBound_connectionCoeff hS hB i j m) (uniformContDiffBound_const k (1 / 4 : ℝ) hU))
        (uniformContDiffBound_const k (quaternionBasis m * star (quaternionBasis j)) hU)
  refine uniformContDiffBound_congr h (Eventually.of_forall fun n x _ => ?_)
  simp [Frame.selfDualConnectionForm, div_eq_mul_inv]

theorem uniformContDiffBound_connectionFormICoeff {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) :
    UniformContDiffBound l U k (fun n => (e n).connectionFormICoeff) :=
  (uniformContDiffBound_piLp_iff (isOpen_of_frame_isSmoothOn hS)).1 fun i =>
    uniformContDiffBound_congr (uniformContDiffBound_continuousLinearMap_comp imICLM (uniformContDiffBound_selfDualConnectionForm hS hB i)) (Eventually.of_forall fun n x _ => rfl)

theorem uniformContDiffBound_connectionFormJKPart {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) :
    UniformContDiffBound l U k (fun n => (e n).connectionFormJKPart) := by
  have hU := isOpen_of_frame_isSmoothOn hS
  refine (uniformContDiffBound_piLp_iff hU).1 fun i => ?_
  have hs : UniformContDiffBound l U k (fun n x => (e n).connectionFormICoeff x i) :=
    uniformContDiffBound_continuousLinearMap_comp (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) (uniformContDiffBound_connectionFormICoeff hS hB)
  exact uniformContDiffBound_congr (uniformContDiffBound_sub (uniformContDiffBound_selfDualConnectionForm hS hB i) (uniformContDiffBound_smul hs (uniformContDiffBound_const k (imaginaryUnits 0) hU)))
    (Eventually.of_forall fun n x _ => rfl)

theorem uniformContDiffBound_covariantDeriv_zero {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U (k + 1) f) :
    UniformContDiffBound l U k (fun n => covariantDeriv (e n) (0 : Connection ℝ) (f n)) := by
  refine (uniformContDiffBound_piLp_iff (isOpen_of_frame_isSmoothOn hS)).1 fun i => ?_
  exact uniformContDiffBound_congr (uniformContDiffBound_fderiv_apply hf (uniformContDiffBound_basisVector hS hB i))
    (Eventually.of_forall fun n x _ => by simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv])

theorem uniformContDiffBound_quarterComplexGradient {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U (k + 1) f) :
    UniformContDiffBound l U k (fun n => quarterComplexGradient (e n) (f n)) :=
  uniformContDiffBound_congr (uniformContDiffBound_continuousLinearMap_comp ((-(1 / 4) : ℝ) • leftRightMulCLM (imaginaryUnits 0) 1) (uniformContDiffBound_covariantDeriv_zero hS hB hf))
    (Eventually.of_forall fun n x _ => by simp [quarterComplexGradient, Frame.scaledComplexGradient, complexStructure])

end
end MonopoleEquations.UniformDerivativeBounds

namespace MonopoleEquations.UniformDerivativeBounds
section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame}
variable [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem uniformContDiffBound_covariantDeriv_cotangentTensor {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) {w : ι → RealFourSpace → RealFourSpace} (hw : UniformContDiffBound l U (k + 1) w) :
    UniformContDiffBound l U k (fun n => covariantDeriv (e n) (Connection.cotangentTensor 0 (e n)) (w n)) := by
  have hU := isOpen_of_frame_isSmoothOn hS
  refine (uniformContDiffBound_piLp_iff hU).1 fun i => (uniformContDiffBound_piLp_iff hU).1 fun j => ?_
  have h1 : UniformContDiffBound l U k (fun n x => fderiv ℝ (w n) x ((e n).basisVector i x) j) :=
    uniformContDiffBound_continuousLinearMap_comp (EuclideanSpace.proj j : RealFourSpace →L[ℝ] ℝ) (uniformContDiffBound_fderiv_apply hw (uniformContDiffBound_mono (uniformContDiffBound_basisVector hS hB i) (Nat.le_succ k)))
  have h2 := uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hU fun m _ =>
    uniformContDiffBound_mul (uniformContDiffBound_connectionCoeff hS hB i j m) (uniformContDiffBound_continuousLinearMap_comp (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ) (uniformContDiffBound_mono hw (Nat.le_succ k)))
  refine uniformContDiffBound_congr (uniformContDiffBound_sub h1 h2) (Eventually.of_forall fun n x _ => ?_)
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Connection.cotangentTensor, sub_eq_add_neg]

theorem uniformContDiffBound_quarterTwistSelfDualCurvature {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 2) K) {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U (k + 2) f)
    (a : Fin 3) : UniformContDiffBound l U k (fun n x => quarterTwistSelfDualCurvature (e n) (f n) x a) := by
  have hB1 : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K := by
    filter_upwards [hB] with n hb x hx using ⟨(hb x hx).1, fun j hj => (hb x hx).2 j (by omega)⟩
  have hw : UniformContDiffBound l U (k + 1) (fun n y => (e n).connectionFormICoeff y + quarterComplexGradient (e n) (f n) y) :=
    uniformContDiffBound_add (uniformContDiffBound_connectionFormICoeff hS hB) (uniformContDiffBound_quarterComplexGradient hS hB1 hf)
  have := uniformContDiffBound_continuousLinearMap_comp ((EuclideanSpace.proj a : SelfDualTensor ℝ →L[ℝ] ℝ) ∘L selfDualComponents ℝ ∘L antisymmetrize ℝ) (uniformContDiffBound_covariantDeriv_cotangentTensor hS hB1 hw)
  exact uniformContDiffBound_congr this (Eventually.of_forall fun n x _ => rfl)

end
end MonopoleEquations.UniformDerivativeBounds
