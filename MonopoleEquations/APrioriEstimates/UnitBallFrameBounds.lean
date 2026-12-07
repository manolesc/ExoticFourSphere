import MonopoleEquations.APrioriEstimates.LocalMeanValueBounds
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace LocalMeanValueEstimate

def BoundedUnitBallData (K : ℝ) : Type := {t : Frame × (RealFourSpace → ℝ) // t.1.IsSmoothOn (ball 0 1) ∧
  FrameBoundedOn t.1 (ball 0 1) 12 K ∧ ContDiffOn ℝ ∞ t.2 (ball 0 1) ∧ IteratedFDerivBoundedOn t.2 (ball 0 1) 12 K}

def connectionCoeffTrace (e : Frame) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 fun k => ∑ i, e.connectionCoeff i i k x

theorem imI_eq_inner (p : ℍ) : p.imI = ⟪imaginaryUnits 0, p⟫ := by
  rw [Quaternion.inner_def]; simp [imaginaryUnits, Quaternion.re_mul]

section
variable {K : ℝ}
def unitBallDomain : BoundedUnitBallData K → Set RealFourSpace := fun _ => ball 0 1
def frame : BoundedUnitBallData K → Frame := fun n => n.1.1
def scalarFunction : BoundedUnitBallData K → RealFourSpace → ℝ := fun n => n.1.2

theorem isOpen_unitBallDomain : ∀ n : BoundedUnitBallData K, IsOpen (unitBallDomain n) := fun _ => isOpen_ball
theorem frame_isSmoothOn : ∀ n : BoundedUnitBallData K, (frame n).IsSmoothOn (unitBallDomain n) := fun n => n.2.1
theorem norm_coframe_le : ∀ n : BoundedUnitBallData K, ∀ x ∈ unitBallDomain n, ‖(frame n).coframe x‖ ≤ K := fun n x hx => (n.2.2.1 x hx).1

theorem uniformContDiffBound_frame : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 12 frame :=
  ⟨K, Filter.Eventually.of_forall fun n => ⟨isOpen_unitBallDomain n, (frame_isSmoothOn n).contDiffOn,
    fun j hj y hy => (n.2.2.1 y hy).2 j hj⟩⟩

theorem uniformContDiffBound_scalarFunction : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 12 scalarFunction :=
  ⟨K, Filter.Eventually.of_forall fun n => ⟨isOpen_unitBallDomain n, n.2.2.2.1, fun j hj y hy => n.2.2.2.2 y hy j hj⟩⟩

variable (hU : UniformContDiffBoundClosure)
include hU

theorem uniformContDiffBound_structureCoeff_rescaledFrame (d : ℕ) (hd : d + 1 ≤ 12) (i j k : Fin 4) :
    UniformContDiffBound ⊤ (unitBallDomain (K := K)) d fun n => (frame n).structureCoeff i j k :=
  uniformContDiffBound_structureCoeff_of_frame hU frame_isSmoothOn norm_coframe_le (uniformContDiffBound_mono hU uniformContDiffBound_frame hd) i j k

theorem uniformContDiffBound_connectionCoeff (i j k : Fin 4) : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n => (frame n).connectionCoeff i j k := by
  have h := uniformContDiffBound_const_smul hU (1 / 2) (uniformContDiffBound_sub hU (uniformContDiffBound_sub hU (uniformContDiffBound_structureCoeff_rescaledFrame (K := K) hU 1 (by norm_num) i j k)
    (uniformContDiffBound_structureCoeff_rescaledFrame (K := K) hU 1 (by norm_num) i k j)) (uniformContDiffBound_structureCoeff_rescaledFrame (K := K) hU 1 (by norm_num) j k i))
  refine uniformContDiffBound_of_eqOn hU h fun n x _ => ?_
  simp only [Frame.connectionCoeff, smul_eq_mul]
  ring

theorem uniformContDiffBound_basisVector (i : Fin 4) : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n => (frame n).basisVector i :=
  uniformContDiffBound_of_eqOn hU (uniformContDiffBound_clm_apply hU (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))
    (uniformContDiffBound_mono hU uniformContDiffBound_frame (by norm_num : 1 ≤ 12))) fun _ _ _ => rfl

theorem uniformContDiffBound_covariantDeriv_scalarFunction : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n => covariantDeriv (frame n) (0 : Connection ℝ) (scalarFunction n) := by
  have du : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n => fderiv ℝ (scalarFunction n) :=
    ((uniformContDiffBound_succ_iff hU).1 (uniformContDiffBound_mono hU uniformContDiffBound_scalarFunction (by norm_num : 1 + 1 ≤ 12))).2
  refine uniformContDiffBound_pi hU _ isOpen_unitBallDomain fun a => uniformContDiffBound_of_eqOn hU
    (uniformContDiffBound_bilinear_apply hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] ℝ)) du (uniformContDiffBound_basisVector (K := K) hU a)) fun n x _ => ?_
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem uniformContDiffBound_selfDualConnectionForm (i : Fin 4) : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n x => (frame n).selfDualConnectionForm x i := by
  have h := uniformContDiffBound_sum hU Finset.univ (fun j n x => ∑ k, (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) (quaternionBasis k * star (quaternionBasis j))) ((1 / 4 : ℝ) • (frame n).connectionCoeff i j k x)) isOpen_unitBallDomain
    fun j _ => uniformContDiffBound_sum hU Finset.univ _ isOpen_unitBallDomain fun k _ =>
      uniformContDiffBound_clm_apply hU _ (uniformContDiffBound_const_smul hU (1 / 4) (uniformContDiffBound_connectionCoeff (K := K) hU i j k))
  refine uniformContDiffBound_of_eqOn hU h fun n x _ => ?_
  simp only [Frame.selfDualConnectionForm, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

theorem uniformContDiffBound_connectionFormICoeff : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n => (frame n).connectionFormICoeff :=
  uniformContDiffBound_pi hU _ isOpen_unitBallDomain fun i => uniformContDiffBound_of_eqOn hU (uniformContDiffBound_clm_apply hU (innerSL ℝ (imaginaryUnits 0)) (uniformContDiffBound_selfDualConnectionForm (K := K) hU i))
    fun n x _ => by simp [Frame.connectionFormICoeff, imI_eq_inner]

theorem uniformContDiffBound_connectionFormJKPart : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 0 fun n => (frame n).connectionFormJKPart :=
  uniformContDiffBound_pi hU _ isOpen_unitBallDomain fun i => uniformContDiffBound_of_eqOn hU (uniformContDiffBound_sub hU (uniformContDiffBound_mono hU (uniformContDiffBound_selfDualConnectionForm (K := K) hU i) (Nat.zero_le 1))
    (uniformContDiffBound_clm_apply hU (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (imaginaryUnits 0))
      (uniformContDiffBound_clm_apply hU (EuclideanSpace.proj i) (uniformContDiffBound_mono hU (uniformContDiffBound_connectionFormICoeff (K := K) hU) (Nat.zero_le 1)))))
    fun n x _ => by simp [Frame.connectionFormJKPart]

theorem uniformContDiffBound_quarterComplexGradient : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n => quarterComplexGradient (frame n) (scalarFunction n) :=
  uniformContDiffBound_of_eqOn hU (uniformContDiffBound_clm_apply hU ((-(1 / 4 : ℝ)) • leftRightMulCLM (imaginaryUnits 0) 1) (uniformContDiffBound_covariantDeriv_scalarFunction (K := K) hU))
    fun n x _ => by simp [quarterComplexGradient, Frame.scaledComplexGradient, complexStructure]

theorem uniformContDiffBound_quarterTwistSelfDualCurvature : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 0 fun n => quarterTwistSelfDualCurvature (frame n) (scalarFunction n) := by
  have hw : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 1 fun n y => (frame n).connectionFormICoeff y + quarterComplexGradient (frame n) (scalarFunction n) y :=
    uniformContDiffBound_add hU (uniformContDiffBound_connectionFormICoeff (K := K) hU) (uniformContDiffBound_quarterComplexGradient (K := K) hU)
  have hdw := ((uniformContDiffBound_succ_iff hU).1 hw).2
  have hw0 := uniformContDiffBound_mono hU hw (Nat.zero_le 1)
  have hc : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 0 fun n => covariantDeriv (frame n) (Connection.cotangentTensor 0 (frame n))
      (fun y => (frame n).connectionFormICoeff y + quarterComplexGradient (frame n) (scalarFunction n) y) :=
    uniformContDiffBound_pi hU _ isOpen_unitBallDomain fun i => uniformContDiffBound_pi hU _ isOpen_unitBallDomain fun j => uniformContDiffBound_of_eqOn hU
      (uniformContDiffBound_sub hU (uniformContDiffBound_clm_apply hU (EuclideanSpace.proj j) (uniformContDiffBound_bilinear_apply hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace))
        hdw (uniformContDiffBound_mono hU (uniformContDiffBound_basisVector (K := K) hU i) (Nat.zero_le 1))))
        (uniformContDiffBound_sum hU Finset.univ _ isOpen_unitBallDomain fun k _ => uniformContDiffBound_mul hU
          (uniformContDiffBound_mono hU (uniformContDiffBound_connectionCoeff (K := K) hU i j k) (Nat.zero_le 1)) (uniformContDiffBound_clm_apply hU (EuclideanSpace.proj k) hw0)))
      fun n x _ => by
        simp [covariantDeriv, covariantDerivAlong, Connection.cotangentTensor, Frame.directionalDeriv, sub_eq_add_neg]
        simp only [mul_add, Finset.sum_add_distrib, neg_add]
  exact uniformContDiffBound_of_eqOn hU (uniformContDiffBound_clm_apply hU (selfDualComponents ℝ ∘L antisymmetrize ℝ) hc) fun n x _ => by simp [quarterTwistSelfDualCurvature, Frame.twistSelfDualCurvature]

theorem uniformContDiffBound_connectionCoeffTrace : UniformContDiffBound ⊤ (unitBallDomain (K := K)) 0 fun n => connectionCoeffTrace (frame n) :=
  uniformContDiffBound_pi hU _ isOpen_unitBallDomain fun k => uniformContDiffBound_of_eqOn hU (uniformContDiffBound_sum hU Finset.univ _ isOpen_unitBallDomain fun i _ =>
    uniformContDiffBound_mono hU (uniformContDiffBound_connectionCoeff (K := K) hU i i k) (Nat.zero_le 1)) fun n x _ => by simp [connectionCoeffTrace]
end

theorem exists_norm_seedTerms_le_of_frameBoundedOn (hU : UniformContDiffBoundClosure) (K : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (e : Frame) (f : RealFourSpace → ℝ),
    e.IsSmoothOn (ball 0 1) → FrameBoundedOn e (ball 0 1) 12 K → ContDiffOn ℝ ∞ f (ball 0 1) →
    IteratedFDerivBoundedOn f (ball 0 1) 12 K → ∀ x ∈ ball (0 : RealFourSpace) 1,
    ‖quarterComplexGradient e f x‖ ≤ M ∧ ‖e.connectionFormJKPart x‖ ≤ M ∧ ‖quarterTwistSelfDualCurvature e f x‖ ≤ M ∧ ‖connectionCoeffTrace e x‖ ≤ M := by
  obtain ⟨C1, h1⟩ := exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_mono hU (uniformContDiffBound_quarterComplexGradient (K := K) hU) (Nat.zero_le 1))
  obtain ⟨C2, h2⟩ := exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_connectionFormJKPart (K := K) hU)
  obtain ⟨C3, h3⟩ := exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_quarterTwistSelfDualCurvature (K := K) hU)
  obtain ⟨C4, h4⟩ := exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_connectionCoeffTrace (K := K) hU)
  refine ⟨max (max C1 C2) (max (max C3 C4) 0), le_max_of_le_right (le_max_right _ _),
    fun e f he hFe hf hFf x hx => ?_⟩
  let n : BoundedUnitBallData K := ⟨(e, f), he, hFe, hf, hFf⟩
  refine ⟨(h1 n x hx).trans ?_, (h2 n x hx).trans ?_, (h3 n x hx).trans ?_, (h4 n x hx).trans ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨E, hE⟩ := h
  rw [← hE]
  exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero

theorem exists_pos_le_volumeDensity (K : ℝ) : ∃ c > 0, ∀ (e : Frame) (x : RealFourSpace), (e x).IsInvertible → ‖e x‖ ≤ K →
    c ≤ e.volumeDensity x := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace →L[ℝ] RealFourSpace) K).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(|M| + 1)⁻¹, by positivity, fun e x hi hx => ?_⟩
  have hd : 0 < |(e x).det| := abs_pos.2 (det_ne_zero_of_isInvertible hi)
  have h1 : |(e x).det| ≤ |M| + 1 := by
    have := hM (e x) (by simpa using hx)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  exact inv_anti₀ hd h1

end LocalMeanValueEstimate
end MonopoleEquations
