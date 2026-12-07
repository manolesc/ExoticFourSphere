import MonopoleEquations.PhaseTransitionEnergy.UniformContDiffBound
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UniformChartBounds

def BoundedFrameData (C : ℝ) : Type := {t : Frame × (RealFourSpace → ℝ) × Set RealFourSpace // IsOpen t.2.2 ∧ t.2.2 ⊆ ball 0 1 ∧
  t.1.IsSmoothOn t.2.2 ∧ FrameBoundedOn t.1 (ball 0 1) 12 C ∧ ContDiffOn ℝ ∞ t.2.1 t.2.2 ∧
  IteratedFDerivBoundedOn t.2.1 (ball 0 1) 12 C}

theorem divCovariantDeriv_eq_sum (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) : divCovariantDeriv e (0 : Connection ℝ) u x =
    ∑ i, (piLpProj ℝ i (fderiv ℝ (covariantDeriv e (0 : Connection ℝ) u) x (e.basisVector i x)) -
      ∑ k, e.connectionCoeff i i k x * piLpProj ℝ k (covariantDeriv e (0 : Connection ℝ) u x)) := by
  simp [divCovariantDeriv, divergence, covariantDeriv, covariantDerivAlong, Connection.cotangentTensor, Frame.directionalDeriv, piLpCLM_apply]
  rw [← Finset.sum_sub_distrib]
  simp [sub_eq_add_neg]

section
variable {C : ℝ}
def domain : BoundedFrameData C → Set RealFourSpace := fun n => n.1.2.2
def frame : BoundedFrameData C → Frame := fun n => n.1.1
def scalarFunction : BoundedFrameData C → RealFourSpace → ℝ := fun n => n.1.2.1

theorem isOpen_domain : ∀ n : BoundedFrameData C, IsOpen (domain n) := fun n => n.2.1
theorem frame_isSmoothOn_domain : ∀ n : BoundedFrameData C, (frame n).IsSmoothOn (domain n) := fun n => n.2.2.2.1
theorem norm_coframe_le : ∀ n : BoundedFrameData C, ∀ x ∈ domain n, ‖(frame n).coframe x‖ ≤ C :=
  fun n x hx => (n.2.2.2.2.1 x (n.2.2.1 hx)).1

theorem uniformContDiffBound_frame : UniformContDiffBound ⊤ (domain (C := C)) 12 frame :=
  ⟨C, Filter.Eventually.of_forall fun n => ⟨isOpen_domain n, (frame_isSmoothOn_domain n).contDiffOn,
    fun j hj y hy => (n.2.2.2.2.1 y (n.2.2.1 hy)).2 j hj⟩⟩

theorem uniformContDiffBound_scalarFunction : UniformContDiffBound ⊤ (domain (C := C)) 12 scalarFunction :=
  ⟨C, Filter.Eventually.of_forall fun n => ⟨isOpen_domain n, n.2.2.2.2.2.1,
    fun j hj y hy => n.2.2.2.2.2.2 y (n.2.2.1 hy) j hj⟩⟩

variable (hU : UniformContDiffBoundClosure)
include hU

theorem uniformContDiffBound_structureCoeff_of_le_twelve (d : ℕ) (hd : d + 1 ≤ 12) (i j k : Fin 4) :
    UniformContDiffBound ⊤ (domain (C := C)) d fun n => (frame n).structureCoeff i j k :=
  uniformContDiffBound_structureCoeff_of_frame hU frame_isSmoothOn_domain norm_coframe_le (uniformContDiffBound_mono hU uniformContDiffBound_frame hd) i j k

theorem uniformContDiffBound_connectionCoeff (i j k : Fin 4) : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n => (frame n).connectionCoeff i j k := by
  have h := uniformContDiffBound_smul hU (1 / 2) (uniformContDiffBound_sub hU (uniformContDiffBound_sub hU (uniformContDiffBound_structureCoeff_of_le_twelve (C := C) hU 1 (by norm_num) i j k)
    (uniformContDiffBound_structureCoeff_of_le_twelve (C := C) hU 1 (by norm_num) i k j)) (uniformContDiffBound_structureCoeff_of_le_twelve (C := C) hU 1 (by norm_num) j k i))
  refine uniformContDiffBound_congr hU h fun n x _ => ?_
  simp only [Frame.connectionCoeff, smul_eq_mul]
  ring

theorem uniformContDiffBound_basisVector (i : Fin 4) : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n => (frame n).basisVector i :=
  uniformContDiffBound_congr hU (uniformContDiffBound_clm_apply hU (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))
    (uniformContDiffBound_mono hU uniformContDiffBound_frame (by norm_num : 1 ≤ 12))) fun _ _ _ => rfl

theorem uniformContDiffBound_curvatureTensor [Fact CurvatureOfInducedConnections] (i j k l : Fin 4) :
    UniformContDiffBound ⊤ (domain (C := C)) 0 fun n x => (frame n).curvatureTensor x i j k l := by
  have dl : ∀ a b c : Fin 4, UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => fderiv ℝ ((frame n).connectionCoeff a b c) :=
    fun a b c => ((uniformContDiffBound_succ_iff hU).1 (uniformContDiffBound_connectionCoeff (C := C) hU a b c)).2
  have l0 : ∀ a b c : Fin 4, UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => (frame n).connectionCoeff a b c :=
    fun a b c => uniformContDiffBound_mono hU (uniformContDiffBound_connectionCoeff (C := C) hU a b c) (Nat.zero_le 1)
  have hbasis : ∀ a : Fin 4, UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => (frame n).basisVector a :=
    fun a => uniformContDiffBound_mono hU (uniformContDiffBound_basisVector (C := C) hU a) (Nat.zero_le 1)
  have T1 := uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] ℝ)) (dl j k l) (hbasis i)
  have T2 := uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] ℝ)) (dl i k l) (hbasis j)
  have T3 := uniformContDiffBound_sum hU Finset.univ (fun m n x =>
    (frame n).connectionCoeff j k m x * (frame n).connectionCoeff i m l x - (frame n).connectionCoeff i k m x * (frame n).connectionCoeff j m l x) isOpen_domain
    fun m _ => uniformContDiffBound_sub hU (uniformContDiffBound_mul hU (l0 j k m) (l0 i m l)) (uniformContDiffBound_mul hU (l0 i k m) (l0 j m l))
  have Tsum := uniformContDiffBound_sum hU Finset.univ (fun m n x => (frame n).structureCoeff i j m x * (frame n).connectionCoeff m k l x) isOpen_domain
    fun m _ => uniformContDiffBound_mul hU (uniformContDiffBound_structureCoeff_of_le_twelve (C := C) hU 0 (by norm_num) i j m) (l0 m k l)
  refine uniformContDiffBound_congr hU (uniformContDiffBound_sub hU (uniformContDiffBound_add hU (uniformContDiffBound_sub hU T1 T2) T3) Tsum) fun n x hx => ?_
  rw [(Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff (frame_isSmoothOn_domain n) x hx]
  rfl

theorem uniformContDiffBound_curvatureAsTensor [Fact CurvatureOfInducedConnections] : UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => (frame n).curvatureAsTensor :=
  uniformContDiffBound_piLp hU _ isOpen_domain fun i => uniformContDiffBound_piLp hU _ isOpen_domain fun j => uniformContDiffBound_piLp hU _ isOpen_domain fun k => uniformContDiffBound_piLp hU _ isOpen_domain fun l =>
    uniformContDiffBound_curvatureTensor (C := C) hU i j k l

theorem uniformContDiffBound_covariantDeriv : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n => covariantDeriv (frame n) (0 : Connection ℝ) (scalarFunction n) := by
  have du : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n => fderiv ℝ (scalarFunction n) :=
    ((uniformContDiffBound_succ_iff hU).1 (uniformContDiffBound_mono hU uniformContDiffBound_scalarFunction (by norm_num : 1 + 1 ≤ 12))).2
  refine uniformContDiffBound_piLp hU _ isOpen_domain fun a => uniformContDiffBound_congr hU
    (uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] ℝ)) du (uniformContDiffBound_basisVector (C := C) hU a)) fun n x _ => ?_
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem uniformContDiffBound_divCovariantDeriv : UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => divCovariantDeriv (frame n) (0 : Connection ℝ) (scalarFunction n) := by
  have hG := uniformContDiffBound_covariantDeriv (C := C) hU
  have dG := ((uniformContDiffBound_succ_iff hU).1 hG).2
  have G0 := uniformContDiffBound_mono hU hG (Nat.zero_le 1)
  have h := uniformContDiffBound_sum hU Finset.univ (fun i n x =>
    piLpProj ℝ i (fderiv ℝ (covariantDeriv (frame n) (0 : Connection ℝ) (scalarFunction n)) x ((frame n).basisVector i x)) -
      ∑ k, (frame n).connectionCoeff i i k x * piLpProj ℝ k (covariantDeriv (frame n) (0 : Connection ℝ) (scalarFunction n) x)) isOpen_domain fun i _ =>
    uniformContDiffBound_sub hU (uniformContDiffBound_clm_apply hU (piLpProj ℝ i) (uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] CotangentTensor ℝ)) dG
      (uniformContDiffBound_mono hU (uniformContDiffBound_basisVector (C := C) hU i) (Nat.zero_le 1))))
      (uniformContDiffBound_sum hU Finset.univ _ isOpen_domain fun k _ =>
        uniformContDiffBound_mul hU (uniformContDiffBound_mono hU (uniformContDiffBound_connectionCoeff (C := C) hU i i k) (Nat.zero_le 1)) (uniformContDiffBound_clm_apply hU (piLpProj ℝ k) G0))
  exact uniformContDiffBound_congr hU h fun n x _ => divCovariantDeriv_eq_sum _ _ _
end

theorem exists_curvature_deriv_bound_of_frameBoundedOn [Fact CurvatureOfInducedConnections] (C : ℝ) : ∃ C' : ℝ, 0 < C' ∧ ∀ (e : Frame) (u : RealFourSpace → ℝ) (W : Set RealFourSpace),
    IsOpen W → W ⊆ ball 0 1 → e.IsSmoothOn W → FrameBoundedOn e (ball 0 1) 12 C → ContDiffOn ℝ ∞ u W →
    IteratedFDerivBoundedOn u (ball 0 1) 12 C → ∀ x ∈ W,
    ‖e.curvatureAsTensor x‖ ≤ C' ∧ ‖covariantDeriv e (0 : Connection ℝ) u x‖ ≤ C' ∧ |divCovariantDeriv e (0 : Connection ℝ) u x| ≤ C' := by
  have hU := uniformContDiffBoundClosure_holds
  obtain ⟨C1, h1⟩ := exists_bound_of_uniformContDiffBound_zero (uniformContDiffBound_curvatureAsTensor (C := C) hU)
  obtain ⟨C2, h2⟩ := exists_bound_of_uniformContDiffBound_zero (uniformContDiffBound_mono hU (uniformContDiffBound_covariantDeriv (C := C) hU) (Nat.zero_le 1))
  obtain ⟨C3, h3⟩ := exists_bound_of_uniformContDiffBound_zero (uniformContDiffBound_divCovariantDeriv (C := C) hU)
  refine ⟨max (max C1 C2) (max C3 1), by positivity, fun e u W hW hWb he hFe hu hFu x hx => ?_⟩
  let n : BoundedFrameData C := ⟨(e, u, W), hW, hWb, he, hFe, hu, hFu⟩
  refine ⟨(h1 n x hx).trans ?_, (h2 n x hx).trans ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]
    exact (h3 n x hx).trans ((le_max_left _ _).trans (le_max_right _ _))

end UniformChartBounds
end MonopoleEquations
