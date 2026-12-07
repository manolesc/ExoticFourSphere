import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformCovariantJetBounds
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame} {k : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem uniformContDiffBound_sub {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l U k f) (hg : UniformContDiffBound l U k g) :
    UniformContDiffBound l U k fun n x => f n x - g n x := UniformCovariantJetBounds.uniformContDiffBound_sub hf hg
theorem uniformContDiffBound_smul {f : ι → RealFourSpace → ℝ} {g : ι → RealFourSpace → W} (hf : UniformContDiffBound l U k f) (hg : UniformContDiffBound l U k g) :
    UniformContDiffBound l U k fun n x => f n x • g n x := UniformContDiffBound.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
theorem uniformContDiffBound_smul_const {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U k f) (a : W) :
    UniformContDiffBound l U k fun n x => f n x • a := hf.continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ a)
theorem uniformContDiffBound_const_smul (a : ℝ) {f : ι → RealFourSpace → W} (hf : UniformContDiffBound l U k f) :
    UniformContDiffBound l U k fun n x => a • f n x := hf.continuousLinearMap_comp (a • ContinuousLinearMap.id ℝ W)

structure UniformFrameBounds (l : Filter ι) (U : ι → Set RealFourSpace) (e : ι → Frame) : Prop where
  eventually_isSmoothOn : ∀ᶠ n in l, (e n).IsSmoothOn (U n)
  uniformContDiffBound_frame : UniformContDiffBound l U 2 e
  uniformContDiffBound_structureCoeff : ∀ i j m, UniformContDiffBound l U 1 fun n => (e n).structureCoeff i j m

theorem UniformFrameBounds.eventually_isOpen (h : UniformFrameBounds l U e) : ∀ᶠ n in l, IsOpen (U n) := h.eventually_isSmoothOn.mono fun _ h => h.isOpen
theorem UniformFrameBounds.uniformContDiffBound_of_succ (h : UniformFrameBounds l U e) {f : ι → RealFourSpace → W} (hf : UniformContDiffBound l U (k + 1) f) : UniformContDiffBound l U k f :=
  hf.mono (Nat.le_succ k) (h.eventually_isOpen.mono fun _ h => ⟨h, subset_rfl⟩)

theorem UniformFrameBounds.uniformContDiffBound_directionalDeriv (h : UniformFrameBounds l U e) (hk : k ≤ 2) {f : ι → RealFourSpace → W} (hf : UniformContDiffBound l U (k + 1) f) (i : Fin 4) :
    UniformContDiffBound l U k fun n x => (e n).directionalDeriv i (f n) x :=
  UniformContDiffBound.bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] W)) (UniformContDiffBound.succ_iff.1 hf).2
    ((h.uniformContDiffBound_frame.mono hk (h.eventually_isOpen.mono fun _ h => ⟨h, subset_rfl⟩)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))))

theorem UniformFrameBounds.uniformContDiffBound_connectionCoeff (h : UniformFrameBounds l U e) (i j m : Fin 4) : UniformContDiffBound l U 1 fun n x => (e n).connectionCoeff i j m x :=
  (uniformContDiffBound_const_smul (1 / 2 : ℝ) (uniformContDiffBound_sub (uniformContDiffBound_sub (h.uniformContDiffBound_structureCoeff i j m) (h.uniformContDiffBound_structureCoeff i m j)) (h.uniformContDiffBound_structureCoeff j m i))).congr_eventuallyEqOn
    (.of_forall fun n x _ => by simp only [Frame.connectionCoeff, smul_eq_mul]; ring)

theorem UniformFrameBounds.uniformContDiffBound_selfDualConnectionForm (h : UniformFrameBounds l U e) (i : Fin 4) : UniformContDiffBound l U 1 fun n x => (e n).selfDualConnectionForm x i :=
  UniformContDiffBound.sum _ h.eventually_isOpen fun j _ => UniformContDiffBound.sum _ h.eventually_isOpen fun m _ =>
    (uniformContDiffBound_smul_const (uniformContDiffBound_const_smul (1 / 4 : ℝ) (h.uniformContDiffBound_connectionCoeff i j m)) (quaternionBasis m * star (quaternionBasis j))).congr_eventuallyEqOn
      (.of_forall fun n x _ => by simp only [smul_eq_mul]; congr 1; ring)

theorem UniformFrameBounds.uniformContDiffBound_connectionFormICoeff (h : UniformFrameBounds l U e) (i : Fin 4) : UniformContDiffBound l U 1 fun n x => (e n).connectionFormICoeff x i :=
  ((h.uniformContDiffBound_selfDualConnectionForm i).continuousLinearMap_comp (innerSL ℝ (imaginaryUnits 0))).congr_eventuallyEqOn (.of_forall fun n x _ => by
    simp only [innerSL_apply_apply, ← QuaternionicConnectionTensor.imCoords_eq_inner]; rfl)

theorem UniformFrameBounds.uniformContDiffBound_connectionFormJKPart (h : UniformFrameBounds l U e) : UniformContDiffBound l U 0 fun n x => (e n).connectionFormJKPart x :=
  h.uniformContDiffBound_of_succ ((UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 fun i => uniformContDiffBound_sub (h.uniformContDiffBound_selfDualConnectionForm i) (uniformContDiffBound_smul_const (h.uniformContDiffBound_connectionFormICoeff i) (imaginaryUnits 0)))

theorem UniformFrameBounds.uniformContDiffBound_quarterComplexGradient (h : UniformFrameBounds l U e) {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U 2 f) :
    UniformContDiffBound l U 1 fun n x => quarterComplexGradient (e n) (f n) x := by
  have h1 : UniformContDiffBound l U 1 fun n x => covariantDeriv (e n) (0 : Connection ℝ) (f n) x :=
    (UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 fun i => (h.uniformContDiffBound_directionalDeriv (by norm_num) hf i).congr_eventuallyEqOn
      (.of_forall fun n x _ => by simp [covariantDeriv, covariantDerivAlong])
  exact uniformContDiffBound_const_smul (-(1 / 4)) (h1.continuousLinearMap_comp (leftRightMulCLM (imaginaryUnits 0) 1))

theorem UniformFrameBounds.uniformContDiffBound_connectionFormICoeff_add_gradient (h : UniformFrameBounds l U e) {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U 2 f) (i : Fin 4) :
    UniformContDiffBound l U 1 fun n x => (e n).connectionFormICoeff x i + quarterComplexGradient (e n) (f n) x i :=
  (h.uniformContDiffBound_connectionFormICoeff i).add ((UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).2 (h.uniformContDiffBound_quarterComplexGradient hf) i)

theorem UniformFrameBounds.uniformContDiffBound_contractedCurvature [Fact CurvatureOfInducedConnections] (h : UniformFrameBounds l U e) (j m : Fin 4) : UniformContDiffBound l U 0 fun n x => (e n).contractedCurvature x j m := by
  refine UniformContDiffBound.sum _ h.eventually_isOpen fun i _ => ?_
  have hm : ∀ {f g : ι → RealFourSpace → ℝ}, UniformContDiffBound l U 1 f → UniformContDiffBound l U 1 g → UniformContDiffBound l U 0 fun n x => f n x * g n x :=
    fun hf hg => h.uniformContDiffBound_of_succ (uniformContDiffBound_smul hf hg)
  refine (uniformContDiffBound_sub (((uniformContDiffBound_sub (h.uniformContDiffBound_directionalDeriv (by norm_num) (h.uniformContDiffBound_connectionCoeff j m i) i) (h.uniformContDiffBound_directionalDeriv (by norm_num) (h.uniformContDiffBound_connectionCoeff i m i) j))).add
    (UniformContDiffBound.sum Finset.univ h.eventually_isOpen fun a _ => uniformContDiffBound_sub (hm (h.uniformContDiffBound_connectionCoeff j m a) (h.uniformContDiffBound_connectionCoeff i a i))
      (hm (h.uniformContDiffBound_connectionCoeff i m a) (h.uniformContDiffBound_connectionCoeff j a i))))
    (UniformContDiffBound.sum Finset.univ h.eventually_isOpen fun a _ => hm (h.uniformContDiffBound_structureCoeff i j a) (h.uniformContDiffBound_connectionCoeff a m i))).congr_eventuallyEqOn
    (h.eventually_isSmoothOn.mono fun n hn x hx => (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff hn x hx i j m i)

theorem UniformFrameBounds.uniformContDiffBound_quarterTwistSelfDualCurvature (h : UniformFrameBounds l U e) {f : ι → RealFourSpace → ℝ} (hf : UniformContDiffBound l U 2 f) :
    UniformContDiffBound l U 0 fun n x => quarterTwistSelfDualCurvature (e n) (f n) x := by
  have hs : UniformContDiffBound l U 1 fun n x => (e n).connectionFormICoeff x + quarterComplexGradient (e n) (f n) x := (UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 (h.uniformContDiffBound_connectionFormICoeff_add_gradient hf)
  have h1 : UniformContDiffBound l U 0 fun n x =>
      covariantDeriv (e n) (Connection.cotangentTensor 0 (e n)) (fun y => (e n).connectionFormICoeff y + quarterComplexGradient (e n) (f n) y) x := by
    refine (UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 fun i => (UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 fun j => ?_
    refine (uniformContDiffBound_sub ((UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).2 (h.uniformContDiffBound_directionalDeriv (by norm_num) hs i) j) (UniformContDiffBound.sum Finset.univ h.eventually_isOpen fun a _ =>
      h.uniformContDiffBound_of_succ (uniformContDiffBound_smul (h.uniformContDiffBound_connectionCoeff i j a) (h.uniformContDiffBound_connectionFormICoeff_add_gradient hf a)))).congr_eventuallyEqOn (.of_forall fun n x _ => ?_)
    simp [covariantDeriv, covariantDerivAlong, Connection.cotangentTensor, sub_eq_add_neg, mul_add, Finset.sum_add_distrib, add_comm]
  exact h1.continuousLinearMap_comp (selfDualComponents ℝ ∘L antisymmetrize ℝ)

theorem UniformFrameBounds.uniformContDiffBound_fieldStrength (h : UniformFrameBounds l U e) {A : ι → GaugePotential 2 2} (hA : ∀ i, UniformContDiffBound l U 1 fun n x => A n x i) :
    UniformContDiffBound l U 0 fun n x => fieldStrength (e n) (A n) x :=
  (UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 fun i => (UniformContDiffBound.forall_piLp_apply_iff h.eventually_isOpen).1 fun j =>
    uniformContDiffBound_sub ((uniformContDiffBound_sub (h.uniformContDiffBound_directionalDeriv (by norm_num) (hA j) i) (h.uniformContDiffBound_directionalDeriv (by norm_num) (hA i) j)).add
      (h.uniformContDiffBound_of_succ (UniformContDiffBound.bilinear InfinitesimalGaugeAlgebra.bracket (hA i) (hA j))))
      (UniformContDiffBound.sum Finset.univ h.eventually_isOpen fun a _ => h.uniformContDiffBound_of_succ (uniformContDiffBound_smul (h.uniformContDiffBound_structureCoeff i j a) (hA a)))

theorem UniformFrameBounds.uniformContDiffBound_curvature (h : UniformFrameBounds l U e) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Γ : ι → Connection V} (hA : ∀ i, UniformContDiffBound l U 1 fun n x => Γ n x i) (i j : Fin 4) :
    UniformContDiffBound l U 0 fun n x => curvature (e n) (Γ n) x i j :=
  uniformContDiffBound_sub ((uniformContDiffBound_sub (h.uniformContDiffBound_directionalDeriv (by norm_num) (hA j) i) (h.uniformContDiffBound_directionalDeriv (by norm_num) (hA i) j)).add
      (h.uniformContDiffBound_of_succ (uniformContDiffBound_sub (UniformContDiffBound.bilinear (ContinuousLinearMap.mul ℝ _) (hA i) (hA j))
        (UniformContDiffBound.bilinear (ContinuousLinearMap.mul ℝ _) (hA j) (hA i)))))
      (UniformContDiffBound.sum Finset.univ h.eventually_isOpen fun a _ => h.uniformContDiffBound_of_succ (uniformContDiffBound_smul (h.uniformContDiffBound_structureCoeff i j a) (hA a)))

theorem uniformFrameBounds_of_frameBoundedOn [Fact UniformContDiffBoundComp] {K : ℝ} (hK : ∀ n, (e n).IsSmoothOn (U n) ∧ FrameBoundedOn (e n) (U n) 4 K) :
    UniformFrameBounds ⊤ U e := by
  have he : UniformContDiffBound ⊤ U 2 e := ⟨K, .of_forall fun n => ⟨(hK n).1.isOpen, (hK n).1.contDiffOn,
    fun j hj y hy => ((hK n).2 y hy).2 j (by omega)⟩⟩
  have ho : ∀ᶠ n in (⊤ : Filter ι), IsOpen (U n) ∧ U n ⊆ U n :=
    .of_forall fun n => ⟨(hK n).1.isOpen, subset_rfl⟩
  have he1 : UniformContDiffBound ⊤ U 1 e := he.mono (by norm_num) ho
  have hco : UniformContDiffBound ⊤ U 1 fun n => (e n).coframe :=
    ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) ⊤ U 1 e).2.1
    (range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) (UniformCovariantJetBounds.boundedInvertibleSet K) ContinuousLinearMap.inverse
    ContinuousLinearEquiv.isOpen (UniformCovariantJetBounds.isCompact_boundedInvertibleSet K) (UniformCovariantJetBounds.boundedInvertibleSet_subset_range_coe K)
    UniformCovariantJetBounds.contDiffOn_inverse_range_coe he1
    (.of_forall fun n x hx => ⟨(e n x, (e n).coframe x),
      ⟨by simpa [norm_iteratedFDeriv_zero] using ((hK n).2 x hx).2 0 (by omega), ((hK n).2 x hx).1,
        ((hK n).1.isInvertible x hx).self_comp_inverse, ((hK n).1.isInvertible x hx).inverse_comp_self⟩, rfl⟩)
  refine ⟨.of_forall fun n => (hK n).1, he, fun i j m => ?_⟩
  have hd : UniformContDiffBound ⊤ U 1 fun n => fderiv ℝ (e n) := (UniformContDiffBound.succ_iff.1 he).2
  have hG : ∀ a b : Fin 4, UniformContDiffBound ⊤ U 1 fun n x =>
      ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single b (1 : ℝ))
        ((ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace)) (fderiv ℝ (e n) x)
          (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single a (1 : ℝ)) (e n x))) :=
    fun a b => UniformContDiffBound.continuousLinearMap_comp _ (UniformContDiffBound.bilinear _ hd (UniformContDiffBound.continuousLinearMap_comp _ he1))
  have h := UniformContDiffBound.continuousLinearMap_comp (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ)
    (UniformContDiffBound.bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) hco (uniformContDiffBound_sub (hG i j) (hG j i)))
  exact h.congr_eventuallyEqOn (.of_forall fun n x hx => by simp [UniformCovariantJetBounds.structureCoeff_eq_coframe_fderiv (hK n).1 hx])

theorem exists_norm_le_of_uniformContDiffBound_zero {f : ι → RealFourSpace → W} (h : UniformContDiffBound ⊤ U 0 f) : ∃ C, 0 ≤ C ∧ ∀ n, ∀ y ∈ U n, ‖f n y‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg _, fun n y hy => le_trans ?_ (le_abs_self C)⟩
  simpa [norm_iteratedFDeriv_zero] using (eventually_top.1 hC n).2.2 0 le_rfl y hy
end

def spinConnection (e : Frame) (f : RealFourSpace → ℝ) : Connection RepresentationSpace := fun x i => (e.connectionFormICoeff x i + quarterComplexGradient e f x i) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)

structure GeometricBoundAt (e : Frame) (f : RealFourSpace → ℝ) (y : RealFourSpace) (c : ℝ) : Prop where
  norm_quarterComplexGradient_le : ‖quarterComplexGradient e f y‖ ≤ c
  norm_connectionFormJKPart_le : ‖e.connectionFormJKPart y‖ ≤ c
  norm_quarterTwistSelfDualCurvature_le : ‖quarterTwistSelfDualCurvature e f y‖ ≤ c
  abs_contractedCurvature_le : ∀ i j, |e.contractedCurvature y i j| ≤ c
  norm_fieldStrength_seedPotential_le : ‖fieldStrength e (seedPotential e f) y‖ ≤ c
  norm_curvature_spinConnection_le : ∀ i j, ‖curvature e (spinConnection e f) y i j‖ ≤ c

theorem exists_geometricBoundAt_of_boundedOn [Fact UniformContDiffBoundComp] [Fact CurvatureOfInducedConnections] (K : ℝ) : ∃ c, 1 ≤ c ∧ ∀ (e : Frame) (U : Set RealFourSpace) (f : RealFourSpace → ℝ),
    e.IsSmoothOn U → ContDiffOn ℝ ∞ f U → FrameBoundedOn e U 4 K → IteratedFDerivBoundedOn f U 4 K → ∀ y ∈ U, GeometricBoundAt e f y c := by
  let ι := {z : Frame × Set RealFourSpace × (RealFourSpace → ℝ) // z.1.IsSmoothOn z.2.1 ∧ ContDiffOn ℝ ∞ z.2.2 z.2.1 ∧
    FrameBoundedOn z.1 z.2.1 4 K ∧ IteratedFDerivBoundedOn z.2.2 z.2.1 4 K}
  have h : UniformFrameBounds ⊤ (fun n : ι => n.1.2.1) fun n => n.1.1 := uniformFrameBounds_of_frameBoundedOn fun n => ⟨n.2.1, n.2.2.2.1⟩
  have hf : UniformContDiffBound ⊤ (fun n : ι => n.1.2.1) 2 fun n => n.1.2.2 := ⟨K, .of_forall fun n =>
    ⟨n.2.1.isOpen, n.2.2.1, fun j hj y hy => n.2.2.2.2 y hy j (by omega)⟩⟩
  obtain ⟨c1, p1, h1⟩ := exists_norm_le_of_uniformContDiffBound_zero (h.uniformContDiffBound_of_succ (h.uniformContDiffBound_quarterComplexGradient hf))
  obtain ⟨c2, p2, h2⟩ := exists_norm_le_of_uniformContDiffBound_zero h.uniformContDiffBound_connectionFormJKPart
  obtain ⟨c3, p3, h3⟩ := exists_norm_le_of_uniformContDiffBound_zero (h.uniformContDiffBound_quarterTwistSelfDualCurvature hf)
  choose c4 p4 h4 using fun i j => exists_norm_le_of_uniformContDiffBound_zero (h.uniformContDiffBound_contractedCurvature i j)
  obtain ⟨c5, p5, h5⟩ := exists_norm_le_of_uniformContDiffBound_zero (h.uniformContDiffBound_fieldStrength (A := fun n => seedPotential n.1.1 n.1.2.2)
    fun i => uniformContDiffBound_smul_const (h.uniformContDiffBound_connectionFormICoeff_add_gradient hf i) diagonalImagUnit)
  choose c6 p6 h6 using fun i j => exists_norm_le_of_uniformContDiffBound_zero (h.uniformContDiffBound_curvature (Γ := fun n => spinConnection n.1.1 n.1.2.2)
    (fun i => uniformContDiffBound_smul_const (h.uniformContDiffBound_connectionFormICoeff_add_gradient hf i) (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0))) i j)
  have hs : ∀ (c : Fin 4 → Fin 4 → ℝ), (∀ i j, 0 ≤ c i j) → ∀ i j, c i j ≤ ∑ a, ∑ b, c a b :=
    fun c p i j => (Finset.single_le_sum (f := c i) (fun b _ => p i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, c a b)
        (fun a _ => Finset.sum_nonneg fun b _ => p a b) (Finset.mem_univ i))
  have q4 := (p4 0 0).trans (hs c4 p4 0 0)
  have q6 := (p6 0 0).trans (hs c6 p6 0 0)
  refine ⟨1 + c1 + c2 + c3 + (∑ a, ∑ b, c4 a b) + c5 + ∑ a, ∑ b, c6 a b, by linarith,
    fun e U f a1 a2 a3 a4 y hy => ?_⟩
  let n : ι := ⟨(e, U, f), a1, a2, a3, a4⟩
  refine ⟨(h1 n y hy).trans (by linarith), (h2 n y hy).trans (by linarith),
    (h3 n y hy).trans (by linarith), fun i j => (h4 i j n y hy).trans ?_,
    (h5 n y hy).trans (by linarith), fun i j => (h6 i j n y hy).trans ?_⟩
  · linarith [hs c4 p4 i j]
  · linarith [hs c6 p6 i j]

end CutoffDivergenceEnergyBound
end MonopoleEquations
