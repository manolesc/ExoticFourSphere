import MonopoleEquations.NeckSplicingLimits.RescaledCoordinatePotential
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
namespace ScaledFrameOperators

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem covariantDerivAlong_congr_of_eventuallyEq {e : Frame} {Γ : Connection W} (i : Fin 4) {v w : RealFourSpace → W} {y : RealFourSpace}
    (h : v =ᶠ[𝓝 y] w) : covariantDerivAlong e Γ i v y = covariantDerivAlong e Γ i w y := by
  unfold covariantDerivAlong Frame.directionalDeriv; rw [h.fderiv_eq, h.eq_of_nhds]

theorem contDiffOn_covariantDerivAlong {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (covariantDerivAlong e Γ i u) U :=
  ((hu.fderiv_of_isOpen he.isOpen (m := ∞) (by simp)).clm_apply
    (he.contDiffOn.clm_apply contDiffOn_const)).add ((contDiffOn_pi.1 hΓ i).clm_apply hu)

theorem contDiffOn_iteratedCovariantDerivAlong {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => contDiffOn_covariantDerivAlong he hΓ (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I) i

theorem iteratedCovariantDerivAlong_map_of_isParallel (hPA : ParallelMapProperties) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')} {v : RealFourSpace → W} (hU : IsOpen U) (hpar : IsParallel e U Γ Γ' κ)
    (hv : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I v) U) :
    ∀ I, ∀ y ∈ U, iteratedCovariantDerivAlong e Γ' I (fun x => κ x (v x)) y = κ y (iteratedCovariantDerivAlong e Γ I v y)
  | [] => fun _ _ => rfl
  | i :: I => fun y hy => by
      show covariantDerivAlong e Γ' i (iteratedCovariantDerivAlong e Γ' I (fun x => κ x (v x))) y = κ y (covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I v) y)
      rw [covariantDerivAlong_congr_of_eventuallyEq i (Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (fun x hx => iteratedCovariantDerivAlong_map_of_isParallel hPA hU hpar hv I x hx))]
      exact hPA.covariantDerivAlong_map_eq hU hpar y hy (((hv I).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) i

theorem iteratedCovariantDerivNormSq_map_of_isParallel (hPA : ParallelMapProperties) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')} {v : RealFourSpace → W} (hU : IsOpen U) (hpar : IsParallel e U Γ Γ' κ)
    (hv : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I v) U) (hn : ∀ y ∈ U, ∀ w, ‖κ y w‖ = ‖w‖) (m : ℕ) (y : RealFourSpace)
    (hy : y ∈ U) : iteratedCovariantDerivNormSq e Γ' m (fun x => κ x (v x)) y = iteratedCovariantDerivNormSq e Γ m v y := by
  unfold iteratedCovariantDerivNormSq
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [iteratedCovariantDerivAlong_map_of_isParallel hPA hU hpar hv _ y hy, hn y hy]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem iteratedCovariantDerivNormSq_rescaled_eq_pow_mul [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] [Fact DeformationOperatorCovariant] [Fact FiberActionProperties] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact ParallelMapProperties]
    [Fact LocalIsometryNaturality] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    {e : Frame} {U O : Set RealFourSpace} {A : GaugePotential r s} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hez : (e z).IsInvertible) (hlam : 0 < lam)
    (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) (hO : IsOpen O) (hm : MapsTo (rescalingMap e z lam pq) O U)
    (hg : IsSmoothUnitaryOn g O) (u : RealFourSpace → DeformationDomainFiber r s V) (hu : ContDiffOn ℝ ∞ u U) (m : ℕ) (y : RealFourSpace) (hy : y ∈ O) :
    iteratedCovariantDerivNormSq (rescaledFrame e z lam pq) (P.domainFiberConnection (rescaledFrame e z lam pq) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq))) m
      (fun x => P.domainFiberAction ((pq.1, pq.2, g x) : SpinGaugeMonoid r s) (u (rescalingMap e z lam pq x))) y =
      lam ^ (2 * m) * iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) m u (rescalingMap e z lam pq y) := by
  have hT := isTransition_rescaledFrame he hez hlam hp hq hO hm hg
  have hlA : ContDiffOn ℝ ∞ (lam • A) U := hA.const_smul lam
  have hW := (Fact.out : DeformationOperatorCovariant) r s V P τ hP (rescaledFrame e z lam pq) (scaledFrame lam e) O U (rescalingMap e z lam pq)
    (fun y => (pq.1, pq.2, g y)) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq)) (lam • A) hT hlA
    (fun x _ => by rw [gaugeTransform_rescaledPotential_eq_transitionPotential])
  have hpar := hW.1
  have hWD := (Fact.out : DeformationOperatorIsCovariantFirstOrder) r s V P τ hP
  have hsmL : ContDiffOn ℝ ∞ (P.domainFiberConnection (scaledFrame lam e) (lam • A)) U :=
    (((hWD.2.2.2 (scaledFrame lam e) U (lam • A)).1 (scaledFrame_isSmoothOn hlam.ne' he) hlA).2.1).contDiffOn
  have hsm : ContDiffOn ℝ ∞ (P.domainFiberConnection e A) U := (((hWD.2.2.2 e U A).1 he hA).2.1).contDiffOn
  have hpl := ((Fact.out : LocalIsometryNaturality).isMetricOn_pullback (Γ' := P.domainFiberConnection (scaledFrame lam e) (lam • A)) hT.isLocalIsometry).1 hsmL
  have hvs : ContDiffOn ℝ ∞ (fun x => u (rescalingMap e z lam pq x)) O :=
    hu.comp (contDiff_rescalingMap e z lam pq).contDiffOn hm
  have hv := contDiffOn_iteratedCovariantDerivAlong (rescaledFrame_isSmoothOn he hez hlam hp hq hO hm) hpl hvs
  have hn : ∀ y ∈ O, ∀ w, ‖P.domainFiberAction ((pq.1, pq.2, g y) : SpinGaugeMonoid r s) w‖ = ‖w‖ := by
    intro y hy w
    have h := (((Fact.out : FiberActionProperties) r s V P τ hP).2.2.2.2.2.2.2.2 _ (mk_mem_unitary_spinGaugeMonoid hp hq (hg.mem_unitary y hy))).1 w w
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]
  rw [iteratedCovariantDerivNormSq_map_of_isParallel (Fact.out : ParallelMapProperties) hO hpar hv hn m y hy]
  have hΓeq : (P.domainFiberConnection (scaledFrame lam e) (lam • A)).pullback (rescalingMap e z lam pq)
      (SpinGaugeMonoid.frameChange fun y => ((pq.1, pq.2, g y) : SpinGaugeMonoid r s)) = fun y i =>
        lam • (P.domainFiberConnection e A).pullback (fun y => z + lam • frameLeftRightMulConj e z pq y) (fun _ => constantFrameChange pq) y i := by
    funext x i
    show ∑ j, constantFrameChange pq (EuclideanSpace.single i 1) j • P.domainFiberConnection (scaledFrame lam e) (lam • A) (rescalingMap e z lam pq x) j =
      lam • ∑ j, constantFrameChange pq (EuclideanSpace.single i 1) j • P.domainFiberConnection e A (rescalingMap e z lam pq x) j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [domainFiberConnection_scaledFrame_smul hlam.ne', smul_comm]
  rw [hΓeq]
  have hB := (Fact.out : CovariantJetBlowUpScaling) (DeformationDomainFiber r s V) e U (P.domainFiberConnection e A) u z lam (frameLeftRightMulConj e z pq) (constantFrameChange pq) he hsm hu
    hlam (frameLeftRightMulConj_isInvertible hez hp hq) (leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one hp hq).1
  exact (hB.2 y (hm hy)).2.1 m

end ScaledFrameOperators
end MonopoleEquations
