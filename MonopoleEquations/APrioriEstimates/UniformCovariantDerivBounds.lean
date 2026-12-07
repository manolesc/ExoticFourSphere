import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.UniformFrameBounds

theorem isPinnedSolution_congr {D : LocalConfiguration 2 2 RepresentationSpace} {n : RepresentationSpace → RankTwoGaugeAlgebra} {f ρ lam ρ' lam' : RealFourSpace → ℝ}
    (h : D.IsPinnedSolution n f ρ lam) (hρ : ∀ x ∈ D.domain, ρ' x = ρ x) (hl : ∀ x ∈ D.domain, lam' x = lam x)
    (sρ : ContDiffOn ℝ ∞ ρ' D.domain) (sl : ContDiffOn ℝ ∞ lam' D.domain) : D.IsPinnedSolution n f ρ' lam' where
  isSmooth := h.isSmooth
  contDiffOn_f := h.contDiffOn_f
  contDiffOn_rho := sρ
  contDiffOn_lam := sl
  curvatureResidual_eq a x hx := by rw [h.curvatureResidual_eq a x hx]; simp only [curvatureEquationRhs, hρ x hx, hl x hx]
  chiralOperator_eq x hx := by rw [h.chiralOperator_eq x hx]; simp only [chiralEquationRhs, hρ x hx]

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K)
    (hk : k' ≤ k) (hK : K ≤ K') : FrameBoundedOn e S k' K' := fun x hx =>
  ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j (hj.trans hk)).trans hK⟩

theorem iteratedFDerivBoundedOn_mono {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn u S k K)
    (hk : k' ≤ k) (hK : K ≤ K') : IteratedFDerivBoundedOn u S k' K' := fun x hx j hj =>
  (h x hx j (hj.trans hk)).trans hK

theorem iteratedFDerivBoundedOn_const_one {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (hK : 1 ≤ K) : IteratedFDerivBoundedOn (fun _ => (1 : ℝ)) S k K := by
  intro x _ j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa [norm_iteratedFDeriv_zero] using hK
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp; linarith

theorem norm_le_four_mul_of_forall_norm_apply_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : CotangentTensor W) {B : ℝ}
    (h : ∀ i, ‖v i‖ ≤ B) : ‖v‖ ≤ 4 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 4, B ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ ≤ (4 * B) ^ 2 := by simp; nlinarith

theorem norm_apply_le_norm {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : CotangentTensor W) (i : Fin 4) :
    ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

theorem norm_covariantDeriv_zero_le {e : Frame} {f : RealFourSpace → ℝ} {x : RealFourSpace} {K : ℝ} (he : ‖e x‖ ≤ K)
    (hf : ‖iteratedFDeriv ℝ 1 f x‖ ≤ K) : ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ 4 * (K * K) := by
  apply norm_le_four_mul_of_forall_norm_apply_le
  intro i
  have hK : 0 ≤ K := (norm_nonneg _).trans he
  rw [norm_iteratedFDeriv_one] at hf
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, PiLp.toLp_apply, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, add_zero]
  calc ‖fderiv ℝ f x (e x (EuclideanSpace.single i 1))‖
      ≤ ‖fderiv ℝ f x‖ * ‖e x (EuclideanSpace.single i 1)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * (‖e x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖) :=
        mul_le_mul hf (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hK
    _ ≤ K * K := by rw [EuclideanSpace.norm_single, norm_one, mul_one]; exact mul_le_mul_of_nonneg_left he hK

theorem twistedCovariantDeriv_eq_add_smul (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) (i : Fin 4) :
    twistedCovariantDeriv e f A Ψ x i = covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Ψ x + (e.connectionFormICoeff x i + quarterComplexGradient e f x i) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (Ψ x) := by
  simp only [twistedCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.twistedConnection, QuaternionicRepresentation.gaugeConnection, PiLp.toLp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply]
  abel

theorem norm_twistedCovariantDeriv_le (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) {b s th q : ℝ}
    (hb : ∀ i, ‖covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Ψ x‖ ≤ b) (hs : ‖e.connectionFormICoeff x‖ ≤ s) (hth : ‖quarterComplexGradient e f x‖ ≤ th)
    (hq : ‖Ψ x‖ ≤ q) : ‖twistedCovariantDeriv e f A Ψ x‖ ≤ 4 * (b + (s + th) * ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)‖ * q) := by
  apply norm_le_four_mul_of_forall_norm_apply_le
  intro i
  rw [twistedCovariantDeriv_eq_add_smul]
  have h1 : ‖e.connectionFormICoeff x i‖ ≤ s := (norm_apply_le_norm (W := ℝ) (e.connectionFormICoeff x) i).trans hs
  have h2 : ‖quarterComplexGradient e f x i‖ ≤ th := (norm_apply_le_norm (W := ℝ) (quarterComplexGradient e f x) i).trans hth
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have ht0 : 0 ≤ th := (norm_nonneg _).trans hth
  refine (norm_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [norm_smul]
  calc ‖e.connectionFormICoeff x i + quarterComplexGradient e f x i‖ * ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (Ψ x)‖
      ≤ (s + th) * (‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)‖ * q) := by
        apply mul_le_mul ((norm_add_le _ _).trans (add_le_add h1 h2))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
    _ = (s + th) * ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)‖ * q := by ring

end MonopoleEquations.UniformFrameBounds
