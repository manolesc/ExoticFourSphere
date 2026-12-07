import MonopoleEquations.BubblingCompactness.PerturbationScaleFieldBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationScaleBounds
open IteratedCovariantDerivProductBound

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

def negAdjointSymbol (i : Fin 4) : V →L[ℝ] V := -P.adjointSymbol i
def negAdjointSymbolCompQuaternionMul (i : Fin 4) : ℍ →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ V V V (-P.adjointSymbol i)).comp P.quaternionMul

theorem chiralSecondOrderResidual_eqOn_sum (D : LocalConfiguration r s V) (ND : RealFourSpace × V → V) (hU : IsOpen D.domain)
    (heq : ∀ y ∈ D.domain, P.chiralOperator D.frame D.potential D.spinor y = ND (y, D.spinor y)) :
    EqOn (D.chiralSecondOrderResidual P) (fun y => ∑ i, (negAdjointSymbol P i (covariantDerivAlong D.frame (P.gaugeConnection D.potential) i (fun z => ND (z, D.spinor z)) y) +
      negAdjointSymbolCompQuaternionMul P i (D.frame.antiSelfDualConnectionForm y i) (ND (y, D.spinor y)))) D.domain := by
  intro y hy
  have hci : ∀ i, covariantDerivAlong D.frame (P.negativeSpinorConnection D.frame D.potential) i (P.chiralOperator D.frame D.potential D.spinor) y =
      covariantDerivAlong D.frame (P.negativeSpinorConnection D.frame D.potential) i (fun z => ND (z, D.spinor z)) y :=
    fun i => covariantDerivAlong_congr_of_eqOn hU _ i heq hy
  simp only [LocalConfiguration.chiralSecondOrderResidual, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, Pi.neg_apply, hci]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, QuaternionicRepresentation.gaugeConnection, negAdjointSymbol, negAdjointSymbolCompQuaternionMul, ContinuousLinearMap.add_apply, map_add,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply]
  abel

theorem frameBoundedOn_one_of_one_le {e : Frame} {U : Set RealFourSpace} {d : ℕ} {K : ℝ} (h : FrameBoundedOn e U d K) (hd : 1 ≤ d) :
    FrameBoundedOn e U 1 K := fun y hy => ⟨(h y hy).1, fun j hj => (h y hy).2 j (by omega)⟩

theorem norm_iteratedCovariantDerivAlong_chiralSecondOrderResidual_le (hN : EquivariantCovariantJetChainRule) (hUB : UniformContDiffBoundClosure) (hR : RepresentationBracketIdentities) (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ)
    (k : ℕ) (K M : ℝ) : ∃ Cz : ℝ, ∀ (D : LocalConfiguration r s V) NF ND, D.IsPerturbedSolution P τ NF ND (k + 3) K →
    ∀ x ∈ D.domain, ∀ t : ℝ, 1 ≤ t → (∀ i < k, D.jetNormSq P i x ≤ M) →
    D.jetNormSq P k x ≤ t ^ (2 * k + 4) → D.jetNormSq P (k + 1) x ≤ t ^ (2 * k + 6) →
    ∀ I : List (Fin 4), I.length ≤ k + 1 →
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I (D.chiralSecondOrderResidual P) x‖ ≤ Cz * t ^ (I.length + 3) := by
  obtain ⟨C0, hC0, hC⟩ := exists_bound_covDeriv_nonlinearity_comp P hN P.infinitesimalAction k K
  obtain ⟨Cf, hCf⟩ := exists_bound_iteratedCovariantDeriv_frameData hUB (k + 2) K
  set B0 := max 1 √M
  set Cp := max Cf (C0 * B0 ^ (k + 2))
  have hB0 : 0 ≤ B0 ^ (k + 2) := pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have hCp0 : 0 ≤ Cp := (mul_nonneg hC0 hB0).trans (le_max_right _ _)
  refine ⟨∑ i : Fin 4, (‖negAdjointSymbol P i‖ * (C0 * B0 ^ (k + 2)) + 2 ^ (k + 1) * ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2), ?_⟩
  intro D NF ND hs x hx t ht hM hk hk1 I hI
  have hU := hs.isSmooth.frame_isSmoothOn.isOpen
  have he := hs.isSmooth.frame_isSmoothOn
  have hLF := hR r s V P hP
  have rq : ∀ ξ a w, P.infinitesimalAction ξ (P.quaternionMul a w) = P.quaternionMul a (P.infinitesimalAction ξ w) := fun ξ a w => by
    have := DFunLike.congr_fun (hLF.infinitesimalAction_commute_quaternionMul ξ a) w
    simpa using this
  have hinf : ∀ y ∈ D.domain, ∀ v ξ, fderiv ℝ ND (y, v) (0, P.infinitesimalAction ξ v) = P.infinitesimalAction ξ (ND (y, v)) :=
    fun y hy v ξ => fderiv_infinitesimalAction_of_equivariant P hP ND (fun g w => P.groupAction g w) y v (differentiableAt_of_smoothBoundedNonlinearity hU hs.spinorNonlinearity_bounded hy v)
      (fun g hg => hs.spinorNonlinearity_equivariant y hy g hg v) ξ _ (hasDerivAt_groupAction_expCurve P hP ξ _)
  set Ψ : RealFourSpace → V := fun y => ND (y, D.spinor y) with hΨdef
  have hΨ : ContDiffOn ℝ ∞ Ψ D.domain := contDiffOn_nonlinearity_comp hs.spinorNonlinearity_bounded hs.isSmooth.spinor_contDiffOn
  have hc0 := contDiffOn_gaugeConnection P D hs.isSmooth.potential_contDiffOn
  have chainΨ : ∀ J : List (Fin 4), J.length ≤ k + 2 →
      ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) J Ψ x‖ ≤ C0 * B0 ^ (k + 2) * t ^ (J.length + 2) :=
    hC D ND hs.isSmooth hs.frameBoundedOn hs.spinorNonlinearity_bounded hinf x hx (hs.norm_spinor_le x hx) M t ht hM hk hk1
  have hsp : ∀ j, ContDiffOn ℝ ∞ (fun y => D.frame.antiSelfDualConnectionForm y j) D.domain :=
    contDiffOn_antiSelfDualConnectionForm hUB he (frameBoundedOn_one_of_one_le hs.frameBoundedOn (by omega))
  have hz : ∀ i, ContDiffOn ℝ ∞ (fun y => negAdjointSymbol P i (covariantDerivAlong D.frame (P.gaugeConnection D.potential) i Ψ y) +
      negAdjointSymbolCompQuaternionMul P i (D.frame.antiSelfDualConnectionForm y i) (Ψ y)) D.domain := fun i =>
    ((negAdjointSymbol P i).contDiff.comp_contDiffOn (contDiffOn_covariantDerivAlong he hc0 i hΨ)).add
      (contDiffOn_bilinear_apply (negAdjointSymbolCompQuaternionMul P i) (hsp i) hΨ)
  have hL : ∀ i y j w, P.gaugeConnection D.potential y j (negAdjointSymbol P i w) = negAdjointSymbol P i (P.gaugeConnection D.potential y j w) := by
    intro i y j w; simp [QuaternionicRepresentation.gaugeConnection, negAdjointSymbol, QuaternionicRepresentation.adjointSymbol, rq]
  have hB : ∀ i y j (h : ℍ) v, P.gaugeConnection D.potential y j (negAdjointSymbolCompQuaternionMul P i h v) =
      negAdjointSymbolCompQuaternionMul P i ((0 : Connection ℍ) y j h) v + negAdjointSymbolCompQuaternionMul P i h (P.gaugeConnection D.potential y j v) := by
    intro i y j h v; simp [QuaternionicRepresentation.gaugeConnection, negAdjointSymbolCompQuaternionMul, QuaternionicRepresentation.adjointSymbol, rq]
  have ht0 : 0 ≤ t := by linarith
  have hmain : ∀ i, ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I (fun y => negAdjointSymbol P i (covariantDerivAlong D.frame (P.gaugeConnection D.potential) i Ψ y) +
      negAdjointSymbolCompQuaternionMul P i (D.frame.antiSelfDualConnectionForm y i) (Ψ y)) x‖ ≤
      (‖negAdjointSymbol P i‖ * (C0 * B0 ^ (k + 2)) + 2 ^ (k + 1) * ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2) * t ^ (I.length + 3) := by
    intro i
    rw [iteratedCovariantDerivAlong_add (f := fun y => negAdjointSymbol P i (covariantDerivAlong D.frame (P.gaugeConnection D.potential) i Ψ y))
      (g := fun y => negAdjointSymbolCompQuaternionMul P i (D.frame.antiSelfDualConnectionForm y i) (Ψ y)) he hc0 I
      ((negAdjointSymbol P i).contDiff.comp_contDiffOn (contDiffOn_covariantDerivAlong he hc0 i hΨ))
      (contDiffOn_bilinear_apply (negAdjointSymbolCompQuaternionMul P i) (hsp i) hΨ) hx]
    dsimp only
    rw [iteratedCovariantDerivAlong_clm_comp_eqOn he hc0 (negAdjointSymbol P i) (hL i) I (contDiffOn_covariantDerivAlong he hc0 i hΨ) hx, ← iteratedCovariantDerivAlong_append_singleton]
    have h1 : ‖negAdjointSymbol P i (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (I ++ [i]) Ψ x)‖ ≤
        ‖negAdjointSymbol P i‖ * (C0 * B0 ^ (k + 2) * t ^ (I.length + 3)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have := chainΨ (I ++ [i]) (by simp; omega)
      simpa [show I.length + 1 + 2 = I.length + 3 by omega] using this
    have h2 := norm_iteratedCovariantDerivAlong_bilinear_le he (Γ₁ := (0 : Connection ℍ)) contDiffOn_const hc0 hc0 (negAdjointSymbolCompQuaternionMul P i) (hB i) hx Cp t
      I.length (fun y => D.frame.antiSelfDualConnectionForm y i) Ψ 0 2 (hsp i) hΨ
      (fun J hJ => ((hCf D.frame D.domain he hs.frameBoundedOn x hx J (by omega)).2 i).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right hCp0 (one_le_pow₀ ht))))
      (fun J hJ => (chainΨ J (by omega)).trans (by
        rw [show 2 + J.length = J.length + 2 by omega]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 _))) I rfl
    have h3 : (2 : ℝ) ^ I.length * ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2 * t ^ (0 + 2 + I.length) ≤
        2 ^ (k + 1) * ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2 * t ^ (I.length + 3) := by
      have a1 : (2 : ℝ) ^ I.length ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hI
      have a2 : t ^ (0 + 2 + I.length) ≤ t ^ (I.length + 3) := pow_le_pow_right₀ ht (by omega)
      have a3 : 0 ≤ ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2 := by positivity
      have a4 : 0 ≤ t ^ (0 + 2 + I.length) := pow_nonneg ht0 _
      calc (2 : ℝ) ^ I.length * ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2 * t ^ (0 + 2 + I.length)
          = 2 ^ I.length * (‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2) * t ^ (0 + 2 + I.length) := by ring
        _ ≤ 2 ^ (k + 1) * (‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2) * t ^ (I.length + 3) := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ ‖negAdjointSymbol P i‖ * (C0 * B0 ^ (k + 2) * t ^ (I.length + 3)) +
          2 ^ (k + 1) * ‖negAdjointSymbolCompQuaternionMul P i‖ * Cp ^ 2 * t ^ (I.length + 3) := add_le_add h1 (h2.trans h3)
      _ = _ := by ring
  rw [iteratedCovariantDerivAlong_congr hU (P.gaugeConnection D.potential) I (chiralSecondOrderResidual_eqOn_sum P D ND hU hs.chiralOperator_eq) hx,
    iteratedCovariantDerivAlong_sum_eqOn he hc0 I Finset.univ _ (fun i _ => hz i) hx, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hmain i)

end PerturbationScaleBounds
end MonopoleEquations
