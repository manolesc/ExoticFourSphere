import MonopoleEquations.BubblingCompactness.ChartTargetOverlaps
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

section
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ}

def IsDiagonalOnCovariantJets (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W)
    (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W) : Prop :=
  ∀ (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (ψ : RealFourSpace → PiLp 2 fun _ : Fin n => W), e.IsSmoothOn U →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ ψ U → ∀ x ∈ U,
      (∀ I b, iteratedCovariantDerivAlong e (associatedConnection ρN A) I ψ x b = iteratedCovariantDerivAlong e (associatedConnection ρ A) I (fun y => ψ y b) x) ∧
      ∀ k, iteratedCovariantDerivNormSq e (associatedConnection ρN A) k ψ x = ∑ b, iteratedCovariantDerivNormSq e (associatedConnection ρ A) k (fun y => ψ y b) x

variable {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}
  {ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W}
  {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {ψ : RealFourSpace → PiLp 2 fun _ : Fin n => W}

theorem norm_iteratedCovariantDerivAlong_component_le (hD : IsDiagonalOnCovariantJets ρ ρN) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {x : RealFourSpace} (hx : x ∈ U) (I : List (Fin 4)) (b : Fin n) :
    ‖iteratedCovariantDerivAlong e (associatedConnection ρ A) I (fun y => ψ y b) x‖ ≤ ‖iteratedCovariantDerivAlong e (associatedConnection ρN A) I ψ x‖ := by
  rw [← (hD e U A ψ he hA hψ x hx).1 I b]; exact PiLp.norm_apply_le _ _

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem iteratedCovariantDerivNormSq_succ_le_fieldSpinorJetNormSq (k : ℕ) (x : RealFourSpace) : iteratedCovariantDerivNormSq e (associatedConnection ρN A) (k + 1) ψ x ≤ fieldSpinorJetNormSq ρN e A ψ k x := by
  unfold fieldSpinorJetNormSq
  have : 0 ≤ ∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y a b) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  linarith

theorem sq_norm_iteratedCovariantDerivAlong_le_fieldSpinorJetNormSq (hD : IsDiagonalOnCovariantJets ρ ρN) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {x : RealFourSpace} (hx : x ∈ U) (I : List (Fin 4)) (hI : I ≠ []) (b : Fin n) :
    ‖iteratedCovariantDerivAlong e (associatedConnection ρ A) I (fun y => ψ y b) x‖ ^ 2 ≤ fieldSpinorJetNormSq ρN e A ψ (I.length - 1) x := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedCovariantDerivAlong_component_le hD he hA hψ hx I b) 2
  have h2 := sq_norm_iteratedCovariantDerivAlong_le e (associatedConnection ρN A) ψ I x
  have h3 : I.length - 1 + 1 = I.length := Nat.sub_add_cancel (List.length_pos_iff.2 hI)
  have h4 := iteratedCovariantDerivNormSq_succ_le_fieldSpinorJetNormSq (e := e) (A := A) (ψ := ψ) (ρN := ρN) (I.length - 1) x
  rw [h3] at h4
  linarith

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

def spinorInclusion (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (ContinuousLinearMap.id ℝ V) 0

theorem spinorInclusion_apply (v : V) : spinorInclusion r s V v = orthogonalSumMk v 0 := rfl

theorem fst_spinorInclusion (v : V) : orthogonalSumFst _ _ (spinorInclusion r s V v) = v := rfl

theorem norm_spinorInclusion (v : V) : ‖spinorInclusion r s V v‖ = ‖v‖ := by
  rw [spinorInclusion_apply, orthogonalSumMk, WithLp.prod_norm_eq_of_L2]; simp

theorem infinitesimalActionDomain_spinorInclusion (ξ : InfinitesimalGaugeAlgebra r s) (v : V) : P.infinitesimalActionDomain ξ (spinorInclusion r s V v) = spinorInclusion r s V (P.infinitesimalAction ξ v) := by
  simp [QuaternionicRepresentation.infinitesimalActionDomain, spinorInclusion, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]

variable {n : ℕ} {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V}
  {ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V}
  {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ψ : RealFourSpace → PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V}

theorem iteratedCovariantDerivNormSq_orthogonalSumMk_spinor (hLp : ∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ) (k : ℕ) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e (associatedConnection Lp A) k (fun y => orthogonalSumMk (Φ y) 0) x = iteratedCovariantDerivNormSq e (P.gaugeConnection A) k Φ x :=
  iteratedCovariantDerivNormSq_clm_apply_of_norm_eq (spinorInclusion r s V) (orthogonalSumFst _ _) fst_spinorInclusion norm_spinorInclusion e (P.gaugeConnection A) (associatedConnection Lp A)
    (fun x i v => by simp only [associatedConnection, hLp, infinitesimalActionDomain_spinorInclusion]; rfl) Φ k x

theorem jetNormSq_le_fieldSpinorJetNormSq (hLp : ∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ) (hD : IsDiagonalOnCovariantJets Lp ρN) (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) (hψ : ContDiffOn ℝ ∞ ψ U) {x : RealFourSpace} (hx : x ∈ U) (b0 : Fin n)
    (hb0 : (fun y => ψ y b0) = fun y => orthogonalSumMk (Φ y) 0) (U' : Set RealFourSpace) (k : ℕ) :
    (LocalConfiguration.mk U' e A Φ).jetNormSq P k x ≤ fieldSpinorJetNormSq ρN e A ψ k x := by
  unfold LocalConfiguration.jetNormSq fieldSpinorJetNormSq
  have hF : ∀ i j, (LocalConfiguration.mk U' e A Φ).fieldStrengthComponent i j = fun y => fieldStrength e A y i j := fun i j => rfl
  simp only [hF]
  have h1 : iteratedCovariantDerivNormSq e (P.gaugeConnection A) (k + 1) Φ x ≤ iteratedCovariantDerivNormSq e (associatedConnection ρN A) (k + 1) ψ x := by
    rw [← iteratedCovariantDerivNormSq_orthogonalSumMk_spinor hLp, ← hb0, (hD e U A ψ he hA hψ x hx).2 (k + 1)]
    exact Finset.single_le_sum (f := fun b => iteratedCovariantDerivNormSq e (associatedConnection Lp A) (k + 1) (fun y => ψ y b) x)
      (fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ b0)
  linarith

end

end LocalConfigurationLimit
end MonopoleEquations
