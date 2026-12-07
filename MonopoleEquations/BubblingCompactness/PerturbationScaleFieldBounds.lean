import MonopoleEquations.BubblingCompactness.UnitaryExponentialCurve
import MonopoleEquations.BubblingCompactness.PerturbationScale
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationScaleBounds
open IteratedCovariantDerivProductBound

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem le_mul_pow_of_le_const {a C t : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : a ≤ C) (hC : 1 ≤ C) (ht : 1 ≤ t) :
    a ≤ (C * t) ^ n :=
  le_mul_pow_of_le_const_mul_pow hn (by nlinarith [one_le_pow₀ (n := n) ht]) le_rfl hC (by linarith)

section
variable (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (M t : ℝ) (x : RealFourSpace)
  (hM : ∀ i < k, D.jetNormSq P i x ≤ M) (hk : D.jetNormSq P k x ≤ t ^ (2 * k + 4))
  (hk1 : D.jetNormSq P (k + 1) x ≤ t ^ (2 * k + 6)) (ht : 1 ≤ t)
include hM hk hk1 ht

theorem norm_covDeriv_spinor_le_of_jetNormSq_le (J : List (Fin 4)) (hJ : 1 ≤ J.length) :
    (J.length ≤ k → ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) J D.spinor x‖ ≤ √M) ∧
    (J.length = k + 1 → ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) J D.spinor x‖ ≤ t ^ (k + 2)) ∧
    (J.length = k + 2 → ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) J D.spinor x‖ ≤ t ^ (k + 3)) := by
  obtain ⟨n, hn⟩ : ∃ n, J.length = n + 1 := ⟨J.length - 1, by omega⟩
  have h := sq_norm_covDeriv_spinor_le_jetNormSq P D J n hn x
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · exact (le_sqrt_of_sq_le h).trans (Real.sqrt_le_sqrt (hM n (by omega)))
  · have hnk : n = k := by omega
    rw [hnk] at h
    exact le_pow_of_sq_le_pow_two_mul (norm_nonneg _) (by linarith) (by rw [show 2 * (k + 2) = 2 * k + 4 by ring]; linarith)
  · have hnk : n = k + 1 := by omega
    rw [hnk] at h
    exact le_pow_of_sq_le_pow_two_mul (norm_nonneg _) (by linarith) (by rw [show 2 * (k + 3) = 2 * k + 6 by ring]; linarith)

theorem norm_covDeriv_fieldStrength_le_of_jetNormSq_le (i j : Fin 4) (I : List (Fin 4)) :
    (I.length < k → ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ≤ √M) ∧
    (I.length = k → ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ≤ t ^ (k + 2)) ∧
    (I.length = k + 1 → ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ≤ t ^ (k + 3)) := by
  have h := sq_norm_covDeriv_fieldStrength_le_jetNormSq P D i j I x
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · exact (le_sqrt_of_sq_le h).trans (Real.sqrt_le_sqrt (hM _ h1))
  · rw [h1] at h
    exact le_pow_of_sq_le_pow_two_mul (norm_nonneg _) (by linarith) (by rw [show 2 * (k + 2) = 2 * k + 4 by ring]; linarith)
  · rw [h1] at h
    exact le_pow_of_sq_le_pow_two_mul (norm_nonneg _) (by linarith) (by rw [show 2 * (k + 3) = 2 * k + 6 by ring]; linarith)

theorem norm_covDeriv_spinor_le_perturbationScale_pow (J : List (Fin 4)) (hJ : 1 ≤ J.length) (hJ2 : J.length ≤ k + 2) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) J D.spinor x‖ ≤ perturbationScale (max 1 √M) t k ^ J.length := by
  obtain ⟨h1, h2, h3⟩ := norm_covDeriv_spinor_le_of_jetNormSq_le P D k M t x hM hk hk1 ht J hJ
  have hB : 1 ≤ max 1 √M := le_max_left _ _
  rcases Nat.lt_or_ge J.length (k + 1) with hl | hl
  · exact (h1 (by omega)).trans ((le_max_right _ _).trans (le_perturbationScale_pow hB ht k _ hJ))
  rcases Nat.lt_or_ge J.length (k + 2) with hl' | hl'
  · obtain hE : J.length = k + 1 := by omega
    rw [hE]; exact (h2 hE).trans (pow_add_two_le_perturbationScale_pow_succ hB ht k)
  · obtain hE : J.length = k + 2 := by omega
    rw [hE]; exact (h3 hE).trans (pow_add_three_le_perturbationScale_pow_add_two hB ht k)

theorem fieldJetBound_of_jetNormSq_le (K C : ℝ) (hK : ‖D.spinor x‖ ≤ K) (hC1 : 1 ≤ C) (hCM : √M ≤ C) (hCK : K ≤ C) :
    D.FieldJetBound P (k + 3) x (C * t) := by
  have ht0 : 0 ≤ t := by linarith
  constructor
  · intro i j I hI
    obtain ⟨h1, h2, h3⟩ := norm_covDeriv_fieldStrength_le_of_jetNormSq_le P D k M t x hM hk hk1 ht i j I
    rcases Nat.lt_or_ge I.length k with hl | hl
    · exact le_mul_pow_of_le_const (by omega) ((h1 hl).trans hCM) hC1 ht
    rcases Nat.lt_or_ge I.length (k + 1) with hl' | hl'
    · obtain hE : I.length = k := by omega
      rw [hE]; exact le_mul_pow_of_le_const_mul_pow (by omega) (by simpa using h2 hE) hC1 hC1 ht0
    · obtain hE : I.length = k + 1 := by omega
      rw [hE]; exact le_mul_pow_of_le_const_mul_pow (by omega) (by simpa using h3 hE) hC1 hC1 ht0
  · intro J hJ
    rcases Nat.eq_zero_or_pos J.length with h0 | h0
    · rw [List.length_eq_zero_iff.1 h0]
      exact le_mul_pow_of_le_const (Nat.le_add_left 1 _) (hK.trans hCK) hC1 ht
    obtain ⟨h1, h2, h3⟩ := norm_covDeriv_spinor_le_of_jetNormSq_le P D k M t x hM hk hk1 ht J h0
    rcases Nat.lt_or_ge J.length (k + 1) with hl | hl
    · exact le_mul_pow_of_le_const (by omega) ((h1 (by omega)).trans hCM) hC1 ht
    rcases Nat.lt_or_ge J.length (k + 2) with hl' | hl'
    · obtain hE : J.length = k + 1 := by omega
      rw [hE]; exact le_mul_pow_of_le_const_mul_pow (by omega) (by simpa using h2 hE) hC1 hC1 ht0
    · obtain hE : J.length = k + 2 := by omega
      rw [hE]; exact le_mul_pow_of_le_const_mul_pow (by omega) (by simpa using h3 hE) hC1 hC1 ht0
end

section
variable (P : QuaternionicRepresentation r s V)

theorem contDiffOn_gaugeConnection (D : LocalConfiguration r s V) (hA : ContDiffOn ℝ ∞ D.potential D.domain) :
    ContDiffOn ℝ ∞ (P.gaugeConnection D.potential) D.domain :=
  contDiffOn_pi.2 fun i => P.infinitesimalAction.contDiff.comp_contDiffOn
    ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA)

theorem contDiffOn_nonlinearity_comp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U : Set RealFourSpace}
    {N : RealFourSpace × V → W} {Φ : RealFourSpace → V} {K : ℝ} {d : ℕ} (hN : SmoothBoundedNonlinearity N U d K) (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun y => N (y, Φ y)) U :=
  hN.contDiffOn.comp (contDiffOn_id.prodMk hΦ) fun _ hy => ⟨hy, trivial⟩

theorem exists_bound_covDeriv_nonlinearity_comp (hN : EquivariantCovariantJetChainRule) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ' : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (k : ℕ) (K : ℝ) : ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ (D : LocalConfiguration r s V) (N : RealFourSpace × V → W), D.IsSmooth → FrameBoundedOn D.frame D.domain (k + 3) K → SmoothBoundedNonlinearity N D.domain (k + 3) K →
    (∀ y ∈ D.domain, ∀ v ξ, fderiv ℝ N (y, v) (0, P.infinitesimalAction ξ v) = ρ' ξ (N (y, v))) →
    ∀ x ∈ D.domain, ‖D.spinor x‖ ≤ K → ∀ M t : ℝ, 1 ≤ t → (∀ i < k, D.jetNormSq P i x ≤ M) →
    D.jetNormSq P k x ≤ t ^ (2 * k + 4) → D.jetNormSq P (k + 1) x ≤ t ^ (2 * k + 6) →
    ∀ I : List (Fin 4), I.length ≤ k + 2 →
    ‖iteratedCovariantDerivAlong D.frame (fun y i => ρ' (D.potential y i)) I (fun y => N (y, D.spinor y)) x‖ ≤
      C0 * max 1 √M ^ (k + 2) * t ^ (I.length + 2) := by
  obtain ⟨C, hC⟩ := hN (InfinitesimalGaugeAlgebra r s) V W P.infinitesimalAction ρ' (k + 3) K
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro D N hreg hfr hNb hinf x hx hΦ M t ht hM hk hk1 I hI
  have hB : 1 ≤ max 1 √M := le_max_left _ _
  have hT := one_le_perturbationScale hB ht k
  have h := hC D.frame D.domain (fun y i => D.potential y i) D.spinor N hreg.frame_isSmoothOn hfr
    (contDiffOn_pi.2 fun i => (piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hreg.potential_contDiffOn) hreg.spinor_contDiffOn hNb hinf
    x hx hΦ (perturbationScale (max 1 √M) t k) hT I (by omega)
    (fun J hJ1 hJ2 => norm_covDeriv_spinor_le_perturbationScale_pow P D k M t x hM hk hk1 ht J hJ1 (by omega))
  have hTp : 0 ≤ perturbationScale (max 1 √M) t k ^ I.length := pow_nonneg (by linarith) _
  have h1 : perturbationScale (max 1 √M) t k ^ I.length ≤ max 1 √M ^ (k + 2) * t ^ (I.length + 2) :=
    (perturbationScale_pow_le hB ht k I.length hI).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hI)
      (pow_nonneg (by linarith) _))
  calc _ ≤ C * perturbationScale (max 1 √M) t k ^ I.length := h
    _ ≤ max C 0 * perturbationScale (max 1 √M) t k ^ I.length := mul_le_mul_of_nonneg_right (le_max_left _ _) hTp
    _ ≤ max C 0 * (max 1 √M ^ (k + 2) * t ^ (I.length + 2)) :=
        mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = _ := by ring

theorem differentiableAt_of_smoothBoundedNonlinearity {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U : Set RealFourSpace}
    (hU : IsOpen U) {N : RealFourSpace × V → W} {K : ℝ} {d : ℕ} (hN : SmoothBoundedNonlinearity N U d K) {y : RealFourSpace} (hy : y ∈ U)
    (v : V) : DifferentiableAt ℝ N (y, v) :=
  (hN.contDiffOn.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)).differentiableAt (by simp)

theorem norm_iteratedCovariantDerivAlong_curvatureResidual_le (hN : EquivariantCovariantJetChainRule) (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (k : ℕ) (K : ℝ) : ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ (D : LocalConfiguration r s V) NF ND, D.IsPerturbedSolution P τ NF ND (k + 3) K →
    ∀ x ∈ D.domain, ∀ M t : ℝ, 1 ≤ t → (∀ i < k, D.jetNormSq P i x ≤ M) →
    D.jetNormSq P k x ≤ t ^ (2 * k + 4) → D.jetNormSq P (k + 1) x ≤ t ^ (2 * k + 6) →
    ∀ a, ∀ I : List (Fin 4), I.length ≤ k + 2 →
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.curvatureResidual P τ a) x‖ ≤ C0 * max 1 √M ^ (k + 2) * t ^ (I.length + 2) := by
  obtain ⟨C0, hC0, hC⟩ := exists_bound_covDeriv_nonlinearity_comp P hN (InfinitesimalGaugeAlgebra.bracket (r := r) (s := s)) k K
  refine ⟨C0, hC0, ?_⟩
  intro D NF ND hs x hx M t ht hM hk hk1 a I hI
  have hU := hs.isSmooth.frame_isSmoothOn.isOpen
  have hinf : ∀ y ∈ D.domain, ∀ v ξ, fderiv ℝ (NF a) (y, v) (0, P.infinitesimalAction ξ v) = InfinitesimalGaugeAlgebra.bracket ξ (NF a (y, v)) :=
    fun y hy v ξ => fderiv_infinitesimalAction_of_equivariant P hP (NF a) (fun g w => InfinitesimalGaugeAlgebra.adjointAction g w) y v (differentiableAt_of_smoothBoundedNonlinearity hU (hs.curvatureNonlinearity_bounded a) hy v)
      (fun g hg => hs.curvatureNonlinearity_equivariant a y hy g hg v) ξ _ (hasDerivAt_adjointAction_expCurve ξ _)
  have h := hC D (NF a) hs.isSmooth hs.frameBoundedOn (hs.curvatureNonlinearity_bounded a) hinf x hx (hs.norm_spinor_le x hx) M t ht hM hk hk1 I hI
  rw [iteratedCovariantDerivAlong_congr hU (adjointConnection D.potential) I (fun y hy => hs.curvatureResidual_eq a y hy) hx]
  exact h
end

end PerturbationScaleBounds
end MonopoleEquations
