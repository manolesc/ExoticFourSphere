import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.APrioriEstimates.RescaledEnergyEstimate
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    0 ≤ iteratedCovariantDerivNormSq e Γ k u x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_le_iteratedCovariantDerivNormSq (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have hI : List.ofFn I.get = I := List.ofFn_get I
  calc ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 = ‖iteratedCovariantDerivAlong e Γ (List.ofFn I.get) u x‖ ^ 2 := by rw [hI]
    _ ≤ _ := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sq_norm_covariantDeriv_curvature_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (a b : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent a b) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (sq_norm_le_iteratedCovariantDerivNormSq _ _ _ I x).trans ?_
  unfold LocalConfiguration.jetNormSq
  refine le_add_of_le_of_nonneg ?_ (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a' => ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent a' j) x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun j => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent a j) x)
    (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ b)

theorem sq_norm_covariantDeriv_spinor_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (sq_norm_le_iteratedCovariantDerivNormSq _ _ _ (i :: I) x).trans ?_
  unfold LocalConfiguration.jetNormSq
  rw [List.length_cons]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem fieldJetBound_of_jetNormSq_le {P : QuaternionicRepresentation r s V} {D : LocalConfiguration r s V} {d : ℕ} {x : RealFourSpace} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : ‖D.spinor x‖ ≤ T) (h : ∀ n, n + 2 ≤ d → D.jetNormSq P n x ≤ T ^ (2 * n + 4)) : D.FieldJetBound P d x T := by
  refine ⟨fun a b I hI => ?_, fun I hI => ?_⟩
  · have h1 := sq_norm_covariantDeriv_curvature_le_jetNormSq P D a b I x
    have h2 := h I.length (by omega)
    have h3 : ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent a b) x‖ ^ 2 ≤ (T ^ (I.length + 2)) ^ 2 := by
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hT _)).1 h3
  · rcases I with _ | ⟨i, I⟩
    · simpa [iteratedCovariantDerivAlong] using hΦ
    · have h1 := sq_norm_covariantDeriv_spinor_le_jetNormSq P D i I x
      have h2 := h I.length (by simp at hI; omega)
      have h3 : ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ (T ^ ((i :: I).length + 1)) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ _ := h2
          _ = _ := by simp only [List.length_cons]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hT _)).1 h3

theorem frameBound_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e S' k' K := fun y hy =>
  ⟨(h y (hS hy)).1, fun i hi => (h y (hS hy)).2 i (hi.trans hk)⟩

theorem differentialInequality_restrict {C : ℕ → ℝ → ℝ → ℝ} {N N' : ℕ} {e : Frame} {S S' : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ}
    (h : JetDensityInequalitiesOfLowerJets C N e S j) (hS : S' ⊆ S) (ho : IsOpen S') (hN : N' ≤ N) : JetDensityInequalitiesOfLowerJets C N' e S' j where
  frame_isSmoothOn := ⟨ho, h.frame_isSmoothOn.contDiffOn.mono hS, fun x hx => h.frame_isSmoothOn.isInvertible x (hS hx)⟩
  contDiffOn k := (h.contDiffOn k).mono hS
  nonneg k x hx := h.nonneg k x (hS hx)
  frameGradientSq_le k hk x hx := h.frameGradientSq_le k (hk.trans hN) x (hS hx)
  frameSumSecondDeriv_ge k hk ε hε M x hx t ht hi hj := h.frameSumSecondDeriv_ge k (hk.trans hN) ε hε M x (hS hx) t ht hi hj

end RescaledRegularity
open RescaledRegularity

theorem smoothRegularity [Fact EquivariantCovariantJetChainRule] [Fact UniformContDiffBoundClosure] [Fact BasicFieldWeights] [Fact TwoFormDecomposition] [Fact CovariantDerivCommutatorIdentities]
    [Fact IntegralCutoffFrameSecondDerivBound] [Fact PerturbedEpsilonRegularity] [Fact PerturbedJetDensityInequalities] [Fact HigherJetInteriorBound] : SmallAntiSelfDualEnergyRegularity := by
  intro r s V _ _ _ P τ hP
  obtain ⟨ε₀, hε₀, h0⟩ := exists_jetNormSq_le_of_small_energy Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out hP τ
  refine ⟨ε₀, hε₀, fun K₃ ρ₀ hρ₀ => ⟨ρ₀ / 4, by positivity, by linarith, fun k K => ?_⟩⟩
  obtain ⟨M, hM⟩ := h0 K₃ ρ₀ hρ₀
  obtain ⟨C, hC⟩ := (Fact.out : PerturbedJetDensityInequalities) r s V P τ hP K
  have hρ : 0 < min 1 (ρ₀ / 4) := by positivity
  choose B hB using fun i => (Fact.out : HigherJetInteriorBound).2 K M _ C i hρ (min_le_left _ _)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 + |K| + ∑ i ∈ Finset.range (k + 1), |B i| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht1 : 1 ≤ t := by have := abs_nonneg K; linarith
  refine ⟨t, fun D NF ND x hU h3 hS _ hΦ hE y hy => ?_⟩
  have hj := hM D NF ND x hU (isPerturbedSolution_restrict h3 h3.isSmooth.frame_isSmoothOn.isOpen subset_rfl (by norm_num)) hΦ hE
  have hBW := hC D NF ND k hS
  have hsub : ball y (min 1 (ρ₀ / 4)) ⊆ ball x (ρ₀ / 2) :=
    ball_subset_ball' (by have := mem_ball.1 hy; have := min_le_right 1 (ρ₀ / 4); linarith)
  have hsub' : ball x (ρ₀ / 2) ⊆ D.domain := hU ▸ ball_subset_ball (by linarith)
  have hyU : y ∈ D.domain := hU ▸ ball_subset_ball (by linarith) hy
  refine fieldJetBound_of_jetNormSq_le (by linarith) ?_ fun n hn => ?_
  · have h1 := hS.norm_spinor_le y hyU
    have := le_abs_self K
    linarith
  · have hnk : n ≤ k := by omega
    have hb := hB n D.frame (D.jetNormSq P) y (frameBound_mono hS.frameBoundedOn (hsub.trans hsub') (by omega))
      (differentialInequality_restrict hBW (hsub.trans hsub') isOpen_ball hnk) (fun z hz => hj z (hsub hz))
    have h2 : |B n| ≤ ∑ i ∈ Finset.range (k + 1), |B i| :=
      Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h3 : t ≤ t ^ (2 * n + 4) := le_self_pow₀ ht1 (by omega)
    have h4 := le_abs_self (B n)
    have h5 := abs_nonneg K
    linarith

instance instFactSmallAntiSelfDualEnergyRegularity
    [Fact EquivariantCovariantJetChainRule] [Fact UniformContDiffBoundClosure] [Fact BasicFieldWeights] [Fact TwoFormDecomposition] [Fact CovariantDerivCommutatorIdentities]
    [Fact IntegralCutoffFrameSecondDerivBound] [Fact PerturbedEpsilonRegularity] [Fact PerturbedJetDensityInequalities] [Fact HigherJetInteriorBound] : Fact SmallAntiSelfDualEnergyRegularity := ⟨smoothRegularity⟩

end MonopoleEquations
