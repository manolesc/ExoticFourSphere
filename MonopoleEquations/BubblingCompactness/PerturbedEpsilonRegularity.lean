import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IteratedCovariantDerivBounds


section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    0 ≤ iteratedCovariantDerivNormSq e Γ k u x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_iteratedCovariantDerivAlong_sq_le_normSq (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have hI : List.ofFn I.get = I := List.ofFn_get I
  calc ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 = ‖iteratedCovariantDerivAlong e Γ (List.ofFn I.get) u x‖ ^ 2 := by rw [hI]
    _ ≤ _ := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


theorem norm_iteratedCovariantDerivAlong_fieldStrength_sq_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (a b : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent a b) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (norm_iteratedCovariantDerivAlong_sq_le_normSq _ _ _ I x).trans ?_
  unfold LocalConfiguration.jetNormSq
  refine le_add_of_le_of_nonneg ?_ (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a' => ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent a' j) x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun j => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent a j) x)
    (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ b)

theorem norm_iteratedCovariantDerivAlong_cons_spinor_sq_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (norm_iteratedCovariantDerivAlong_sq_le_normSq _ _ _ (i :: I) x).trans ?_
  unfold LocalConfiguration.jetNormSq
  rw [List.length_cons]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem fieldJetBound_of_jetNormSq_le {P : QuaternionicRepresentation r s V} {D : LocalConfiguration r s V} {d : ℕ} {x : RealFourSpace} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : ‖D.spinor x‖ ≤ T) (h : ∀ n, n + 2 ≤ d → D.jetNormSq P n x ≤ T ^ (2 * n + 4)) : D.FieldJetBound P d x T := by
  refine ⟨fun a b I hI => ?_, fun I hI => ?_⟩
  · have h1 := norm_iteratedCovariantDerivAlong_fieldStrength_sq_le P D a b I x
    have h2 := h I.length (by omega)
    have h3 : ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent a b) x‖ ^ 2 ≤ (T ^ (I.length + 2)) ^ 2 := by
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hT _)).1 h3
  · rcases I with _ | ⟨i, I⟩
    · simpa [iteratedCovariantDerivAlong] using hΦ
    · have h1 := norm_iteratedCovariantDerivAlong_cons_spinor_sq_le P D i I x
      have h2 := h I.length (by simp at hI; omega)
      have h3 : ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ (T ^ ((i :: I).length + 1)) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ _ := h2
          _ = _ := by simp only [List.length_cons]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hT _)).1 h3

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e S' k' K := fun y hy =>
  ⟨(h y (hS hy)).1, fun i hi => (h y (hS hy)).2 i (hi.trans hk)⟩

theorem setIntegral_le_of_subset_of_nonneg {f : RealFourSpace → ℝ} {s t : Set RealFourSpace} (hst : s ⊆ t) (ht : MeasurableSet t)
    (hi : IntegrableOn f t) (h0 : ∀ y ∈ t, 0 ≤ f y) :
    (∫ y in s, f y) ≤ ∫ y in t, f y :=
  setIntegral_mono_set hi (ae_restrict_of_forall_mem ht h0) hst.eventuallyLE

theorem jetDensityInequalitiesOfLowerJets_mono {C : ℕ → ℝ → ℝ → ℝ} {N N' : ℕ} {e : Frame} {S S' : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ}
    (h : JetDensityInequalitiesOfLowerJets C N e S j) (hS : S' ⊆ S) (ho : IsOpen S') (hN : N' ≤ N) : JetDensityInequalitiesOfLowerJets C N' e S' j where
  frame_isSmoothOn := ⟨ho, h.frame_isSmoothOn.contDiffOn.mono hS, fun x hx => h.frame_isSmoothOn.isInvertible x (hS hx)⟩
  contDiffOn k := (h.contDiffOn k).mono hS
  nonneg k x hx := h.nonneg k x (hS hx)
  frameGradientSq_le k hk x hx := h.frameGradientSq_le k (hk.trans hN) x (hS hx)
  frameSumSecondDeriv_ge k hk ε hε M x hx t ht hi hj := h.frameSumSecondDeriv_ge k (hk.trans hN) ε hε M x (hS hx) t ht hi hj

end IteratedCovariantDerivBounds
open IteratedCovariantDerivBounds

theorem perturbedEpsilonRegularity_of_smallEnergyRegularity [Fact PerturbedJetDensityInequalities] [Fact HigherJetInteriorBound] [Fact SmallEnergyRegularity] : PerturbedEpsilonRegularity := by
  intro r s V _ _ _ P τ hP K
  obtain ⟨C, hC⟩ := (Fact.out : PerturbedJetDensityInequalities) r s V P τ hP K
  obtain ⟨hW1, hW2⟩ := (Fact.out : HigherJetInteriorBound)
  obtain ⟨ε, C', hε, hC', hER⟩ := (Fact.out : SmallEnergyRegularity) K (fun k ε => C k ε 0)
  refine ⟨ε, C', hε, fun ρ k hρ hρ1 => ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C' * ((1 : ℝ) ^ 6 * (ρ / 4) ^ 2 + ε / (ρ / 4) ^ 4) := ⟨_, rfl⟩
  have hρ4 : 0 < ρ / 4 := by positivity
  have hρ41 : ρ / 4 ≤ 1 := by linarith
  choose B hB using fun i => hW2 K M (ρ / 4) C i hρ4 hρ41
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 + |K| + ∑ i ∈ Finset.range (k + 1), |B i| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht1 : 1 ≤ t := by have := abs_nonneg K; linarith
  refine ⟨t, ?_⟩
  intro D NF ND x hU hS hI hE
  have hBW : JetDensityInequalitiesOfLowerJets C k D.frame (ball x ρ) (D.jetNormSq P) := hU ▸ hC D NF ND k hS
  have hFr : FrameBoundedOn D.frame (ball x ρ) (k + 3) K := hU ▸ hS.frameBoundedOn
  have hE' : (∫ y in ball x ρ, D.jetNormSq P 0 y) ≤ ε := hE
  have h0 : ∀ y ∈ ball x (3 * ρ / 4), D.jetNormSq P 0 y ≤ M := by
    intro y hy
    have hsub : ball y (ρ / 4) ⊆ ball x ρ :=
      ball_subset_ball' (by have := mem_ball.1 hy; linarith)
    have hBy := jetDensityInequalitiesOfLowerJets_mono hBW hsub isOpen_ball (Nat.zero_le k)
    have hle : (∫ z in ball y (ρ / 4), D.jetNormSq P 0 z) ≤ ∫ z in ball x ρ, D.jetNormSq P 0 z :=
      setIntegral_le_of_subset_of_nonneg hsub measurableSet_ball hI (fun z hz => hBW.nonneg 0 z hz)
    have hmain := hER D.frame (D.jetNormSq P) y (ρ / 4) 1 hρ4 hρ41 (frameBoundedOn_mono hFr hsub (by omega))
      (hW1 _ _ _ _ _ hBy) (hI.mono_set hsub) (hle.trans hE')
    rw [hMdef]
    exact hmain.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right (hle.trans hE') (by positivity))) hC'.le)
  refine ⟨?_, ?_⟩
  · have hmain := hER D.frame (D.jetNormSq P) x ρ 1 hρ hρ1 (frameBoundedOn_mono hFr subset_rfl (by omega))
      (hW1 _ _ _ _ _ hBW) hI hE'
    rw [one_pow, one_mul] at hmain
    exact hmain
  · intro y hy
    have hyU : y ∈ ball x ρ := ball_subset_ball (by linarith) hy
    have hsub : ball y (ρ / 4) ⊆ ball x (3 * ρ / 4) :=
      ball_subset_ball' (by have := mem_ball.1 hy; linarith)
    have hsub' : ball x (3 * ρ / 4) ⊆ ball x ρ := ball_subset_ball (by linarith)
    refine fieldJetBound_of_jetNormSq_le (by linarith) ?_ fun n hn => ?_
    · have h1 := hS.norm_spinor_le y (hU ▸ hyU)
      have := le_abs_self K
      linarith
    · have hnk : n ≤ k := by omega
      have hb := hB n D.frame (D.jetNormSq P) y (frameBoundedOn_mono hFr (hsub.trans hsub') (by omega))
        (jetDensityInequalitiesOfLowerJets_mono hBW (hsub.trans hsub') isOpen_ball hnk) (fun z hz => h0 z (hsub hz))
      have h2 : |B n| ≤ ∑ i ∈ Finset.range (k + 1), |B i| :=
        Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      have h3 : t ≤ t ^ (2 * n + 4) := le_self_pow₀ ht1 (by omega)
      have h4 := le_abs_self (B n)
      have h5 := abs_nonneg K
      linarith

instance instFactPerturbedEpsilonRegularity [Fact PerturbedJetDensityInequalities] [Fact HigherJetInteriorBound]
    [Fact SmallEnergyRegularity] : Fact PerturbedEpsilonRegularity := ⟨perturbedEpsilonRegularity_of_smallEnergyRegularity⟩

end MonopoleEquations
