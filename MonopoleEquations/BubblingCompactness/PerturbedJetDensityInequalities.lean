import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.SumCovariantDerivSqBounds
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedSolutionJetBounds

open PointwiseCovariantJetEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem frameBoundedOn_of_le {e : Frame} {S : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hk : k' ≤ k) : FrameBoundedOn e S k' K :=
  fun x hx => ⟨(h x hx).1, fun j hj => (h x hx).2 j (hj.trans hk)⟩

theorem smoothBoundedNonlinearity_of_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {N : RealFourSpace × V → W}
    {U : Set RealFourSpace} {d d' : ℕ} {K : ℝ} (h : SmoothBoundedNonlinearity N U d K) (hd : d' ≤ d) : SmoothBoundedNonlinearity N U d' K :=
  ⟨h.contDiffOn, fun j hj => h.norm_iteratedFDeriv_le j (hj.trans hd)⟩

theorem isPerturbedSolution_of_le {P : QuaternionicRepresentation r s V} {τ : GaugeFactor r s → ℝ} {D : LocalConfiguration r s V}
    {NF : Fin 3 → RealFourSpace × V → InfinitesimalGaugeAlgebra r s} {ND : RealFourSpace × V → V} {d d' : ℕ} {K : ℝ}
    (h : D.IsPerturbedSolution P τ NF ND d K) (hd : d' ≤ d) : D.IsPerturbedSolution P τ NF ND d' K :=
  { isSmooth := h.isSmooth, frameBoundedOn := frameBoundedOn_of_le h.frameBoundedOn hd, curvatureNonlinearity_bounded := fun a => smoothBoundedNonlinearity_of_le (h.curvatureNonlinearity_bounded a) hd,
    spinorNonlinearity_bounded := smoothBoundedNonlinearity_of_le h.spinorNonlinearity_bounded hd, curvatureNonlinearity_equivariant := h.curvatureNonlinearity_equivariant, spinorNonlinearity_equivariant := h.spinorNonlinearity_equivariant, norm_spinor_le := h.norm_spinor_le, curvatureResidual_eq := h.curvatureResidual_eq,
    chiralOperator_eq := h.chiralOperator_eq }

theorem norm_iteratedCovariantDerivAlong_le_pow_of_normSq_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {Γ : Connection W} {u : RealFourSpace → W} {x : RealFourSpace} {m n : ℕ} (I : Fin m → Fin 4) {t : ℝ} (ht : 0 ≤ t)
    (h : iteratedCovariantDerivNormSq e Γ m u x ≤ t ^ (2 * n)) : ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ≤ t ^ n := by
  have h1 := sq_norm_iteratedCovariantDerivAlong_le e Γ u x (List.ofFn I)
  rw [List.length_ofFn] at h1
  have h2 : (t ^ n) ^ 2 = t ^ (2 * n) := by ring
  exact le_of_nonneg_of_sq_le_sq (norm_nonneg _) (pow_nonneg ht _) (by rw [h2]; linarith)

theorem two_mul_jetNormSq_succ_sub_le_frameSumSecondDeriv (hLB : FrameSumSecondDerivRules) (hcomm : CovariantDerivCommutatorIdentities) {P : QuaternionicRepresentation r s V} (hL : P.BracketIdentities)
    {D : LocalConfiguration r s V} (hD : D.IsSmooth) (hFs : ∀ i j, ContDiffOn ℝ ∞ (D.fieldStrengthComponent i j) D.domain) (k : ℕ) {x : RealFourSpace}
    (hx : x ∈ D.domain) {a bF bΦ : ℝ} (ha : 0 ≤ a)
    (hvF : ∀ i j (I : Fin k → Fin 4), ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent i j) x‖ ≤ a)
    (hvΦ : ∀ I : Fin (k + 1) → Fin 4, ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x‖ ≤ a)
    (hwF : ∀ i j (I : Fin k → Fin 4),
      ‖sumCovariantDerivSq D.frame (adjointConnection D.potential) (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent i j)) x‖ ≤ bF)
    (hwΦ : ∀ I : Fin (k + 1) → Fin 4,
      ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x‖ ≤ bΦ) :
    2 * D.jetNormSq P (k + 1) x - 2 * (16 * (4 ^ k * (a * bF))) - 2 * (4 ^ (k + 1) * (a * bΦ)) ≤
      frameSumSecondDeriv D.frame (D.jetNormSq P k) x := by
  have he := hD.frame_isSmoothOn
  have hA := hD.potential_contDiffOn
  have hΦs := hD.spinor_contDiffOn
  have hΓA := contDiffOn_adjointConnection hA
  have hmA := adjointConnection_isMetricOn hL hA
  have hΓ0 := contDiffOn_gaugeConnection P hA
  have hm0 := gaugeConnection_isMetricOn hL hA
  have hjs : D.jetNormSq P k = fun x => (∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x) +
      iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x := rfl
  have hsF1 : ∀ i, ContDiffOn ℝ ∞ (fun x => ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x) D.domain :=
    fun i => ContDiffOn.sum fun j _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs i j) k
  have hsF : ContDiffOn ℝ ∞ (fun x => ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x) D.domain :=
    ContDiffOn.sum fun i _ => hsF1 i
  have hsΦ := contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓ0 hΦs (k + 1)
  have hlap : frameSumSecondDeriv D.frame (D.jetNormSq P k) x =
      (∑ a, ∑ b, (2 * iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) (k + 1) (D.fieldStrengthComponent a b) x + 2 * ∑ I : Fin k → Fin 4,
        ⟪iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b) x,
          sumCovariantDerivSq D.frame (adjointConnection D.potential) (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b)) x⟫)) +
      (2 * iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1 + 1) D.spinor x + 2 * ∑ I : Fin (k + 1) → Fin 4,
        ⟪iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x,
          sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x⟫) := by
    rw [hjs, ((hLB D.frame D.domain he).2.1 _ _ hsF hsΦ x hx).2,
      frameSumSecondDeriv_finset_sum hLB he _ _ (fun a _ => hsF1 a) hx, frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓ0 hΦs hLB hm0 (k + 1) hx]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frameSumSecondDeriv_finset_sum hLB he _ _ (fun b _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) k) hx]
    exact Finset.sum_congr rfl fun b _ => frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) hLB hmA k hx
  have hSF := fun i j => neg_le_sum_inner_of_norm_le
    (fun I : Fin k → Fin 4 => iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent i j) x)
    (fun I => sumCovariantDerivSq D.frame (adjointConnection D.potential) (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent i j)) x)
    ha (hvF i j) (hwF i j)
  have hSΦ := neg_le_sum_inner_of_norm_le
    (fun I : Fin (k + 1) → Fin 4 => iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x)
    (fun I => sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x)
    ha hvΦ hwΦ
  rw [hlap]
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hSF a b) two_pos.le))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSΦ two_pos.le)))
  have hh : D.jetNormSq P (k + 1) x = (∑ a, ∑ b, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) (k + 1) (D.fieldStrengthComponent a b) x) +
    iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1 + 1) D.spinor x := rfl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

theorem perturbedJetDensityInequalities_of_backgroundJetBound (hPB : BackgroundJetBoundOfFieldJets) (hJB : JetNormSqSecondDerivLowerBound) (hLB : FrameSumSecondDerivRules) (hcomm : CovariantDerivCommutatorIdentities) (hRL : RepresentationBracketIdentities)
    (hWL : HasWeightTraceSecondDerivRule) (hWP : BasicFieldWeights) (hWC : SecondCovariantDerivFieldStrengthWeight) : PerturbedJetDensityInequalities := by
  intro r s V _ _ _ P τ hP K
  have hL : P.BracketIdentities := hRL r s V P hP
  obtain ⟨-, hF, -, -, -, -⟩ := hWP r s V P τ hP
  choose Cb hCb1 hCb using fun k M => hPB r s V P τ hP k K M
  choose C0F hC0F hbF using fun k => norm_sumCovariantDerivSq_fieldStrength_le hWL P τ hP hL hWP hWC k
  choose C0Φ hC0Φ hbΦ using fun k => norm_sumCovariantDerivSq_spinor_le hWL P τ hP hL hWP k
  have hY : ∀ (k : ℕ) (M ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t T h : ℝ, 0 ≤ t → t ≤ T →
      T ^ (2 * k + 6) ≤ t ^ (2 * k + 6) + h →
      (2 * (16 * 4 ^ k * C0F k + 4 ^ (k + 1) * C0Φ k) * Cb k M ^ (k + 4)) *
        (t ^ (k + 2) * T ^ (k + 4)) ≤ ε * h + C * t ^ (2 * k + 6) := fun k M ε hε =>
    exists_mul_pow_mul_pow_le k (mul_nonneg (mul_nonneg two_pos.le (add_nonneg
      (mul_nonneg (by positivity) (hC0F k)) (mul_nonneg (by positivity) (hC0Φ k))))
      (pow_nonneg (by linarith [hCb1 k M]) _)) hε
  choose C1 hC1 hY' using hY
  choose CJ hCJ hJ using fun k => hJB r s V P τ hP k 1 one_pos
  refine ⟨fun k ε M => if h : 0 < ε then C1 k M ε h else 0, ?_⟩
  intro D NF ND N hS
  have hD := hS.isSmooth
  have hFs : ∀ i j, ContDiffOn ℝ ∞ (D.fieldStrengthComponent i j) D.domain := fun i j => (hF i j).contDiffOn_section ⟨D, hD⟩
  refine
    { frame_isSmoothOn := hD.frame_isSmoothOn
      contDiffOn := fun k => (hJ k D hD).1
      nonneg := fun k x _ => jetNormSq_nonneg k x
      frameGradientSq_le := fun k _ x hx => ((hJ k D hD).2 x hx).1
      frameSumSecondDeriv_ge := ?_ }
  intro k hk ε hε M x hx t ht1 hlow hjk
  have ht0 : (0 : ℝ) ≤ t := by linarith
  obtain ⟨T, htT, hhT, hTt⟩ := exists_ge_pow_le_pow_add t (D.jetNormSq P (k + 1) x) ht0
    (jetNormSq_nonneg (k + 1) x) (2 * k + 6) (by omega)
  have hT1 : 1 ≤ T := ht1.trans htT
  have hjkT : D.jetNormSq P k x ≤ T ^ (2 * k + 4) := hjk.trans (pow_le_pow_left₀ ht0 htT _)
  obtain ⟨hB, hJt⟩ := hCb k M D NF ND (isPerturbedSolution_of_le hS (by omega)) x hx T hT1 hlow hjkT hhT
  have hjk' : D.jetNormSq P k x ≤ t ^ (2 * (k + 2)) := by
    rw [show 2 * (k + 2) = 2 * k + 4 by ring]; exact hjk
  have hvF : ∀ i j (I : Fin k → Fin 4),
      ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent i j) x‖ ≤ t ^ (k + 2) := fun i j I =>
    norm_iteratedCovariantDerivAlong_le_pow_of_normSq_le I ht0 ((normSq_fieldStrength_le_jetNormSq (P := P) k x i j).trans hjk')
  have hvΦ : ∀ I : Fin (k + 1) → Fin 4,
      ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x‖ ≤ t ^ (k + 2) := fun I =>
    norm_iteratedCovariantDerivAlong_le_pow_of_normSq_le I ht0 ((normSq_spinor_le_jetNormSq (P := P) k x).trans hjk')
  have key := two_mul_jetNormSq_succ_sub_le_frameSumSecondDeriv hLB hcomm hL hD hFs k hx (pow_nonneg ht0 (k + 2)) hvF hvΦ
    (fun i j I => hbF k (i, j, I) D hD x hx _ hB hJt) (fun I => hbΦ k I D hD x hx _ hB hJt)
  have hy := hY' k M ε hε t T _ ht0 htT hTt
  have hid : 2 * (16 * (4 ^ k * (t ^ (k + 2) * (C0F k * (Cb k M * T) ^ (k + 4))))) +
      2 * (4 ^ (k + 1) * (t ^ (k + 2) * (C0Φ k * (Cb k M * T) ^ (k + 4)))) =
      (2 * (16 * 4 ^ k * C0F k + 4 ^ (k + 1) * C0Φ k) * Cb k M ^ (k + 4)) *
        (t ^ (k + 2) * T ^ (k + 4)) := by ring
  simp only [dif_pos hε]
  linarith

end PerturbedSolutionJetBounds

theorem perturbedJetDensityInequalities [Fact BackgroundJetBoundOfFieldJets] [Fact JetNormSqSecondDerivLowerBound] [Fact FrameSumSecondDerivRules] [Fact CovariantDerivCommutatorIdentities]
    [Fact RepresentationBracketIdentities] [Fact HasWeightTraceSecondDerivRule] [Fact BasicFieldWeights] [Fact SecondCovariantDerivFieldStrengthWeight] : PerturbedJetDensityInequalities :=
  PerturbedSolutionJetBounds.perturbedJetDensityInequalities_of_backgroundJetBound Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out

instance instFactPerturbedJetDensityInequalities
    [Fact BackgroundJetBoundOfFieldJets] [Fact JetNormSqSecondDerivLowerBound] [Fact FrameSumSecondDerivRules] [Fact CovariantDerivCommutatorIdentities] [Fact RepresentationBracketIdentities] [Fact HasWeightTraceSecondDerivRule]
    [Fact BasicFieldWeights] [Fact SecondCovariantDerivFieldStrengthWeight] : Fact PerturbedJetDensityInequalities := ⟨perturbedJetDensityInequalities⟩

end MonopoleEquations
