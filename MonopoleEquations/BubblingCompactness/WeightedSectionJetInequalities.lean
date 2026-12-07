import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.ElementaryJetBoundInequalities
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace WeightedSectionJetBounds
open PointwiseCovariantJetEstimates

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_iteratedCovariantDerivAlong_le_of_normSq_le {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {x : RealFourSpace} {I : List (Fin 4)}
    {a : ℝ} (ha : 0 ≤ a) (h : iteratedCovariantDerivNormSq e Γ I.length u x ≤ a ^ 2) : ‖iteratedCovariantDerivAlong e Γ I u x‖ ≤ a :=
  le_of_nonneg_of_sq_le_sq (norm_nonneg _) ha ((sq_norm_iteratedCovariantDerivAlong_le e Γ u x I).trans h)

theorem frameGradientSq_iteratedCovariantDerivNormSq_le (hcomm : CovariantDerivCommutatorIdentities) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) (hm : Γ.IsMetricOn U)
    (m : ℕ) {x : RealFourSpace} (hx : x ∈ U) :
    frameGradientSq e (iteratedCovariantDerivNormSq e Γ m u) x ≤ 4 * iteratedCovariantDerivNormSq e Γ m u x * iteratedCovariantDerivNormSq e Γ (m + 1) u x := by
  unfold frameGradientSq
  refine (Finset.sum_le_sum fun i _ => sq_directionalDeriv_iteratedCovariantDerivNormSq_le hcomm he hΓ hu hm m hx i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_sq_norm_covariantDerivAlong_eq_normSq_succ]
end

theorem exists_norm_sumCovariantDerivSq_iteratedCovariantDerivAlong_le (hWL : HasWeightTraceSecondDerivRule) {ι R W : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : FramedScaleFamily ι) (ΓR : ι → Connection R)
    (Γ : ι → Connection W) (B : R →L[ℝ] W →L[ℝ] W) (f : Fin 4 → Fin 4 → ι → RealFourSpace → R)
    (s : ι → RealFourSpace → W)
    (hB : ∀ n x i u v, Γ n x i (B u v) = B (ΓR n x i u) v + B u (Γ n x i v))
    (hcurv : ∀ n, ∀ x ∈ F.domain n, ∀ i j, curvature (F.frame n) (Γ n) x i j = B (f i j n x))
    (hf : ∀ i j, F.HasWeight ΓR (f i j) 2 2)
    (hc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1)
    (hs : F.HasWeight Γ s 2 2) (hlap : F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (s n)) 4 3) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Fin k → Fin 4, ∀ n, ∀ x ∈ F.domain n, ∀ T, F.jetBound n (k + 3) x T →
      ‖sumCovariantDerivSq (F.frame n) (Γ n) (iteratedCovariantDerivAlong (F.frame n) (Γ n) (List.ofFn I) (s n)) x‖ ≤ C * T ^ (k + 4) := by
  refine exists_nonneg_forall_of_mono _ (fun a c c' hcc h n x hx T hJ =>
    (h n x hx T hJ).trans (mul_le_mul_of_nonneg_right hcc (pow_nonneg (F.nonneg_of_jetBound n _ x T hJ) _)))
    ?_
  intro I
  have hW := hWL ι R W F ΓR Γ B f hB hcurv hf hc s 2 (by norm_num) hs hlap (List.ofFn I)
  obtain ⟨c, hc'⟩ := hW.norm_iteratedCovariantDeriv_le 0
  refine ⟨c, fun n x hx T hJ => ?_⟩
  have e1 : 2 + (List.ofFn I).length + 1 + 0 = k + 3 := by simp; omega
  have e2 : 2 + (List.ofFn I).length + 2 + 0 = k + 4 := by simp; omega
  have := hc' n x hx T (by rw [e1]; exact hJ) [] rfl
  rw [e2] at this
  exact this

theorem weightedSectionJetInequalities_of_weightTraceRule (hLB : FrameSumSecondDerivRules) (hcomm : CovariantDerivCommutatorIdentities) (hWL : HasWeightTraceSecondDerivRule) : WeightedSectionJetInequalities := by
  intro ι R W _ _ _ _ F ΓR Γ B f s Bg hB hcurv hf hc hmet hs hlap hBg hJ
  choose C0 hC0 hb using fun k => exists_norm_sumCovariantDerivSq_iteratedCovariantDerivAlong_le hWL F ΓR Γ B f s hB hcurv hf hc hs hlap k
  have hY : ∀ (k : ℕ) (ε : ℝ), ∃ C : ℝ, 0 < ε → ∀ t T h : ℝ, 0 ≤ t → t ≤ T →
      T ^ (2 * k + 6) ≤ t ^ (2 * k + 6) + h →
      (2 * 4 ^ k * C0 k) * (t ^ (k + 2) * T ^ (k + 4)) ≤ ε * h + C * t ^ (2 * k + 6) := by
    intro k ε
    by_cases hε : 0 < ε
    · obtain ⟨C, -, h2⟩ := exists_mul_pow_mul_pow_le k (M := 2 * 4 ^ k * C0 k) (by have := hC0 k; positivity) hε
      exact ⟨C, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose C hC using hY
  refine ⟨C, fun n N S κ hS hSU hκ hBgS => ?_⟩
  have he : (F.frame n).IsSmoothOn (F.domain n) := F.frame_isSmoothOn n
  have hΓ := hs.contDiffOn_connection n
  have hsn := hs.contDiffOn_section n
  have hm := hmet n
  refine ⟨⟨hS, he.contDiffOn.mono hSU, fun y hy => he.isInvertible y (hSU hy)⟩, hκ,
    fun k => (contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓ hsn k).mono hSU,
    fun k x _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _,
    fun k _ x hx => frameGradientSq_iteratedCovariantDerivNormSq_le hcomm he hΓ hsn hm k (hSU hx), ?_⟩
  intro k hk ε hε x hxS t hκt hjt
  beta_reduce at hjt ⊢
  have hx := hSU hxS
  have ht : 0 ≤ t := hκ.trans hκt
  obtain ⟨T, htT, hhT, hTt⟩ := exists_ge_pow_le_pow_add t (iteratedCovariantDerivNormSq (F.frame n) (Γ n) (k + 1) (s n) x) ht
    (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (2 * k + 6) (by omega)
  have hT0 : 0 ≤ T := ht.trans htT
  have hJT : F.jetBound n (k + 3) x T := by
    apply hJ n (k + 3) x T hT0
      (hBg n (N + 3) (k + 3) x κ T (by omega) (hκt.trans htT) (hBgS x hxS))
    intro I hI
    rcases Nat.lt_or_ge I.length (k + 1) with h | h
    · have h1 := hjt I.length (by omega)
      apply norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg hT0 _)
      calc iteratedCovariantDerivNormSq _ _ I.length _ x ≤ t ^ (2 * I.length + 4) := h1
        _ = (t ^ (I.length + 2)) ^ 2 := by ring
        _ ≤ (T ^ (I.length + 2)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg ht _) (pow_le_pow_left₀ ht htT _) 2
    · have hl : I.length = k + 1 := by omega
      apply norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg hT0 _)
      rw [hl]
      calc _ ≤ T ^ (2 * k + 6) := hhT
        _ = (T ^ (k + 1 + 2)) ^ 2 := by ring
  have hlapE := frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓ hsn hLB hm k hx
  have hSum := neg_le_sum_inner_of_norm_le
    (fun I : Fin k → Fin 4 => iteratedCovariantDerivAlong (F.frame n) (Γ n) (List.ofFn I) (s n) x)
    (fun I => sumCovariantDerivSq (F.frame n) (Γ n) (iteratedCovariantDerivAlong (F.frame n) (Γ n) (List.ofFn I) (s n)) x)
    (pow_nonneg ht (k + 2))
    (fun I => by
      apply norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg ht _)
      rw [List.length_ofFn]
      calc _ ≤ t ^ (2 * k + 4) := hjt k le_rfl
        _ = (t ^ (k + 2)) ^ 2 := by ring)
    (fun I => hb k I n x hx T hJT)
  have hYt := hC k ε hε t T _ ht htT hTt
  rw [hlapE]
  have hid : 4 ^ k * (t ^ (k + 2) * (C0 k * T ^ (k + 4))) * 2 =
      (2 * 4 ^ k * C0 k) * (t ^ (k + 2) * T ^ (k + 4)) := by ring
  linarith

end WeightedSectionJetBounds

theorem weightedSectionJetInequalities [Fact FrameSumSecondDerivRules] [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightTraceSecondDerivRule] : WeightedSectionJetInequalities :=
  WeightedSectionJetBounds.weightedSectionJetInequalities_of_weightTraceRule Fact.out Fact.out Fact.out

instance instFactWeightedSectionJetInequalities [Fact FrameSumSecondDerivRules] [Fact CovariantDerivCommutatorIdentities]
    [Fact HasWeightTraceSecondDerivRule] : Fact WeightedSectionJetInequalities := ⟨weightedSectionJetInequalities⟩

end MonopoleEquations
