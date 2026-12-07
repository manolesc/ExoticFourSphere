import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IteratedCovariantDerivScaling
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivAlong_const_smul (e : Frame) (Γ : Connection W) (c : ℝ) (hc : c ≠ 0) (u : RealFourSpace → W) :
    ∀ I : List (Fin 4), iteratedCovariantDerivAlong e Γ I (fun x => c • u x) = fun x => c • iteratedCovariantDerivAlong e Γ I u x
  | [] => rfl
  | i :: I => by
    funext x
    show covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I fun x => c • u x) x = c • covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u) x
    rw [iteratedCovariantDerivAlong_const_smul e Γ c hc u I]
    have h : fderiv ℝ (fun y => c • iteratedCovariantDerivAlong e Γ I u y) x = c • fderiv ℝ (iteratedCovariantDerivAlong e Γ I u) x := by
      exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := iteratedCovariantDerivAlong e Γ I u) c) x
    simp only [covariantDerivAlong, Frame.directionalDeriv, smul_add, map_smul, h, _root_.smul_apply]

abbrev SmoothSectionIndex {ι : Type} (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (U : ι → Set RealFourSpace) := {p : ι × (RealFourSpace → W) // ContDiffOn ℝ ∞ p.2 (U p.1)}

def unitJetScaleFamily {ι : Type} (U : ι → Set RealFourSpace) (e : ι → Frame) (Γ : ι → Connection W)
    (h : ∀ n, (e n).IsSmoothOn (U n)) : FramedScaleFamily (SmoothSectionIndex W U) where
  domain := fun p => U p.1.1
  frame := fun p => e p.1.1
  jetBound := fun p d x t => 1 ≤ t ∧ ∀ I : List (Fin 4), I.length ≤ d →
    ‖iteratedCovariantDerivAlong (e p.1.1) (Γ p.1.1) I p.1.2 x‖ ≤ 1
  frame_isSmoothOn := fun p => h p.1.1
  jetBound_of_succ := fun _ _ _ _ h => ⟨h.1, fun I hI => h.2 I (by omega)⟩
  nonneg_of_jetBound := fun _ _ _ _ h => le_trans zero_le_one h.1

theorem hasWeight_iteratedCovariantDerivAlong_of_perturbation [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections] {ι κ : Type} [Fintype κ]
    (U : ι → Set RealFourSpace) (e : ι → Frame) (Γ Γ' : ι → Connection W) (a : ι → Fin 4 → κ → RealFourSpace → ℝ)
    (L : κ → W →L[ℝ] W) (hF : UniformlyBoundedFrames ⊤ U e) (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (U n))
    (ha : ∀ i c k, UniformContDiffBound ⊤ U k fun n => a n i c) (hL : ∀ n x i c v, Γ n x i (L c v) = L c (Γ n x i v))
    (hΓ' : ∀ n, ∀ x ∈ U n, ∀ i, Γ' n x i = Γ n x i + ∑ c, a n i c x • L c)
    (h : ∀ n, (e n).IsSmoothOn (U n)) (I : List (Fin 4)) :
    (unitJetScaleFamily U e Γ h).HasWeight (fun p => Γ p.1.1) (fun p => iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2)
      I.length I.length := by
  set F := unitJetScaleFamily U e Γ h with hFdef
  have hone : ∀ n d x t, F.jetBound n d x t → 1 ≤ t := fun _ _ _ _ h => h.1
  have hsm : ∀ p : SmoothSectionIndex W U, ContDiffOn ℝ ∞ (Γ p.1.1) (F.domain p) := fun p => hΓ p.1.1
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (Fact.out : HasWeightLinearityRules) (SmoothSectionIndex W U) W W F (fun p => Γ p.1.1)
    (fun p => Γ p.1.1)
  have o1 := ((Fact.out : HasWeightMonotoneAndBoundedSections) (SmoothSectionIndex W U) W F (fun p => Γ p.1.1) hone).1
  have hFU : UniformlyBoundedFrames ⊤ F.domain F.frame := by
    intro k
    obtain ⟨K, hK⟩ := hF k
    rw [eventually_top] at hK
    exact ⟨K, eventually_top.2 fun p => hK p.1.1⟩
  have hr := (((Fact.out : HasWeightMonotoneAndBoundedSections) (SmoothSectionIndex W U) ℝ F (fun _ => (0 : Connection ℝ)) hone).2 hFU).2.2
  have ha0 : ∀ i c, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun p => a p.1.1 i c) 0 0 := by
    intro i c
    refine hr _ (fun k => ?_) (fun _ => contDiffOn_const) ⟨⊤, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩
    obtain ⟨C, hC⟩ := ha i c k
    rw [eventually_top] at hC
    exact ⟨C, eventually_top.2 fun p => hC p.1.1⟩
  induction I with
  | nil =>
    refine ⟨hsm, fun p => p.2, fun k => ⟨1, fun p x _ t hJ I hI => ?_⟩⟩
    have h1 : ‖iteratedCovariantDerivAlong (e p.1.1) (Γ p.1.1) I p.1.2 x‖ ≤ 1 := hJ.2 I (by simp [hI])
    have h2 : (1 : ℝ) ≤ t ^ (0 + k) := one_le_pow₀ hJ.1
    show ‖iteratedCovariantDerivAlong (e p.1.1) (Γ p.1.1) I p.1.2 x‖ ≤ 1 * t ^ (0 + k)
    linarith
  | cons i I ih =>
    have hcov := r6 _ _ _ i ih
    have hterm : ∀ c ∈ (Finset.univ : Finset κ), F.HasWeight (fun p => Γ p.1.1)
        (fun p x => a p.1.1 i c x • L c (iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2 x))
        (I.length + 1) (I.length + 1) := by
      intro c _
      have hLc := r5 (L c) _ _ _ hsm (fun p x i v => hL p.1.1 x i c v) ih
      have hB := (Fact.out : HasWeightBilinearRule) (SmoothSectionIndex W U) ℝ W W F (fun _ => (0 : Connection ℝ)) (fun p => Γ p.1.1)
        (fun p => Γ p.1.1) (ContinuousLinearMap.lsmul ℝ ℝ) hsm (by intro n x i u v; simp)
        _ _ 0 I.length I.length (((Fact.out : HasWeightLinearityRules) (SmoothSectionIndex W U) ℝ ℝ F (fun _ => (0 : Connection ℝ))
          (fun _ => (0 : Connection ℝ))).2.1 _ _ _ _ (ha0 i c) (Nat.zero_le _)) hLc
      exact r2 _ _ _ _ (o1 _ _ _ _ hB (by omega)) (by omega)
    have hsum := r4 κ Finset.univ _ _ _ hsm hterm
    refine r1 _ _ _ _ (r3 _ _ _ _ hcov hsum) fun p x hx => ?_
    have hx' := hΓ' p.1.1 x hx i
    show (e p.1.1).directionalDeriv i (iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2) x +
        Γ' p.1.1 x i (iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2 x) =
      ((e p.1.1).directionalDeriv i (iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2) x +
        Γ p.1.1 x i (iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2 x)) +
      ∑ c, a p.1.1 i c x • L c (iteratedCovariantDerivAlong (e p.1.1) (Γ' p.1.1) I p.1.2 x)
    rw [hx', add_assoc]
    simp [_root_.add_apply, _root_.sum_apply, _root_.smul_apply]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_iteratedCovariantDerivAlong_le_sqrt_sum (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) (J : List (Fin 4))
    (hJ : J.length ≤ k) :
    ‖iteratedCovariantDerivAlong e Γ J u x‖ ≤ √(∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq e Γ i u x) := by
  have h1 : ‖iteratedCovariantDerivAlong e Γ J u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ J.length u x := by
    have := Finset.single_le_sum (f := fun I : Fin J.length → Fin 4 =>
      ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ J.get)
    simpa [iteratedCovariantDerivNormSq, List.ofFn_get] using this
  have h2 : iteratedCovariantDerivNormSq e Γ J.length u x ≤ ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq e Γ i u x :=
    Finset.single_le_sum (f := fun i => iteratedCovariantDerivNormSq e Γ i u x) (fun i _ => iteratedCovariantDerivNormSq_nonneg e Γ i u x)
      (Finset.mem_range.2 (by omega))
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt (h1.trans h2))

end IteratedCovariantDerivScaling

open IteratedCovariantDerivScaling in
theorem connectionPerturbationJetBound [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections] : ConnectionPerturbationJetBound := by
  intro ι W κ _ _ _ U e Γ Γ' a L hF hΓ ha hL hΓ' k
  have h : ∀ n, (e n).IsSmoothOn (U n) := fun n => by
    obtain ⟨K, hK⟩ := hF 0
    exact (eventually_top.1 hK n).1
  have key : ∀ I : List (Fin 4), I.length = k → ∃ C : ℝ, 0 < C ∧ ∀ n (u : RealFourSpace → W),
      ContDiffOn ℝ ∞ u (U n) → ∀ x ∈ U n, ‖iteratedCovariantDerivAlong (e n) (Γ' n) I u x‖ ≤
        C * √(∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x) := by
    intro I hI
    obtain ⟨C0, hC0⟩ := (hasWeight_iteratedCovariantDerivAlong_of_perturbation U e Γ Γ' a L hF hΓ ha hL hΓ' h I).norm_iteratedCovariantDeriv_le 0
    refine ⟨|C0| + 1, by positivity, fun n u hu x hx => ?_⟩
    have hc : 0 < |C0| + 1 := by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set S := ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x with hS
    set M := √S + ε / (|C0| + 1) with hMdef
    have hM : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos hε hc)
    have hMi : M⁻¹ ≠ 0 := inv_ne_zero hM.ne'
    have hu' : ContDiffOn ℝ ∞ (fun y => M⁻¹ • u y) (U n) := hu.const_smul M⁻¹
    have hb := hC0 ⟨(n, fun y => M⁻¹ • u y), hu'⟩ x hx 1 ⟨le_rfl, fun J hJ => ?_⟩ [] rfl
    · have hb' : ‖iteratedCovariantDerivAlong (e n) (Γ' n) I (fun y => M⁻¹ • u y) x‖ ≤ C0 := by
        have hb2 : ‖iteratedCovariantDerivAlong (e n) (Γ' n) I (fun y => M⁻¹ • u y) x‖ ≤ C0 * 1 ^ (I.length + 0) := hb
        simpa using hb2
      rw [iteratedCovariantDerivAlong_const_smul _ _ _ hMi, norm_smul, norm_inv, Real.norm_of_nonneg hM.le,
        inv_mul_le_iff₀ hM] at hb'
      calc ‖iteratedCovariantDerivAlong (e n) (Γ' n) I u x‖ ≤ M * C0 := hb'
        _ ≤ M * (|C0| + 1) := by
            gcongr
            linarith [le_abs_self C0]
        _ = (|C0| + 1) * √S + ε := by
            rw [hMdef]
            field_simp
    · show ‖iteratedCovariantDerivAlong (e n) (Γ n) J (fun y => M⁻¹ • u y) x‖ ≤ 1
      rw [iteratedCovariantDerivAlong_const_smul _ _ _ hMi, norm_smul, norm_inv, Real.norm_of_nonneg hM.le,
        inv_mul_le_iff₀ hM, mul_one]
      have hj := norm_iteratedCovariantDerivAlong_le_sqrt_sum (e n) (Γ n) k u x J (by simpa [hI] using hJ)
      have : 0 ≤ ε / (|C0| + 1) := (div_pos hε hc).le
      linarith
  have key' : ∀ I : Fin k → Fin 4, ∃ C : ℝ, 0 < C ∧ ∀ n (u : RealFourSpace → W),
      ContDiffOn ℝ ∞ u (U n) → ∀ x ∈ U n, ‖iteratedCovariantDerivAlong (e n) (Γ' n) (List.ofFn I) u x‖ ≤
        C * √(∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x) :=
    fun I => key (List.ofFn I) (by simp)
  choose C hC0 hC using key'
  refine ⟨∑ I, C I ^ 2, by positivity, fun n u hu x hx => ?_⟩
  have hS : 0 ≤ ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x :=
    Finset.sum_nonneg fun i _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  calc iteratedCovariantDerivNormSq (e n) (Γ' n) k u x = ∑ I, ‖iteratedCovariantDerivAlong (e n) (Γ' n) (List.ofFn I) u x‖ ^ 2 := rfl
    _ ≤ ∑ I, C I ^ 2 * ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x :=
        Finset.sum_le_sum fun I _ => by
          calc ‖iteratedCovariantDerivAlong (e n) (Γ' n) (List.ofFn I) u x‖ ^ 2
              ≤ (C I * √(∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hC I n u hu x hx) 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt hS]
    _ = _ := by rw [Finset.sum_mul]

instance instFactConnectionPerturbationJetBound [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections] :
    Fact ConnectionPerturbationJetBound := ⟨connectionPerturbationJetBound⟩

end MonopoleEquations
