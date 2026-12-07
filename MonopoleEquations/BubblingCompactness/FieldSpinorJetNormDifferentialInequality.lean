import MonopoleEquations.BubblingCompactness.FieldSpinorJetDensitySmoothness
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorJetDensity
open PointwiseCovariantJetEstimates

variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem fieldSpinorJetNormSq_def (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (k : ℕ) :
    fieldSpinorJetNormSq ρ e A ψ k = fun x => (∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y a b) x) +
      iteratedCovariantDerivNormSq e (associatedConnection ρ A) (k + 1) ψ x := rfl

theorem iteratedCovariantDerivNormSq_fieldStrength_le (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (m : ℕ)
    (x : RealFourSpace) (i j : Fin 4) :
    iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i j) x ≤ fieldSpinorJetNormSq ρ e A ψ m x := by
  unfold fieldSpinorJetNormSq
  have h1 : iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i j) x ≤
      ∑ j', iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h2 : ∑ j', iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq e (adjointConnection A) m (fun y => fieldStrength e A y i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  linarith [iteratedCovariantDerivNormSq_nonneg e (associatedConnection ρ A) (m + 1) ψ x]

theorem iteratedCovariantDerivNormSq_spinor_le (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (m : ℕ)
    (x : RealFourSpace) : iteratedCovariantDerivNormSq e (associatedConnection ρ A) (m + 1) ψ x ≤ fieldSpinorJetNormSq ρ e A ψ m x := by
  unfold fieldSpinorJetNormSq
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
    fun j (_ : j ∈ Finset.univ) => iteratedCovariantDerivNormSq_nonneg e (adjointConnection A) m (fun y => fieldStrength e A y i j) x
  linarith

theorem fieldSpinorJetNormSq_nonneg (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (m : ℕ)
    (x : RealFourSpace) : 0 ≤ fieldSpinorJetNormSq ρ e A ψ m x :=
  (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _).trans (iteratedCovariantDerivNormSq_spinor_le ρ e A ψ m x)

section
variable (hcomm : CovariantDerivCommutatorIdentities) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}
  {ψ : RealFourSpace → W} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hψs : ContDiffOn ℝ ∞ ψ U)
include hcomm he hA hψs

theorem contDiffOn_fieldSpinorJetNormSq (k : ℕ) : ContDiffOn ℝ ∞ (fieldSpinorJetNormSq ρ e A ψ k) U := by
  rw [fieldSpinorJetNormSq_def]
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    contDiffOn_iteratedCovariantDerivNormSq hcomm he (contDiffOn_adjointConnection hA) (contDiffOn_fieldStrength he hA i j) k).add
    (contDiffOn_iteratedCovariantDerivNormSq hcomm he (contDiffOn_associatedConnection ρ hA) hψs (k + 1))

theorem frameGradientSq_fieldSpinorJetNormSq_le (hmA : (adjointConnection A).IsMetricOn U) (hm0 : (associatedConnection ρ A).IsMetricOn U) (k : ℕ) {x : RealFourSpace}
    (hx : x ∈ U) : frameGradientSq e (fieldSpinorJetNormSq ρ e A ψ k) x ≤ 4 * fieldSpinorJetNormSq ρ e A ψ k x * fieldSpinorJetNormSq ρ e A ψ (k + 1) x := by
  have hFs : ∀ i j, ContDiffOn ℝ ∞ (fun y => fieldStrength e A y i j) U := fun i j => contDiffOn_fieldStrength he hA i j
  have hΓA := contDiffOn_adjointConnection (r := r) (s := s) hA
  have hΓ0 := contDiffOn_associatedConnection ρ hA
  have hsF1 : ∀ i, ContDiffOn ℝ ∞
      (fun x => ∑ j, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y i j) x) U :=
    fun i => ContDiffOn.sum fun j _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs i j) k
  have hsF : ContDiffOn ℝ ∞
      (fun x => ∑ i, ∑ j, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y i j) x) U :=
    ContDiffOn.sum fun i _ => hsF1 i
  have hsΦ := contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓ0 hψs (k + 1)
  have hjs := fieldSpinorJetNormSq_def ρ e A ψ k
  have hdi : ∀ i, e.directionalDeriv i (fieldSpinorJetNormSq ρ e A ψ k) x =
      (∑ a, ∑ b, e.directionalDeriv i (iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y a b)) x) +
        e.directionalDeriv i (iteratedCovariantDerivNormSq e (associatedConnection ρ A) (k + 1) ψ) x := by
    intro i
    rw [hjs, directionalDeriv_add he.isOpen _ _ hsF hsΦ hx, directionalDeriv_finset_sum he.isOpen _ _ (fun a _ => hsF1 a) hx]
    congr 1
    exact Finset.sum_congr rfl fun a _ =>
      directionalDeriv_finset_sum he.isOpen _ _ (fun b _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) k) hx i
  have hsq : ∀ i, (e.directionalDeriv i (fieldSpinorJetNormSq ρ e A ψ k) x) ^ 2 ≤ 4 * fieldSpinorJetNormSq ρ e A ψ k x *
      ((∑ a, ∑ b, ∑ I : Fin k → Fin 4,
        ‖covariantDerivAlong e (adjointConnection A) i (iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b)) x‖ ^ 2) +
      ∑ I : Fin (k + 1) → Fin 4,
        ‖covariantDerivAlong e (associatedConnection ρ A) i (iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ) x‖ ^ 2) := by
    intro i
    rw [hdi i]
    refine sq_add_le_four_mul_add_mul_add
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
      (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun I _ => sq_nonneg _)
      (Finset.sum_nonneg fun I _ => sq_nonneg _) ?_ (sq_directionalDeriv_iteratedCovariantDerivNormSq_le hcomm he hΓ0 hψs hm0 (k + 1) hx i)
    refine sq_sum_le_four_mul_sum_mul_sum _ _ _ _ (fun a _ => Finset.sum_nonneg fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
      (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun I _ => sq_nonneg _)
      fun a _ => sq_sum_le_four_mul_sum_mul_sum _ _ _ _ (fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
        (fun b _ => Finset.sum_nonneg fun I _ => sq_nonneg _)
        fun b _ => sq_directionalDeriv_iteratedCovariantDerivNormSq_le hcomm he hΓA (hFs a b) hmA k hx i
  unfold frameGradientSq
  refine (Finset.sum_le_sum fun i _ => hsq i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib]
  show _ = (∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) (k + 1) (fun y => fieldStrength e A y a b) x) +
    iteratedCovariantDerivNormSq e (associatedConnection ρ A) (k + 1 + 1) ψ x
  rw [sum_sq_norm_covariantDerivAlong_eq_normSq_succ e (associatedConnection ρ A) (k + 1) ψ x, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_sq_norm_covariantDerivAlong_eq_normSq_succ _ _ _ _ _
end

theorem exists_le_frameSumSecondDeriv_fieldSpinorJetNormSq (hLB : FrameSumSecondDerivRules) (hcomm : CovariantDerivCommutatorIdentities) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (k : ℕ)
    {ε C0F C0ψ : ℝ} (hε : 0 < ε) (hF0 : 0 ≤ C0F) (hψ0 : 0 ≤ C0ψ) : ∃ C1 : ℝ, 0 ≤ C1 ∧
    ∀ (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (ψ : RealFourSpace → W), e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
    ContDiffOn ℝ ∞ ψ U → (adjointConnection A).IsMetricOn U → (associatedConnection ρ A).IsMetricOn U → ∀ x ∈ U, ∀ t T : ℝ,
    0 ≤ t → t ≤ T → T ^ (2 * k + 6) ≤ t ^ (2 * k + 6) + fieldSpinorJetNormSq ρ e A ψ (k + 1) x →
    (∀ a b (I : Fin k → Fin 4),
      ‖iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b) x‖ ≤ t ^ (k + 2)) →
    (∀ I : Fin (k + 1) → Fin 4, ‖iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ x‖ ≤ t ^ (k + 2)) →
    (∀ a b (I : Fin k → Fin 4), ‖sumCovariantDerivSq e (adjointConnection A)
      (iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b)) x‖ ≤ C0F * T ^ (k + 4)) →
    (∀ I : Fin (k + 1) → Fin 4,
      ‖sumCovariantDerivSq e (associatedConnection ρ A) (iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ) x‖ ≤ C0ψ * T ^ (k + 4)) →
    (2 - ε) * fieldSpinorJetNormSq ρ e A ψ (k + 1) x - C1 * t ^ (2 * k + 6) ≤ frameSumSecondDeriv e (fieldSpinorJetNormSq ρ e A ψ k) x := by
  set M : ℝ := 2 * (16 * 4 ^ k * C0F + 4 ^ (k + 1) * C0ψ) with hMdef
  obtain ⟨C1, hC1, hY⟩ := exists_mul_pow_mul_pow_le k (M := M) (by positivity) hε
  refine ⟨C1, hC1, fun e U A ψ he hA hψs hmA hm0 x hx t T ht htT hTt hJF hJψ hbF hbψ => ?_⟩
  have hFs : ∀ i j, ContDiffOn ℝ ∞ (fun y => fieldStrength e A y i j) U := fun i j => contDiffOn_fieldStrength he hA i j
  have hΓA := contDiffOn_adjointConnection (r := r) (s := s) hA
  have hΓ0 := contDiffOn_associatedConnection ρ hA
  have hsF1 : ∀ i, ContDiffOn ℝ ∞
      (fun x => ∑ j, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y i j) x) U :=
    fun i => ContDiffOn.sum fun j _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs i j) k
  have hsF : ContDiffOn ℝ ∞
      (fun x => ∑ i, ∑ j, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y i j) x) U :=
    ContDiffOn.sum fun i _ => hsF1 i
  have hsΦ := contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓ0 hψs (k + 1)
  have hjs := fieldSpinorJetNormSq_def ρ e A ψ k
  have hlap : frameSumSecondDeriv e (fieldSpinorJetNormSq ρ e A ψ k) x =
      (∑ a, ∑ b, (2 * iteratedCovariantDerivNormSq e (adjointConnection A) (k + 1) (fun y => fieldStrength e A y a b) x +
        2 * ∑ I : Fin k → Fin 4,
        ⟪iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b) x,
          sumCovariantDerivSq e (adjointConnection A) (iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b)) x⟫)) +
      (2 * iteratedCovariantDerivNormSq e (associatedConnection ρ A) (k + 1 + 1) ψ x + 2 * ∑ I : Fin (k + 1) → Fin 4,
        ⟪iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ x,
          sumCovariantDerivSq e (associatedConnection ρ A) (iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ) x⟫) := by
    rw [hjs, ((hLB e U he).2.1 _ _ hsF hsΦ x hx).2,
      frameSumSecondDeriv_finset_sum hLB he _ _ (fun a _ => hsF1 a) hx, frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓ0 hψs hLB hm0 (k + 1) hx]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frameSumSecondDeriv_finset_sum hLB he _ _ (fun b _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) k) hx]
    exact Finset.sum_congr rfl fun b _ => frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) hLB hmA k hx
  have hSF := fun a b => neg_le_sum_inner_of_norm_le
    (fun I : Fin k → Fin 4 => iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b) x)
    (fun I => sumCovariantDerivSq e (adjointConnection A) (iteratedCovariantDerivAlong e (adjointConnection A) (List.ofFn I) (fun y => fieldStrength e A y a b)) x)
    (pow_nonneg ht (k + 2)) (fun I => hJF a b I) (fun I => hbF a b I)
  have hSΦ := neg_le_sum_inner_of_norm_le
    (fun I : Fin (k + 1) → Fin 4 => iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ x)
    (fun I => sumCovariantDerivSq e (associatedConnection ρ A) (iteratedCovariantDerivAlong e (associatedConnection ρ A) (List.ofFn I) ψ) x)
    (pow_nonneg ht (k + 2)) hJψ hbψ
  rw [hlap]
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hSF a b) two_pos.le))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSΦ two_pos.le)))
  have hh : fieldSpinorJetNormSq ρ e A ψ (k + 1) x =
      (∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) (k + 1) (fun y => fieldStrength e A y a b) x) +
      iteratedCovariantDerivNormSq e (associatedConnection ρ A) (k + 1 + 1) ψ x := rfl
  have hid : 2 * (16 * (4 ^ k * (t ^ (k + 2) * (C0F * T ^ (k + 4))))) +
      2 * (4 ^ (k + 1) * (t ^ (k + 2) * (C0ψ * T ^ (k + 4)))) =
      M * (t ^ (k + 2) * T ^ (k + 4)) := by rw [hMdef]; ring
  have hYt := hY t T _ ht htT hTt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

end FieldSpinorJetDensity
end MonopoleEquations
