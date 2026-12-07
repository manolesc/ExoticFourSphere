import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology ContDiff RealInnerProductSpace
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoordinateScaleExistence

def basisTuple {j : ℕ} (I : Fin j → Fin 4) : Fin j → RealFourSpace := fun i => EuclideanSpace.single (I i) (1 : ℝ)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def basisSqNormSum {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) : ℝ :=
  ∑ I : Fin j → Fin 4, ‖M (basisTuple I)‖ ^ 2

theorem basisSqNormSum_nonneg {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) : 0 ≤ basisSqNormSum M :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem card_fin_four_tuples (j : ℕ) : (Finset.univ : Finset (Fin j → Fin 4)).card = 4 ^ j := by
  simp [Finset.card_univ]

theorem basisSqNormSum_le {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) :
    basisSqNormSum M ≤ 4 ^ j * ‖M‖ ^ 2 := by
  have h1 : ∀ I : Fin j → Fin 4, ‖M (basisTuple I)‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    intro I
    have h := M.le_opNorm (basisTuple I)
    simp only [basisTuple, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  calc basisSqNormSum M ≤ ∑ _I : Fin j → Fin 4, ‖M‖ ^ 2 := Finset.sum_le_sum fun I _ => h1 I
    _ = 4 ^ j * ‖M‖ ^ 2 := by rw [Finset.sum_const, card_fin_four_tuples, nsmul_eq_mul]; push_cast; ring

theorem eq_sum_smul_single (v : RealFourSpace) : v = ∑ k : Fin 4, v k • EuclideanSpace.single k (1 : ℝ) := by
  have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  simpa [EuclideanSpace.basisFun_apply] using this.symm

theorem norm_le_sum_norm_basisTuple {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) :
    ‖M‖ ≤ ∑ I : Fin j → Fin 4, ‖M (basisTuple I)‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun i => ∑ k : Fin 4, v i k • EuclideanSpace.single k (1 : ℝ) := by
    funext i; exact eq_sum_smul_single (v i)
  have hexp : M v = ∑ r : Fin j → Fin 4, (∏ i, v i (r i)) • M (basisTuple r) := by
    conv_lhs => rw [hv]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact M.map_smul_univ (fun i => v i (r i)) (basisTuple r)
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (r i)

theorem norm_sq_le_basisSqNormSum {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) :
    ‖M‖ ^ 2 ≤ 4 ^ j * basisSqNormSum M := by
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun I : Fin j → Fin 4 => ‖M (basisTuple I)‖)
  rw [card_fin_four_tuples] at h2
  calc ‖M‖ ^ 2 ≤ (∑ I, ‖M (basisTuple I)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_sum_norm_basisTuple M) 2
    _ ≤ _ := h2
    _ = 4 ^ j * basisSqNormSum M := by simp [basisSqNormSum]

def jetSqNormSum (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), basisSqNormSum (iteratedFDeriv ℝ j f x)

def jetInner (k : ℕ) (f g : RealFourSpace → W) (x : RealFourSpace) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ I : Fin j → Fin 4,
    ⟪iteratedFDeriv ℝ j f x (basisTuple I), iteratedFDeriv ℝ j g x (basisTuple I)⟫

theorem jetSqNormSum_nonneg (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ jetSqNormSum k f x :=
  Finset.sum_nonneg fun _ _ => basisSqNormSum_nonneg _

theorem zero_le_jetNormSq (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetInner_self (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : jetInner k f f x = jetSqNormSum k f x := by
  simp only [jetInner, jetSqNormSum, basisSqNormSum, real_inner_self_eq_norm_sq]

theorem jetInner_comm (k : ℕ) (f g : RealFourSpace → W) (x : RealFourSpace) : jetInner k f g x = jetInner k g f x := by
  simp only [jetInner]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => real_inner_comm _ _

theorem four_pow_le_four_pow_of_mem_range {j k : ℕ} (hj : j ∈ Finset.range (k + 1)) : (4 : ℝ) ^ j ≤ 4 ^ k :=
  pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

theorem jetSqNormSum_le_four_pow_mul_jetNormSq (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : jetSqNormSum k f x ≤ 4 ^ k * jetNormSq k f x := by
  rw [jetSqNormSum, jetNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => (basisSqNormSum_le _).trans ?_
  exact mul_le_mul_of_nonneg_right (four_pow_le_four_pow_of_mem_range hj) (sq_nonneg _)

theorem jetNormSq_le_four_pow_mul_jetSqNormSum (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : jetNormSq k f x ≤ 4 ^ k * jetSqNormSum k f x := by
  rw [jetSqNormSum, jetNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => (norm_sq_le_basisSqNormSum _).trans ?_
  exact mul_le_mul_of_nonneg_right (four_pow_le_four_pow_of_mem_range hj) (basisSqNormSum_nonneg _)

theorem jetSqNormSum_le_jetSqNormSum_succ (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : jetSqNormSum k f x ≤ jetSqNormSum (k + 1) f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => basisSqNormSum_nonneg _

theorem jetNormSq_zero (f : RealFourSpace → W) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem norm_sq_le_jetNormSq (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : ‖f x‖ ^ 2 ≤ jetNormSq k f x := by
  rw [← jetNormSq_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => sq_nonneg _

end CoordinateScaleExistence
end MonopoleEquations
