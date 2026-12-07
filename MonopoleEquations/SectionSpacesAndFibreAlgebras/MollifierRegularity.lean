import MonopoleEquations.ThickenedFiniteIndexSystems.MollifierWeakRegularity
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
open CompletedScaleEstimates InnerProductScale

theorem strongRegularityOfMollifiers [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : StrongRegularityOfMollifiers := by
  have hS : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  intro S S' _ _ _ _ σ σ' P J Js J' Js' hinj hinj' hE hest hM k x y h
  obtain ⟨Ce, hCe0, hCe⟩ := exists_norm_le_continuousExtension_add_inclusion hS σ σ' (hE (k + 1)) (hest (k + 1))
  obtain ⟨Cu, hCu0, hCu⟩ :=
    exists_nonneg_const_of_exists_le_mul (fun n u => σ.levelNorm (k + 1) (J n u)) (σ.levelNorm (k + 1)) (levelNorm_nonneg σ (k + 1)) (hM.norm_apply_le (k + 1))
  obtain ⟨Cu', hCu0', hCu'⟩ := exists_nonneg_const_of_exists_le_mul (fun n u => σ'.levelNorm (k + 1) (J' n u)) (σ'.levelNorm (k + 1))
    (levelNorm_nonneg σ' (k + 1)) (hM.norm_target_apply_le (k + 1))
  obtain ⟨Ck', hCk0', hCk'⟩ :=
    exists_nonneg_const_of_exists_le_mul (fun n u => σ'.levelNorm k (J' n u)) (σ'.levelNorm k) (levelNorm_nonneg σ' k) (hM.norm_target_apply_le k)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_nonneg_const_of_exists_le_mul (fun n u => σ'.levelNorm (k + 1) (P (J n u) - J' n (P u)))
    (σ.levelNorm (k + 1)) (levelNorm_nonneg σ (k + 1)) (hM.norm_commutator_le (k + 1))
  obtain ⟨C0, hC00, hC0⟩ := exists_nonneg_const_of_exists_le_mul (fun n u => σ.levelNorm 0 (J n u)) (σ.levelNorm 0) (levelNorm_nonneg σ 0) (hM.norm_apply_le 0)
  have hJ2 : ∀ n, σ.IsBoundedLinear σ (k + 1) (k + 2) (J n) := fun n =>
    isBoundedLinear_of_le hS (hM.smoothing n (k + 2)) (Nat.zero_le _)
  have hJ0 : ∀ n, σ.IsBoundedLinear σ (k + 1) 0 (J n) := fun n => isBoundedLinear_of_le hS (hM.smoothing n 0) (Nat.zero_le _)
  have hJ'1 : ∀ n, σ'.IsBoundedLinear σ' (k + 1) (k + 1) (J' n) := fun n => ⟨Cu', fun u => hCu' n u⟩
  have hJ'0 : ∀ n, σ'.IsBoundedLinear σ' k k (J' n) := fun n => ⟨Ck', fun u => hCk' n u⟩
  have hPJ : ∀ n, σ.IsBoundedLinear σ' (k + 1) (k + 1) (P ∘ₗ J n) ∧
      σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n) =
        σ.continuousExtension σ' (k + 2) (k + 1) P ∘L σ.continuousExtension σ (k + 1) (k + 2) (J n) :=
    fun n => continuousExtension_comp hS σ σ σ' (hJ2 n) (hE (k + 1))
  have hcommu : ∀ n u, σ'.levelNorm (k + 1) ((P ∘ₗ J n - J' n ∘ₗ P) u) ≤ Cc * σ.levelNorm (k + 1) u :=
    fun n u => by simpa using hCc n u
  have hcomm : ∀ n, σ.IsBoundedLinear σ' (k + 1) (k + 1) (P ∘ₗ J n - J' n ∘ₗ P) := fun n => ⟨Cc, hcommu n⟩
  have hJ'P : ∀ n, P ∘ₗ J n + (-1 : ℝ) • (P ∘ₗ J n - J' n ∘ₗ P) = J' n ∘ₗ P := fun n => by
    ext u; simp
  have hlin : ∀ n, σ.IsBoundedLinear σ' (k + 1) (k + 1) (J' n ∘ₗ P) ∧ σ.continuousExtension σ' (k + 1) (k + 1) (J' n ∘ₗ P) =
      σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n) +
        (-1 : ℝ) • σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n - J' n ∘ₗ P) := fun n => by
    have := continuousExtension_add_smul hS σ σ' (-1) (hPJ n).1 (hcomm n)
    rw [hJ'P n] at this
    exact this
  have hkey : ∀ n, σ.continuousExtension σ' (k + 1) (k + 1) (J' n ∘ₗ P) x = σ'.continuousExtension σ' (k + 1) (k + 1) (J' n) y := by
    intro n
    apply (hI S' σ').1 hinj' (k + 1) k (Nat.le_succ k)
    rw [inclusion_continuousExtension hS σ σ' (hlin n).1 (Nat.le_succ k), inclusion_continuousExtension hS σ' σ' (hJ'1 n) (Nat.le_succ k),
      (continuousExtension_comp hS σ σ' σ' (hE k) (hJ'0 n)).2, ContinuousLinearMap.comp_apply, h,
      continuousExtension_inclusion hS σ' σ' (hJ'0 n) (Nat.le_succ k)]
  set xn : ℕ → σ.CompletedLevel (k + 2) := fun n => σ.continuousExtension σ (k + 1) (k + 2) (J n) x with hxn
  have hPx : ∀ n, σ.continuousExtension σ' (k + 2) (k + 1) P (xn n) =
      σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n - J' n ∘ₗ P) x + σ'.continuousExtension σ' (k + 1) (k + 1) (J' n) y := by
    intro n
    have e1 : σ.continuousExtension σ' (k + 2) (k + 1) P (xn n) = σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n) x := by
      rw [(hPJ n).2]; rfl
    have e2 : σ.continuousExtension σ' (k + 1) (k + 1) (J' n ∘ₗ P) x = σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n) x +
        (-1 : ℝ) • σ.continuousExtension σ' (k + 1) (k + 1) (P ∘ₗ J n - J' n ∘ₗ P) x := by
      rw [(hlin n).2]; rfl
    rw [← hkey n, e2, e1]
    module
  set R := Ce * (Cc * ‖x‖ + Cu' * ‖y‖ + Cu * ‖x‖) with hR
  have hbound : ∀ n, ‖xn n‖ ≤ R := by
    intro n
    have a1 : ‖σ.continuousExtension σ' (k + 2) (k + 1) P (xn n)‖ ≤ Cc * ‖x‖ + Cu' * ‖y‖ := by
      rw [hPx n]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((σ.continuousExtension σ' (k + 1) (k + 1) _).le_opNorm x).trans (mul_le_mul_of_nonneg_right
          (norm_continuousExtension_le hS σ σ' _ hCc0 (hcommu n)) (norm_nonneg _))
      · exact ((σ'.continuousExtension σ' (k + 1) (k + 1) _).le_opNorm y).trans (mul_le_mul_of_nonneg_right
          (norm_continuousExtension_le hS σ' σ' _ hCu0' (hCu' n)) (norm_nonneg _))
    have a2 : ‖σ.inclusion (k + 2) (k + 1) (xn n)‖ ≤ Cu * ‖x‖ := by
      rw [hxn, inclusion_continuousExtension hS σ σ (hJ2 n) (Nat.le_succ (k + 1))]
      exact ((σ.continuousExtension σ (k + 1) (k + 1) _).le_opNorm x).trans (mul_le_mul_of_nonneg_right
          (norm_continuousExtension_le hS σ σ _ hCu0 (hCu n)) (norm_nonneg _))
    exact (hCe (xn n)).trans (mul_le_mul_of_nonneg_left (by linarith) hCe0)
  have hconv : Tendsto (fun n => σ.inclusion (k + 2) 0 (xn n)) atTop (𝓝 (σ.inclusion (k + 1) 0 x)) := by
    have e : (fun n => σ.inclusion (k + 2) 0 (xn n)) = fun n => σ.continuousExtension σ (k + 1) 0 (J n) x :=
      funext fun n => inclusion_continuousExtension hS σ σ (hJ2 n) (Nat.zero_le _) x
    rw [e]
    refine tendsto_apply_of_norm_le_of_dense (fun n => σ.continuousExtension σ (k + 1) 0 (J n)) (σ.inclusion (k + 1) 0) C0 (fun n => ?_)
      (Set.range (σ.toCompletedLevel (k + 1))) (denseRange_toCompletedLevel hS σ (k + 1)) ?_ x
    · exact norm_continuousExtension_le hS σ σ _ hC00 (fun u =>
        (hC0 n u).trans (mul_le_mul_of_nonneg_left (levelNorm_le_of_le hS σ (Nat.zero_le _) u) hC00))
    · rintro _ ⟨u, rfl⟩
      have e' : (fun n => σ.continuousExtension σ (k + 1) 0 (J n) (σ.toCompletedLevel (k + 1) u)) = fun n => σ.toCompletedLevel 0 (J n u) :=
        funext fun n => continuousExtension_toCompletedLevel hS σ σ (hJ0 n) u
      rw [e', inclusion_toCompletedLevel hS σ (Nat.zero_le _), tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [← map_sub, norm_toCompletedLevel hS]
      exact hM.tendsto_norm_apply_sub u
  have hcl := (hI S σ).2.2.2 (k + 2) 0 R (Nat.zero_le _)
  have hmem : σ.inclusion (k + 1) 0 x ∈ σ.inclusion (k + 2) 0 '' Metric.closedBall 0 R :=
    hcl.mem_of_tendsto hconv (Filter.Eventually.of_forall fun n =>
      ⟨xn n, by simpa using hbound n, rfl⟩)
  obtain ⟨z, -, hz⟩ := hmem
  refine ⟨z, (hI S σ).1 hinj (k + 1) 0 (Nat.zero_le _) ?_⟩
  exact (inclusion_continuousExtension hS σ σ (isBoundedLinear_id_of_le hS σ (Nat.le_succ (k + 1))) (Nat.zero_le _) z).trans hz

instance instFactMollifierRegularity [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : Fact StrongRegularityOfMollifiers :=
  ⟨strongRegularityOfMollifiers⟩

end MonopoleEquations
