import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedScaleExtensionDensity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace CompletedScaleEstimates
open InnerProductScale

theorem exists_nonneg_const_of_exists_le_mul {α : Type} (f : ℕ → α → ℝ) (g : α → ℝ) (hg : ∀ u, 0 ≤ g u)
    (h : ∃ C, ∀ n u, f n u ≤ C * g u) : ∃ C, 0 ≤ C ∧ ∀ n u, f n u ≤ C * g u := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun n u =>
    (hC n u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg u))⟩

theorem isBoundedLinear_mono_right (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k l : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (h : l ≤ k) : σ.IsBoundedLinear σ' j l P := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun u => (levelNorm_le_of_le hS σ' h (P u)).trans (hC u)⟩

end CompletedScaleEstimates
open CompletedScaleEstimates InnerProductScale

theorem mollifierWeakRegularity [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : MollifierWeakRegularity := by
  have hS : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  intro S _ _ σ S' _ _ σ' P Ps J Js J' Js' hinj hinj' hE hM k w h hw
  obtain ⟨Ce, hCe0, hCe⟩ := exists_norm_le_continuousExtension_add_inclusion hS σ σ' (hE.bounded_succ k) (hE.norm_succ_le k)
  obtain ⟨Cu, hCu0, hCu⟩ := exists_nonneg_const_of_exists_le_mul (fun n u => σ.levelNorm k (J n u)) (σ.levelNorm k) (levelNorm_nonneg σ k) (hM.norm_apply_le k)
  obtain ⟨Cu', hCu0', hCu'⟩ :=
    exists_nonneg_const_of_exists_le_mul (fun n u => σ'.levelNorm k (J' n u)) (σ'.levelNorm k) (levelNorm_nonneg σ' k) (hM.norm_target_apply_le k)
  obtain ⟨Cc, hCc0, hCc⟩ :=
    exists_nonneg_const_of_exists_le_mul (fun n u => σ'.levelNorm k (P (J n u) - J' n (P u))) (σ.levelNorm k) (levelNorm_nonneg σ k) (hM.norm_commutator_le k)
  obtain ⟨C0, hC00, hC0⟩ := exists_nonneg_const_of_exists_le_mul (fun n u => σ.levelNorm 0 (J n u)) (σ.levelNorm 0) (levelNorm_nonneg σ 0) (hM.norm_apply_le 0)
  have hJk1 : ∀ n, σ.IsBoundedLinear σ k (k + 1) (J n) := fun n => isBoundedLinear_of_le hS (hM.smoothing n (k + 1)) (Nat.zero_le k)
  have hJk0 : ∀ n, σ.IsBoundedLinear σ k 0 (J n) := fun n => isBoundedLinear_of_le hS (hM.smoothing n 0) (Nat.zero_le k)
  have hJ'kk : ∀ n, σ'.IsBoundedLinear σ' k k (J' n) := fun n => ⟨Cu', fun u => hCu' n u⟩
  have hPJ : ∀ n, σ.IsBoundedLinear σ' k k (P ∘ₗ J n) ∧
      σ.continuousExtension σ' k k (P ∘ₗ J n) = σ.continuousExtension σ' (k + 1) k P ∘L σ.continuousExtension σ k (k + 1) (J n) :=
    fun n => continuousExtension_comp hS σ σ σ' (hJk1 n) (hE.bounded_succ k)
  have hcommu : ∀ n u, σ'.levelNorm k ((P ∘ₗ J n - J' n ∘ₗ P) u) ≤ Cc * σ.levelNorm k u := fun n u => by
    simpa using hCc n u
  have hcomm : ∀ n, σ.IsBoundedLinear σ' k k (P ∘ₗ J n - J' n ∘ₗ P) := fun n => ⟨Cc, hcommu n⟩
  have hJ'P : ∀ n, P ∘ₗ J n + (-1 : ℝ) • (P ∘ₗ J n - J' n ∘ₗ P) = J' n ∘ₗ P := fun n => by
    ext u; simp
  have hlin : ∀ n, σ.IsBoundedLinear σ' k k (J' n ∘ₗ P) ∧ σ.continuousExtension σ' k k (J' n ∘ₗ P) =
      σ.continuousExtension σ' k k (P ∘ₗ J n) + (-1 : ℝ) • σ.continuousExtension σ' k k (P ∘ₗ J n - J' n ∘ₗ P) := fun n => by
    have := continuousExtension_add_smul hS σ σ' (-1) (hPJ n).1 (hcomm n)
    rw [hJ'P n] at this
    exact this
  have hkey : ∀ n, σ.continuousExtension σ' k k (J' n ∘ₗ P) w = σ'.continuousExtension σ' k k (J' n) h := by
    intro n
    apply (hI S' σ').1 hinj' k 0 (Nat.zero_le k)
    rw [inclusion_continuousExtension hS σ σ' (hlin n).1 (Nat.zero_le k), inclusion_continuousExtension hS σ' σ' (hJ'kk n) (Nat.zero_le k)]
    apply eq_of_forall_inner_toCompletedLevel_eq hS σ'
    intro v
    have hXY : ∀ u v, σ'.innerForm 0 ((J' n ∘ₗ P) u) v = σ.innerForm 0 u ((Ps ∘ₗ Js' n) v) := fun u v => by
      show σ'.innerForm 0 (J' n (P u)) v = σ.innerForm 0 u (Ps (Js' n v))
      rw [hM.inner_target_apply_eq_inner_adjoint, hE.inner_apply_eq_inner_adjoint]
    rw [inner_continuousExtension_toCompletedLevel_eq hS σ σ' hXY (isBoundedLinear_mono_right hS (hlin n).1 (Nat.zero_le k)) w v,
      inner_continuousExtension_toCompletedLevel_eq hS σ' σ' (hM.inner_target_apply_eq_inner_adjoint n) (isBoundedLinear_mono_right hS (hJ'kk n) (Nat.zero_le k)) h v]
    exact hw (Js' n v)
  set wn : ℕ → σ.CompletedLevel (k + 1) := fun n => σ.continuousExtension σ k (k + 1) (J n) w with hwn
  have hPw : ∀ n, σ.continuousExtension σ' (k + 1) k P (wn n) =
      σ.continuousExtension σ' k k (P ∘ₗ J n - J' n ∘ₗ P) w + σ'.continuousExtension σ' k k (J' n) h := by
    intro n
    have e1 : σ.continuousExtension σ' (k + 1) k P (wn n) = σ.continuousExtension σ' k k (P ∘ₗ J n) w := by
      rw [(hPJ n).2]; rfl
    have e2 : σ.continuousExtension σ' k k (J' n ∘ₗ P) w = σ.continuousExtension σ' k k (P ∘ₗ J n) w +
        (-1 : ℝ) • σ.continuousExtension σ' k k (P ∘ₗ J n - J' n ∘ₗ P) w := by
      rw [(hlin n).2]; rfl
    rw [← hkey n, e2, e1]
    module
  set R := Ce * (Cc * ‖w‖ + Cu' * ‖h‖ + Cu * ‖w‖) with hR
  have hbound : ∀ n, ‖wn n‖ ≤ R := by
    intro n
    have a1 : ‖σ.continuousExtension σ' (k + 1) k P (wn n)‖ ≤ Cc * ‖w‖ + Cu' * ‖h‖ := by
      rw [hPw n]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((σ.continuousExtension σ' k k _).le_opNorm w).trans (mul_le_mul_of_nonneg_right
          (norm_continuousExtension_le hS σ σ' _ hCc0 (hcommu n)) (norm_nonneg _))
      · exact ((σ'.continuousExtension σ' k k _).le_opNorm h).trans (mul_le_mul_of_nonneg_right
          (norm_continuousExtension_le hS σ' σ' _ hCu0' (hCu' n)) (norm_nonneg _))
    have a2 : ‖σ.inclusion (k + 1) k (wn n)‖ ≤ Cu * ‖w‖ := by
      rw [hwn, inclusion_continuousExtension hS σ σ (hJk1 n) (Nat.le_succ k)]
      exact ((σ.continuousExtension σ k k _).le_opNorm w).trans (mul_le_mul_of_nonneg_right
          (norm_continuousExtension_le hS σ σ _ hCu0 (hCu n)) (norm_nonneg _))
    exact (hCe (wn n)).trans (mul_le_mul_of_nonneg_left (by linarith) hCe0)
  have hconv : Tendsto (fun n => σ.inclusion (k + 1) 0 (wn n)) atTop (𝓝 (σ.inclusion k 0 w)) := by
    have e : (fun n => σ.inclusion (k + 1) 0 (wn n)) = fun n => σ.continuousExtension σ k 0 (J n) w :=
      funext fun n => inclusion_continuousExtension hS σ σ (hJk1 n) (Nat.zero_le _) w
    rw [e]
    refine tendsto_apply_of_norm_le_of_dense (fun n => σ.continuousExtension σ k 0 (J n)) (σ.inclusion k 0) C0 (fun n => ?_)
      (Set.range (σ.toCompletedLevel k)) (denseRange_toCompletedLevel hS σ k) ?_ w
    · exact norm_continuousExtension_le hS σ σ _ hC00 (fun u =>
        (hC0 n u).trans (mul_le_mul_of_nonneg_left (levelNorm_le_of_le hS σ (Nat.zero_le k) u) hC00))
    · rintro _ ⟨u, rfl⟩
      have e' : (fun n => σ.continuousExtension σ k 0 (J n) (σ.toCompletedLevel k u)) = fun n => σ.toCompletedLevel 0 (J n u) :=
        funext fun n => continuousExtension_toCompletedLevel hS σ σ (hJk0 n) u
      rw [e', inclusion_toCompletedLevel hS σ (Nat.zero_le k), tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [← map_sub, norm_toCompletedLevel hS]
      exact hM.tendsto_norm_apply_sub u
  have hcl := (hI S σ).2.2.2 (k + 1) 0 R (Nat.zero_le _)
  have hmem : σ.inclusion k 0 w ∈ σ.inclusion (k + 1) 0 '' Metric.closedBall 0 R :=
    hcl.mem_of_tendsto hconv (Filter.Eventually.of_forall fun n =>
      ⟨wn n, by simpa using hbound n, rfl⟩)
  obtain ⟨y, -, hy⟩ := hmem
  refine ⟨y, (hI S σ).1 hinj k 0 (Nat.zero_le k) ?_⟩
  exact (inclusion_continuousExtension hS σ σ (isBoundedLinear_id_of_le hS σ (Nat.le_succ k)) (Nat.zero_le k) y).trans hy

instance instFactMollifierWeakRegularity [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : Fact MollifierWeakRegularity :=
  ⟨mollifierWeakRegularity⟩

end MonopoleEquations
