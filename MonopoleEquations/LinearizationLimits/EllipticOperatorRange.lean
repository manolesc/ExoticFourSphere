import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ScaleOperatorRange

section
variable {S' : Type} [AddCommGroup S'] [Module ℝ S'] (B : S' →ₗ[ℝ] S' →ₗ[ℝ] ℝ)
  (R N : Submodule ℝ S') [FiniteDimensional ℝ N]

theorem eq_top_of_range_le_of_orthogonal_eq_zero (hc : IsCompl R N) (ho : ∀ r ∈ R, ∀ n ∈ N, B n r = 0) (E : Submodule ℝ S')
    (hRE : R ≤ E) (hperp : ∀ y, (∀ e ∈ E, B y e = 0) → y = 0) : E = ⊤ := by
  by_contra hE
  have hNE : ¬ N ≤ E := fun h => hE (eq_top_iff.2 (hc.sup_eq_top ▸ sup_le hRE h))
  set M : Submodule ℝ S' := E ⊓ N with hM
  have hMN : M < N := lt_of_le_of_ne inf_le_right (fun h => hNE (h ▸ inf_le_left))
  have : FiniteDimensional ℝ M := Submodule.finiteDimensional_of_le (inf_le_right : M ≤ N)
  have hlt := Submodule.finrank_lt_finrank_of_lt hMN
  let φ : N →ₗ[ℝ] (M →ₗ[ℝ] ℝ) := (B.compl₂ M.subtype) ∘ₗ N.subtype
  have hφ : ¬ Function.Injective φ := by
    intro hi
    have h1 := LinearMap.finrank_le_finrank_of_injective hi
    have h2 : Module.finrank ℝ (M →ₗ[ℝ] ℝ) = Module.finrank ℝ M := Subspace.dual_finrank_eq
    omega
  rw [← LinearMap.ker_eq_bot] at hφ
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hφ
  apply hy0
  have := hperp (y : S') (by
    intro e he
    have heT : e ∈ R ⊔ N := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨r, hr, n, hn, rfl⟩ := Submodule.mem_sup.1 heT
    have hnE : n ∈ E := by
      have : n = (r + n) - r := by abel
      rw [this]; exact E.sub_mem he (hRE hr)
    have h0 : φ y ⟨n, hnE, hn⟩ = 0 := by rw [LinearMap.mem_ker.1 hy]; rfl
    rw [map_add, ho r hr y y.2, zero_add]
    exact h0)
  exact Subtype.ext this

theorem exists_finset_sup_span_eq_top (hc : IsCompl R N) (ho : ∀ r ∈ R, ∀ n ∈ N, B n r = 0) (E : Submodule ℝ S')
    (hRE : R ≤ E) (A : Set S')
    (hperp : ∀ y, (∀ e ∈ E, B y e = 0) → (∀ a ∈ A, B y a = 0) → y = 0) :
    ∃ F : Finset S', (↑F : Set S') ⊆ A ∧ E ⊔ Submodule.span ℝ (↑F : Set S') = ⊤ := by
  classical
  let G : Finset S' → Submodule ℝ S' := fun F => E ⊔ Submodule.span ℝ (↑F : Set S')
  let r : Finset S' → ℕ := fun F => Module.finrank ℝ (↥(G F ⊓ N))
  have hrle : ∀ F, r F ≤ Module.finrank ℝ N := fun F =>
    Submodule.finrank_mono (inf_le_right : G F ⊓ N ≤ N)
  have step : ∀ F : Finset S', (↑F : Set S') ⊆ A → G F ≠ ⊤ →
      ∃ F' : Finset S', (↑F' : Set S') ⊆ A ∧ r F < r F' := by
    intro F hF hG
    have hy : ¬ ∀ y, (∀ e ∈ G F, B y e = 0) → y = 0 := fun h =>
      hG (eq_top_of_range_le_of_orthogonal_eq_zero B R N hc ho (G F) (hRE.trans le_sup_left) h)
    push Not at hy
    obtain ⟨y, hyG, hy0⟩ := hy
    have hyE : ∀ e ∈ E, B y e = 0 := fun e he => hyG e (Submodule.mem_sup_left he)
    have ha : ¬ ∀ a ∈ A, B y a = 0 := fun h => hy0 (hperp y hyE h)
    push Not at ha
    obtain ⟨a, haA, hya⟩ := ha
    refine ⟨insert a F, ?_, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset haA hF
    have hle : G F ≤ G (insert a F) :=
      sup_le_sup_left (Submodule.span_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)) _
    have haT : a ∈ R ⊔ N := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨p, hp, n, hn, hpn⟩ := Submodule.mem_sup.1 haT
    have hnG' : n ∈ G (insert a F) := by
      have h1 : a ∈ G (insert a F) := Submodule.mem_sup_right
        (Submodule.subset_span (by simp))
      have : n = a - p := by rw [← hpn]; abel
      rw [this]; exact (G _).sub_mem h1 (Submodule.mem_sup_left (hRE hp))
    have hnG : n ∉ G F := by
      intro h
      have h1 := hyG n h
      have h2 : B y a = B y p + B y n := by rw [← hpn, map_add]
      have h3 : B y p = 0 := hyE p (hRE hp)
      exact hya (by rw [h2, h3, h1, add_zero])
    have hlt : G F ⊓ N < G (insert a F) ⊓ N := by
      refine lt_of_le_of_ne (inf_le_inf_right _ hle) (fun h => hnG ?_)
      have : n ∈ G (insert a F) ⊓ N := ⟨hnG', hn⟩
      rw [← h] at this; exact this.1
    have : FiniteDimensional ℝ ↥(G (insert a F) ⊓ N) :=
      Submodule.finiteDimensional_of_le (inf_le_right : G (insert a F) ⊓ N ≤ N)
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have main : ∀ d, ∀ F : Finset S', (↑F : Set S') ⊆ A → Module.finrank ℝ N - r F = d →
      ∃ F : Finset S', (↑F : Set S') ⊆ A ∧ G F = ⊤ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro F hF hd
      by_cases hG : G F = ⊤
      · exact ⟨F, hF, hG⟩
      obtain ⟨F', hF', hlt⟩ := step F hF hG
      have := hrle F'
      exact ih _ (by omega) F' hF' rfl
  exact main _ ∅ (by simp) rfl

end
section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem inner_eq_zero_of_mem_ker_of_mem_range (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S)
    (hadj : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v)) :
    ∀ r ∈ LinearMap.range P, ∀ n ∈ LinearMap.ker Ps, σ'.innerForm 0 n r = 0 := by
  rintro r ⟨u, rfl⟩ n hn
  rw [σ'.inner_symm 0 n (P u), hadj, LinearMap.mem_ker.1 hn, map_zero]

theorem levelNorm_eq_norm (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k u = ‖(show σ.Level k from u)‖ := rfl

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_zero (σ : InnerProductScale S) (k : ℕ) : σ.levelNorm k 0 = 0 := by simp [InnerProductScale.levelNorm]

theorem levelNorm_add_le (σ : InnerProductScale S) (k : ℕ) (u v : S) : σ.levelNorm k (u + v) ≤ σ.levelNorm k u + σ.levelNorm k v := by
  rw [levelNorm_eq_norm, levelNorm_eq_norm, levelNorm_eq_norm]
  exact norm_add_le (show σ.Level k from u) (show σ.Level k from v)

theorem levelNorm_sub_le (σ : InnerProductScale S) (k : ℕ) (u v : S) : σ.levelNorm k (u - v) ≤ σ.levelNorm k u + σ.levelNorm k v := by
  rw [levelNorm_eq_norm, levelNorm_eq_norm, levelNorm_eq_norm]
  exact norm_sub_le (show σ.Level k from u) (show σ.Level k from v)

theorem levelNorm_smul (σ : InnerProductScale S) (k : ℕ) (c : ℝ) (u : S) : σ.levelNorm k (c • u) = |c| * σ.levelNorm k u := by
  rw [levelNorm_eq_norm, levelNorm_eq_norm, ← Real.norm_eq_abs]
  exact norm_smul c (show σ.Level k from u)

theorem isBoundedLinear_add_and_sub (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (K K' : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k K) (h' : σ.IsBoundedLinear σ' j k K') :
    σ.IsBoundedLinear σ' j k (K + K') ∧ σ.IsBoundedLinear σ' j k (K - K') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨⟨C + C', fun u => ?_⟩, ⟨C + C', fun u => ?_⟩⟩
  · rw [LinearMap.add_apply, add_mul]
    exact (levelNorm_add_le σ' k _ _).trans (add_le_add (hC u) (hC' u))
  · rw [LinearMap.sub_apply, add_mul]
    exact (levelNorm_sub_le σ' k _ _).trans (add_le_add (hC u) (hC' u))

theorem isBoundedLinear_smul (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (K : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k K) (c : ℝ) : σ.IsBoundedLinear σ' j k (c • K) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|c| * C, fun u => ?_⟩
  rw [LinearMap.smul_apply, levelNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem isBoundedLinear_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ) (K : S →ₗ[ℝ] S')
    (R : S' →ₗ[ℝ] S'') (h : σ.IsBoundedLinear σ' i j K) (h' : σ'.IsBoundedLinear σ'' j k R) : σ.IsBoundedLinear σ'' i k (R ∘ₗ K) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨max D 0 * C, fun u => ?_⟩
  rw [LinearMap.comp_apply, mul_assoc]
  calc σ''.levelNorm k (R (K u)) ≤ D * σ'.levelNorm j (K u) := hD _
    _ ≤ max D 0 * σ'.levelNorm j (K u) := mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _)
    _ ≤ max D 0 * (C * σ.levelNorm i u) := mul_le_mul_of_nonneg_left (hC u) (le_max_right _ _)

theorem isBoundedLinear_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) : σ.IsBoundedLinear σ' j k 0 :=
  ⟨0, fun u => by simp [levelNorm_zero]⟩

theorem isBoundedLinear_id (σ : InnerProductScale S) (k : ℕ) : σ.IsBoundedLinear σ k k LinearMap.id :=
  ⟨1, fun u => by simp⟩

end
end ScaleOperatorRange

theorem submodule_ge_elliptic_range_eq_top [Fact EllipticRangeKernelDecomposition] : SubmoduleGeEllipticRangeEqTop := by
  intro S _ _ σ S' _ _ σ' P Ps hσ hσ' hE E hRE
  have h1 := (Fact.out : EllipticRangeKernelDecomposition) S σ S' σ' P Ps hσ hσ' hE
  have h2 := (Fact.out : EllipticRangeKernelDecomposition) S' σ' S σ Ps P hσ' hσ ⟨hE.adjoint_overdetermined_elliptic, hE.overdetermined_elliptic⟩
  have : FiniteDimensional ℝ (LinearMap.ker Ps) := h2.2.1
  have ho := ScaleOperatorRange.inner_eq_zero_of_mem_ker_of_mem_range σ σ' P Ps hE.overdetermined_elliptic.inner_apply_eq_inner_adjoint
  exact ⟨ScaleOperatorRange.eq_top_of_range_le_of_orthogonal_eq_zero (σ'.innerForm 0) _ _ h1.2.2.1 ho E hRE,
    fun A hA => ScaleOperatorRange.exists_finset_sup_span_eq_top (σ'.innerForm 0) _ _ h1.2.2.1 ho E hRE A hA⟩

instance instFactSubmoduleGeEllipticRangeEqTop [Fact EllipticRangeKernelDecomposition] : Fact SubmoduleGeEllipticRangeEqTop := ⟨submodule_ge_elliptic_range_eq_top⟩

theorem order_zero_operator_calculus : OrderZeroOperatorCalculus := by
  intro S _ _ σ S' _ _ σ' K Ks hK
  refine ⟨⟨fun u v => (σ.inner_symm 0 _ _).trans ((hK.inner_apply_eq_inner_adjoint v u).symm.trans (σ'.inner_symm 0 _ _)), hK.adjoint_bounded, hK.bounded⟩,
    ⟨fun u v => by simp, fun k => ScaleOperatorRange.isBoundedLinear_zero _ _ _ _, fun k => ScaleOperatorRange.isBoundedLinear_zero _ _ _ _⟩,
    ⟨fun u v => rfl, fun k => ScaleOperatorRange.isBoundedLinear_id _ _, fun k => ScaleOperatorRange.isBoundedLinear_id _ _⟩,
    fun c => ⟨fun u v => by simp [hK.inner_apply_eq_inner_adjoint], fun k => ScaleOperatorRange.isBoundedLinear_smul _ _ _ _ _ (hK.bounded k) c,
      fun k => ScaleOperatorRange.isBoundedLinear_smul _ _ _ _ _ (hK.adjoint_bounded k) c⟩, ?_, ?_⟩
  · intro K' Ks' hK'
    refine ⟨⟨fun u v => ?_, fun k => (ScaleOperatorRange.isBoundedLinear_add_and_sub _ _ _ _ _ _ (hK.bounded k) (hK'.bounded k)).1,
      fun k => (ScaleOperatorRange.isBoundedLinear_add_and_sub _ _ _ _ _ _ (hK.adjoint_bounded k) (hK'.adjoint_bounded k)).1⟩,
      ⟨fun u v => ?_, fun k => (ScaleOperatorRange.isBoundedLinear_add_and_sub _ _ _ _ _ _ (hK.bounded k) (hK'.bounded k)).2,
      fun k => (ScaleOperatorRange.isBoundedLinear_add_and_sub _ _ _ _ _ _ (hK.adjoint_bounded k) (hK'.adjoint_bounded k)).2⟩⟩
    · simp [hK.inner_apply_eq_inner_adjoint, hK'.inner_apply_eq_inner_adjoint]
    · simp [hK.inner_apply_eq_inner_adjoint, hK'.inner_apply_eq_inner_adjoint]
  · intro S'' _ _ σ'' R Rs hR
    exact ⟨fun u v => by simp [hR.inner_apply_eq_inner_adjoint, hK.inner_apply_eq_inner_adjoint],
      fun k => ScaleOperatorRange.isBoundedLinear_comp _ _ _ _ _ _ _ _ (hK.bounded k) (hR.bounded k),
      fun k => ScaleOperatorRange.isBoundedLinear_comp _ _ _ _ _ _ _ _ (hR.adjoint_bounded k) (hK.adjoint_bounded k)⟩

instance instFactZerothOrderOperatorAlgebra : Fact OrderZeroOperatorCalculus := ⟨order_zero_operator_calculus⟩

end MonopoleEquations
