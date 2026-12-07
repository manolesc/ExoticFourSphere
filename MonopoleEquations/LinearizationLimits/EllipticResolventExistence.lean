import MonopoleEquations.LinearizationLimits.CompletedScaleNorms
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open InnerProductScale CompletedScaleNorms

theorem existsEllipticResolvent [Fact OperatorTimesAdjointHypoelliptic] [Fact HypoellipticLowerOrderPerturbation] [Fact HypoellipticConsequences] [Fact ContinuousExtensionProperties] :
    ExistsEllipticResolvent := by
  intro S _ _ σ S' _ _ σ' P Ps m hσ hσ' ell hm
  have hadj : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v) := ell.overdetermined_elliptic.inner_apply_eq_inner_adjoint
  obtain ⟨A, hA⟩ : ∃ A : S →ₗ[ℝ] S, A = m • LinearMap.id + Ps ∘ₗ P := ⟨_, rfl⟩
  have hAu : ∀ u, A u = m • u + Ps (P u) := fun u => by rw [hA]; simp
  obtain ⟨hL, hLi⟩ := hasEllipticRegularity_adjoint_comp_and_index_eq_zero σ σ' P Ps hσ hσ' ell
  have hadd := (Fact.out : HypoellipticLowerOrderPerturbation) S σ S σ 1 (Ps ∘ₗ P) (m • LinearMap.id) hσ hσ hL
    (fun k => isBoundedLinear_smul_id σ m k)
  have hHA : InnerProductScale.HasEllipticRegularity σ σ 2 A := by rw [hA, add_comm]; exact hadd.1
  have hind : algebraicIndex A = 0 := by rw [hA, add_comm, hadd.2.1, hLi]
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 := inner_smul_add_adjoint_comp_self σ σ' P Ps hadj m u
    rw [← hAu, hu] at h1
    simp only [map_zero, LinearMap.zero_apply] at h1
    have h2 : m * σ.innerForm 0 u u = 0 := by
      linarith [mul_nonneg hm.le (σ.inner_zero_self_nonneg u), σ'.inner_zero_self_nonneg (P u)]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hm.ne'
    · exact σ.eq_zero_of_inner_self_eq_zero u h
  have hs := (Fact.out : HypoellipticConsequences) S σ S σ 2 A hσ hσ hHA
  have hsurj : Function.Surjective A := by
    have : FiniteDimensional ℝ (S ⧸ LinearMap.range A) := hs.2.2.1
    have : Subsingleton (LinearMap.ker A) :=
      ⟨fun a b => Subtype.ext (hinj (by rw [LinearMap.mem_ker.1 a.2, LinearMap.mem_ker.1 b.2]))⟩
    have hk : Module.finrank ℝ (LinearMap.ker A) = 0 := Module.finrank_zero_of_subsingleton
    have hq : Module.finrank ℝ (S ⧸ LinearMap.range A) = 0 := by
      have := hind; unfold InnerProductScale.algebraicIndex at this; rw [hk] at this; omega
    have : Subsingleton (S ⧸ LinearMap.range A) := Module.finrank_zero_iff.1 hq
    rw [← LinearMap.range_eq_top]; exact Submodule.Quotient.subsingleton_iff.1 this
  obtain ⟨T, hTA, hAT⟩ : ∃ T : S →ₗ[ℝ] S, (∀ u, T (A u) = u) ∧ ∀ f, A (T f) = f :=
    ⟨(LinearEquiv.ofBijective A ⟨hinj, hsurj⟩).symm.toLinearMap,
      fun u => (LinearEquiv.ofBijective A ⟨hinj, hsurj⟩).symm_apply_apply u,
      fun f => (LinearEquiv.ofBijective A ⟨hinj, hsurj⟩).apply_symm_apply f⟩
  have hTb : ∀ k, σ.IsBoundedLinear σ k (k + 2) T := by
    intro k
    obtain ⟨e, he⟩ := (hs.2.2.2.1 k).2 ⟨hinj, hsurj⟩
    refine ⟨‖(e.symm : σ.CompletedLevel k →L[ℝ] σ.CompletedLevel (k + 2))‖, fun f => ?_⟩
    have h1 : e.symm (σ.toCompletedLevel k f) = σ.toCompletedLevel (k + 2) (T f) := by
      apply e.injective
      rw [e.apply_symm_apply, ← ContinuousLinearEquiv.coe_coe, he, continuousExtension_toCompletedLevel σ σ (hHA.isBoundedLinear k), hAT]
    rw [← norm_toCompletedLevel, ← norm_toCompletedLevel, ← h1]
    exact (e.symm : σ.CompletedLevel k →L[ℝ] σ.CompletedLevel (k + 2)).le_opNorm _
  have hTadj : ∀ u v, σ.innerForm 0 (T u) v = σ.innerForm 0 u (T v) := by
    intro u v
    have h := inner_smul_add_adjoint_comp_symm σ σ' P Ps hadj m (T u) (T v)
    rw [← hAu, ← hAu, hAT, hAT] at h
    exact h.symm
  have hTk : ∀ k, σ.IsBoundedLinear σ k k T := fun k => by
    obtain ⟨C, -, hC⟩ := exists_nonneg_bound_of_isBoundedLinear σ σ (hTb k)
    exact ⟨C, fun u => (levelNorm_mono σ (by omega) _).trans (hC u)⟩
  have hcomp : ∀ k, σ.IsBoundedLinear σ' k k (P ∘ₗ T) := fun k => by
    obtain ⟨C1, h1c, h1⟩ := exists_nonneg_bound_of_isBoundedLinear σ σ' (ell.overdetermined_elliptic.bounded_succ k)
    obtain ⟨C2, -, h2⟩ := exists_nonneg_bound_of_isBoundedLinear σ σ (hTb k)
    refine ⟨C1 * C2, fun u => ?_⟩
    simp only [LinearMap.comp_apply]
    calc σ'.levelNorm k (P (T u)) ≤ C1 * σ.levelNorm (k + 1) (T u) := h1 _
      _ ≤ C1 * σ.levelNorm (k + 2) (T u) := mul_le_mul_of_nonneg_left (levelNorm_mono σ (by omega) _) h1c
      _ ≤ C1 * (C2 * σ.levelNorm k u) := mul_le_mul_of_nonneg_left (h2 _) h1c
      _ = C1 * C2 * σ.levelNorm k u := by ring
  have hTPsadj : ∀ u v, σ.innerForm 0 (T (Ps u)) v = σ'.innerForm 0 u (P (T v)) := by
    intro u v
    linarith [hTadj (Ps u) v, σ.inner_symm 0 (Ps u) (T v), hadj (T v) u, σ'.inner_symm 0 (P (T v)) u]
  have hTPs : ∀ k, σ'.IsBoundedLinear σ k k (T ∘ₗ Ps) := by
    intro k
    cases k with
    | zero =>
      obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_isBoundedLinear σ σ' (hcomp 0)
      refine ⟨C, fun v => ?_⟩
      simp only [LinearMap.comp_apply]
      set w := T (Ps v) with hw
      have h1 : σ.levelNorm 0 w ^ 2 ≤ σ'.levelNorm 0 v * (C * σ.levelNorm 0 w) := by
        rw [levelNorm_sq]
        calc σ.innerForm 0 w w = σ'.innerForm 0 v (P (T w)) := hTPsadj v w
          _ ≤ σ'.levelNorm 0 v * σ'.levelNorm 0 (P (T w)) := inner_le_levelNorm_mul_levelNorm σ' _ _
          _ ≤ σ'.levelNorm 0 v * (C * σ.levelNorm 0 w) :=
            mul_le_mul_of_nonneg_left (hC w) (levelNorm_nonneg σ' 0 v)
      by_contra hlt
      push Not at hlt
      have hx : 0 < σ.levelNorm 0 w := lt_of_le_of_lt (mul_nonneg hC0 (levelNorm_nonneg σ' 0 v)) hlt
      nlinarith [mul_lt_mul_of_pos_right hlt hx]
    | succ k =>
      obtain ⟨C1, h1c, h1⟩ := exists_nonneg_bound_of_isBoundedLinear σ' σ (ell.adjoint_overdetermined_elliptic.bounded_succ k)
      obtain ⟨C2, h2c, h2⟩ := exists_nonneg_bound_of_isBoundedLinear σ σ (hTb k)
      refine ⟨C2 * C1, fun v => ?_⟩
      simp only [LinearMap.comp_apply]
      calc σ.levelNorm (k + 1) (T (Ps v)) ≤ σ.levelNorm (k + 2) (T (Ps v)) := levelNorm_mono σ (by omega) _
        _ ≤ C2 * σ.levelNorm k (Ps v) := h2 _
        _ ≤ C2 * (C1 * σ'.levelNorm (k + 1) v) := mul_le_mul_of_nonneg_left (h1 _) h2c
        _ = C2 * C1 * σ'.levelNorm (k + 1) v := by ring
  refine ⟨hA ▸ hHA, T, fun u => by rw [← hAu, hTA], fun f => by rw [← hAu, hAT], hTb,
    ⟨hTadj, hTk, hTk⟩, ⟨fun u v => hTPsadj u v, hTPs, hcomp⟩, fun f => ?_⟩
  have h1 := inner_smul_add_adjoint_comp_self σ σ' P Ps hadj m (T f)
  rw [← hAu, hAT, ← levelNorm_sq, ← levelNorm_sq] at h1
  have h2 := inner_le_levelNorm_mul_levelNorm σ f (T f)
  have hx := levelNorm_nonneg σ 0 (T f)
  have hF := levelNorm_nonneg σ 0 f
  have hkey : m * σ.levelNorm 0 (T f) ^ 2 + σ'.levelNorm 0 (P (T f)) ^ 2 ≤ σ.levelNorm 0 f * σ.levelNorm 0 (T f) := by
    linarith
  have hb1 : m * σ.levelNorm 0 (T f) ≤ σ.levelNorm 0 f := by
    by_contra hlt
    push Not at hlt
    have hxp : 0 < σ.levelNorm 0 (T f) := by
      by_contra h0; push Not at h0
      have : σ.levelNorm 0 (T f) = 0 := le_antisymm h0 hx
      rw [this, mul_zero] at hlt; linarith
    nlinarith [mul_lt_mul_of_pos_right hlt hxp, sq_nonneg (σ'.levelNorm 0 (P (T f)))]
  refine ⟨hb1, ?_⟩
  nlinarith [sq_nonneg (σ.levelNorm 0 f - 2 * (m * σ.levelNorm 0 (T f))), mul_le_mul_of_nonneg_left hkey hm.le,
    sq_nonneg (σ.levelNorm 0 f)]

instance instFactExistsResolventHypoelliptic
    [Fact OperatorTimesAdjointHypoelliptic] [Fact HypoellipticLowerOrderPerturbation] [Fact HypoellipticConsequences] [Fact ContinuousExtensionProperties] : Fact ExistsEllipticResolvent :=
  ⟨existsEllipticResolvent⟩

end MonopoleEquations
