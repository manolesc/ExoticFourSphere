import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace UniformIteratedDerivBounds
open PlanarFieldEquations

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem isOpen_leftHalfPlane (S : ℝ) : IsOpen (leftHalfPlane S) := isOpen_lt Complex.continuous_re continuous_const

theorem iteratedFDeriv_congr_of_isOpen {f g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, f z = g z) {x : ℂ}
    (hx : x ∈ U) (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hU.mem_nhds hx) h
  exact (this.iteratedFDeriv ℝ n).eq_of_nhds

theorem iteratedFDerivNorm_comp_clm_le (L : E →L[ℝ] F) {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : ℂ}
    (hx : x ∈ U) (n : ℕ) : iteratedFDerivNorm n (fun z => L (f z)) x ≤ ‖L‖ * iteratedFDerivNorm n f x :=
  L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hU.mem_nhds hx)) (natCast_le_top n)

theorem norm_inl_le_one : ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]

theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]

theorem iteratedFDerivNorm_add_le {f g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : ℂ} (hx : x ∈ U) (n : ℕ) : iteratedFDerivNorm n (fun z => f z + g z) x ≤ iteratedFDerivNorm n f x + iteratedFDerivNorm n g x := by
  have hx' := hU.mem_nhds hx
  rw [iteratedFDerivNorm, fun_iteratedFDeriv_add_apply ((hf.contDiffAt hx').of_le (natCast_le_top n)) ((hg.contDiffAt hx').of_le (natCast_le_top n))]
  exact norm_add_le _ _

theorem iteratedFDerivNorm_prod_le {f : ℂ → E} {g : ℂ → F} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {x : ℂ} (hx : x ∈ U) (n : ℕ) :
    iteratedFDerivNorm n (fun z => (f z, g z)) x ≤ iteratedFDerivNorm n f x + iteratedFDerivNorm n g x := by
  have e : (fun z => (f z, g z)) =
      fun z => ContinuousLinearMap.inl ℝ E F (f z) + ContinuousLinearMap.inr ℝ E F (g z) := by
    ext1 z; simp
  rw [e]
  have h1 : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.inl ℝ E F (f z)) U :=
    (ContinuousLinearMap.inl ℝ E F).contDiff.comp_contDiffOn hf
  have h2 : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.inr ℝ E F (g z)) U :=
    (ContinuousLinearMap.inr ℝ E F).contDiff.comp_contDiffOn hg
  refine (iteratedFDerivNorm_add_le hU h1 h2 hx n).trans (add_le_add ?_ ?_)
  · refine (iteratedFDerivNorm_comp_clm_le _ hU hf hx n).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) norm_inl_le_one
  · refine (iteratedFDerivNorm_comp_clm_le _ hU hg hx n).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) norm_inr_le_one

theorem exists_iteratedFDerivBoundedOn_comp_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (G : E × F → H) (hG : ContDiff ℝ ∞ G)
    (j : ℕ) (K : ℝ) : ∃ C, ∀ (h : ℂ → E) (v : ℂ → F) (U : Set ℂ) (x : ℂ), IsOpen U → x ∈ U →
      ContDiffOn ℝ ∞ h U → ContDiffOn ℝ ∞ v U → IteratedFDerivBoundedOn j K h {x} → IteratedFDerivBoundedOn j K v {x} →
      IteratedFDerivBoundedOn j C (fun y => G (h y, v y)) {x} := by
  obtain ⟨Cg, hCg⟩ : ∃ Cg, ∀ i ≤ j, ∀ q ∈ closedBall (0 : E × F) K, ‖iteratedFDeriv ℝ i G q‖ ≤ Cg := by
    have hc : ContinuousOn (fun q => ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i G q‖)
        (closedBall (0 : E × F) K) :=
      (continuous_finsetSum _ fun i _ => (hG.continuous_iteratedFDeriv (natCast_le_top i)).norm).continuousOn
    obtain ⟨Cg, hC⟩ := (isCompact_closedBall (0 : E × F) K).exists_bound_of_continuousOn hc
    refine ⟨Cg, fun i hi q hq => ?_⟩
    have h1 := hC q hq
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    exact le_trans (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G q‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) h1
  set D := max 1 (2 * K) with hD
  refine ⟨Nat.factorial j * |Cg| * D ^ j, fun h v U x hU hx hh hv hhK hvK i hi y hy => ?_⟩
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hp : ContDiffOn ℝ ∞ (fun z => (h z, v z)) U := hh.prodMk hv
  have hpb : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun z => (h z, v z)) y‖ ≤ 2 * K := fun k hk =>
    (iteratedFDerivNorm_prod_le hU hh hv hx k).trans (by linarith [hhK k hk y rfl, hvK k hk y rfl])
  have key := norm_iteratedFDerivWithin_comp_le (g := G) (f := fun z => (h z, v z)) (n := i)
    (s := U) (t := Set.univ) hG.contDiffOn hp (natCast_le_top i) uniqueDiffOn_univ hU.uniqueDiffOn
    (Set.mapsTo_univ _ _) hx (C := |Cg|) (D := D) ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen i hU hx] at key
    refine key.trans ?_
    have hD1 : 1 ≤ D := le_max_left _ _
    have h1 : (Nat.factorial i : ℝ) ≤ Nat.factorial j := by exact_mod_cast Nat.factorial_le hi
    have h2 : D ^ i ≤ D ^ j := pow_le_pow_right₀ hD1 hi
    have h3 : (0 : ℝ) ≤ |Cg| := abs_nonneg _
    have h4 : (0 : ℝ) ≤ D ^ i := by positivity
    calc (Nat.factorial i : ℝ) * |Cg| * D ^ i ≤ Nat.factorial j * |Cg| * D ^ i := by gcongr
      _ ≤ Nat.factorial j * |Cg| * D ^ j := by gcongr
  · intro k hk
    rw [iteratedFDerivWithin_univ]
    refine (hCg k (hk.trans hi) _ ?_).trans (le_abs_self _)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    have a1 := hhK 0 (Nat.zero_le _) y rfl
    have a2 := hvK 0 (Nat.zero_le _) y rfl
    rw [norm_iteratedFDeriv_zero] at a1 a2
    exact max_le a1 a2
  · intro k hk1 hk
    rw [iteratedFDerivWithin_of_isOpen k hU hx]
    refine (hpb k (hk.trans hi)).trans ?_
    calc 2 * K ≤ D := le_max_right _ _
      _ ≤ D ^ k := le_self_pow₀ (le_max_left _ _) (by omega)

theorem sum_choose_mul_le_two_pow_mul (i : ℕ) (X Y : ℕ → ℝ) (a b : ℝ) (hX : ∀ k ≤ i, 0 ≤ X k ∧ X k ≤ a)
    (hY : ∀ k ≤ i, 0 ≤ Y k ∧ Y k ≤ b) :
    ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * X k * Y (i - k) ≤ 2 ^ i * a * b := by
  have ha : 0 ≤ a := (hX 0 (Nat.zero_le _)).1.trans (hX 0 (Nat.zero_le _)).2
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * X k * Y (i - k)
      ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * a * b := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hx := hX k hk'
        have hy := hY (i - k) (Nat.sub_le _ _)
        have hc : (0 : ℝ) ≤ i.choose k := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hc) hy.2 hy.1 (mul_nonneg hc ha)
    _ = 2 ^ i * a * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose i

end UniformIteratedDerivBounds
end MonopoleEquations
