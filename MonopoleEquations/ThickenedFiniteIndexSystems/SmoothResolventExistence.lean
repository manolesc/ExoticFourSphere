import MonopoleEquations.ThickenedFiniteIndexSystems.ShiftedSecondOrderOperatorInvertible
open scoped Topology ContDiff RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace ShiftedSecondOrderInvertibility
open InnerProductScale

variable {SX S S' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S']
variable {σX : InnerProductScale SX} {σ : InnerProductScale S} {σ' : InnerProductScale S'} {Dp : AffineFirstOrderOperator SX S S'} {Dm : AffineFirstOrderOperator SX S' S} {m₀ : ℝ}

theorem eq_of_smul_add_eval_comp_eq (hm₀ : 0 < m₀) (t : ℝ)
    (hw : ∃ (w : S →ₗ[ℝ] S) (c : ℝ), 0 < c ∧ σ.IsBoundedLinear σ 0 0 w ∧ (∀ v, c * σ.innerForm 0 v v ≤ σ.innerForm 0 (w v) v) ∧
      ∀ u v, 0 ≤ σ.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v))) (u : SX) (v v' : S)
    (h : m₀ • v + Dm.eval t u (Dp.eval t u v) = m₀ • v' + Dm.eval t u (Dp.eval t u v')) : v = v' := by
  obtain ⟨w, c, hc, -, hpos, hD⟩ := hw
  set d := v - v'
  have hd : m₀ • d + Dm.eval t u (Dp.eval t u d) = 0 := by
    simp only [d, map_sub, smul_sub]
    rw [sub_add_sub_comm, h, sub_self]
  have h1 := congrArg (fun z => σ.innerForm 0 (w d) z) hd
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at h1
  have h2 := hpos d
  have h3 := hD u d
  have h4 := σ.inner_zero_self_nonneg d
  have h5 : σ.innerForm 0 d d ≤ 0 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have : 0 < m₀ * (c * σ.innerForm 0 d d) := mul_pos hm₀ (mul_pos hc hcon)
    nlinarith
  have : d = 0 := σ.eq_zero_of_inner_self_eq_zero d (le_antisymm h5 h4)
  exact sub_eq_zero.mp this

theorem exists_smul_add_eval_comp_eq (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hc : ApproximableIsClosedIdeal) (hind : IndexCalculus) (hst : IndexStability)
    (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) (hm₀ : 0 < m₀)
    (hyp : ∀ t, InnerProductScale.HasEllipticRegularity σ σ' 1 (Dp.baseOperator t) ∧ InnerProductScale.HasEllipticRegularity σ' σ 1 (Dm.baseOperator t) ∧
      InnerProductScale.algebraicIndex (Dp.baseOperator t) + InnerProductScale.algebraicIndex (Dm.baseOperator t) = 0)
    (hw : ∀ t, ∃ (w : S →ₗ[ℝ] S) (c : ℝ), 0 < c ∧ σ.IsBoundedLinear σ 0 0 w ∧
      (∀ v, c * σ.innerForm 0 v v ≤ σ.innerForm 0 (w v) v) ∧ ∀ u v, 0 ≤ σ.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v)))
    (t : ℝ) (u : SX) (f : S) : ∃ v, m₀ • v + Dm.eval t u (Dp.eval t u v) = f := by
  let G : ∀ k : ℕ, σ.CompletedLevel (k + 1 + 1) →L[ℝ] σ.CompletedLevel k := fun k => shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t (σX.toCompletedLevel (k + 1) u)
  have hG : ∀ k, 7 ≤ k → (G k).IsInvertible := fun k hk =>
    shiftedSecondOrderOperator_isInvertible he hi hc hind hst hσ hσ' hp hm hm₀ hk hyp hw t _
  let z : ∀ k : ℕ, σ.CompletedLevel (k + 1 + 1) := fun k => (G k).inverse (σ.toCompletedLevel k f)
  have hz : ∀ k, 7 ≤ k → G k (z k) = σ.toCompletedLevel k f := fun k hk => (hG k hk).self_apply_inverse _
  have step : ∀ k, 7 ≤ k → σ.inclusion (k + 1 + 1 + 1) (k + 1 + 1) (z (k + 1)) = z k := by
    intro k hk
    apply (hG k hk).bijective.1
    rw [hz k hk]
    show shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t (σX.toCompletedLevel (k + 1) u) (σ.inclusion (k + 1 + 1 + 1) (k + 1 + 1) (z (k + 1))) = _
    rw [shiftedSecondOrderOperator_comp_inclusion he hp hm hk]
    change σ.inclusion (k + 1) k (G (k + 1) (z (k + 1))) = _
    rw [hz (k + 1) (by omega), inclusion_toCompletedLevel he σ (by omega)]
  have tower : ∀ k, 7 ≤ k → σ.inclusion (k + 1 + 1) (7 + 1 + 1) (z k) = z 7 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [inclusion_self he, ContinuousLinearMap.one_apply]
    | succ k hk ih =>
      rw [← inclusion_inclusion he σ (k := k + 1 + 1) (by omega) (by omega), step k hk, ih]
  have hall : ∀ n, 7 + 1 + 1 ≤ n → ∃ y : σ.CompletedLevel n, σ.inclusion n (7 + 1 + 1) y = z 7 := by
    intro n hn
    exact ⟨σ.inclusion (n + 1 + 1) n (z n), by rw [inclusion_inclusion he σ (by omega) hn, tower n (by omega)]⟩
  obtain ⟨s, hs⟩ := (hi S σ).2.2.1 hσ.hasInjectiveInclusion hσ.isCompleteAllLevels (7 + 1 + 1) (z 7) hall
  refine ⟨s, toCompletedLevel_injective he σ 7 ?_⟩
  rw [← shiftedSecondOrderOperator_toCompletedLevel (m₀ := m₀) he hp hm le_rfl t u s, hs]
  exact hz 7 le_rfl

end ShiftedSecondOrderInvertibility

open ShiftedSecondOrderInvertibility in
theorem existsSmoothResolvent [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability]
    [Fact SmoothLiftCalculus] : ExistsSmoothResolvent := by
  have he : ContinuousExtensionProperties := Fact.out
  have hi : InclusionProperties := Fact.out
  have hc : ApproximableIsClosedIdeal := Fact.out
  have hind : IndexCalculus := Fact.out
  have hst : IndexStability := Fact.out
  have hla : SmoothLiftCalculus := Fact.out
  intro SX _ _ σX S _ _ σ S' _ _ σ' Dp Dm m₀ _ hσ hσ' hp hm hm₀ hyp hw
  refine ⟨fun t u f => ?_, fun F V hF hV => ?_⟩
  · obtain ⟨v, hv⟩ := exists_smul_add_eval_comp_eq he hi hc hind hst hσ hσ' hp hm hm₀ hyp hw t u f
    exact ⟨v, hv, fun v' hv' => eq_of_smul_add_eval_comp_eq hm₀ t (hw t) u v' v (hv'.trans hv.symm)⟩
  · intro m hm8
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : 7 ≤ k := by omega
    have hL := ((hla SX σX S σ S σ S σ).1 F hF (k + 1) hm8).1
    refine ⟨fun t x => σ.inclusion (k + 1 + 1) (k + 1)
      ((shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x).inverse (σ.inclusion (k + 1) k (σX.smoothExtension σ (k + 1) F t x))), ?_, ?_⟩
    · have hinv : ContDiff ℝ ∞ fun z : ℝ × σX.CompletedLevel (k + 1) => (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k z.1 z.2).inverse := by
        rw [contDiff_iff_contDiffAt]
        intro z
        exact (shiftedSecondOrderOperator_isInvertible he hi hc hind hst hσ hσ' hp hm hm₀ hk hyp hw z.1 z.2).contDiffAt_map_inverse.comp z
          (contDiff_shiftedSecondOrderOperator hp hm k).contDiffAt
      exact (σ.inclusion (k + 1 + 1) (k + 1)).contDiff.comp
        (hinv.clm_apply ((σ.inclusion (k + 1) k).contDiff.comp hL.1))
    · intro t u
      have hinv := shiftedSecondOrderOperator_isInvertible he hi hc hind hst hσ hσ' hp hm hm₀ hk hyp hw t (σX.toCompletedLevel (k + 1) u)
      simp only
      rw [hL.2, inclusion_toCompletedLevel he σ (by omega), ← hV t u, ← shiftedSecondOrderOperator_toCompletedLevel (m₀ := m₀) he hp hm hk t u,
        hinv.inverse_apply_self, inclusion_toCompletedLevel he σ (by omega)]

instance instFactExistsResolventModuloCompact
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SmoothLiftCalculus] :
    Fact ExistsSmoothResolvent := ⟨existsSmoothResolvent⟩

end MonopoleEquations
