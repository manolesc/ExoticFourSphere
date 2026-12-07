import MonopoleEquations.BubbleTreeModels.CutoffDistBounds
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}

theorem BoundedWithLinearDistBoundWhere.reindex {W Θ' : Type} [SeminormedAddCommGroup W] {f : A → Θ → W} (hf : BoundedWithLinearDistBoundWhere U G f)
    (φ : Θ' → Θ) : BoundedWithLinearDistBoundWhere U (fun x θ' => G x (φ θ')) (fun x θ' => f x (φ θ')) := by
  obtain ⟨M, L, hM, hL, hf⟩ := hf
  exact ⟨M, L, hM, hL, fun θ x hx x' hx' q q' => hf (φ θ) x hx x' hx' q q'⟩

theorem boundedWithLinearDistBoundWhere_inv_of_le {lam : Θ → ℝ} {l0 : ℝ} (hl0 : 0 < l0) (hlam : ∀ θ, ∀ x ∈ U, G x θ → l0 ≤ lam θ) :
    BoundedWithLinearDistBoundWhere U G (fun _ θ => (lam θ)⁻¹) :=
  boundedWithLinearDistBoundWhere_of_forall_norm_le l0⁻¹ fun θ x hx q => by
    have h := hlam θ x hx q
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hl0.trans_le h))]
    exact inv_anti₀ hl0 h

theorem boundedWithLinearDistBoundWhere_integral_add_sum_rescaled {ι : Type} [Fintype ι] {h : RealFourSpace → ℝ} {Kh : ℝ≥0} {Bh : ℝ} (hh : LipschitzWith Kh h)
    (hhb : ∀ w, ‖h w‖ ≤ Bh) {lam : Θ → ℝ} {l0 : ℝ} (hl0 : 0 < l0)
    (hlam : ∀ θ, ∀ x ∈ U, G x θ → l0 ≤ lam θ) {F : A → Θ → (RealFourSpace →L[ℝ] RealFourSpace)} (hF : BoundedWithLinearDistBoundWhere U G F)
    {y : A → Θ → RealFourSpace} (hy : BoundedWithLinearDistBoundWhere U G y) {g : A → RealFourSpace → ℝ} {Q : Set RealFourSpace} (hQ : IsCompact Q)
    (hgc : ∀ x ∈ U, Continuous (g x)) (hg : BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ Q) g)
    (hvan : ∀ θ, ∀ x ∈ U, G x θ → ∀ u ∉ Q, h ((lam θ)⁻¹ • F x θ (u - y x θ)) * g x u = 0)
    {m : ι → A → Θ → ℝ} (hm : ∀ c, BoundedWithLinearDistBoundWhere U G (m c)) {pp : ι → A → Θ → RealFourSpace}
    (hp : ∀ c, BoundedWithLinearDistBoundWhere U (fun x θ => G x θ ∧ m c x θ ≠ 0) (pp c)) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (∫ u, h ((lam θ)⁻¹ • F x θ (u - y x θ)) * g x u) +
      ∑ c, m c x θ * h ((lam θ)⁻¹ • F x θ (pp c x θ - y x θ))) := by
  have hi := boundedWithLinearDistBoundWhere_inv_of_le hl0 hlam
  refine BoundedWithLinearDistBoundWhere.add ?_ (BoundedWithLinearDistBoundWhere.sum _ fun c _ => ?_)
  · obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall 0
    have hu : BoundedWithLinearDistBoundWhere U (fun x (p : Θ × RealFourSpace) => G x p.1 ∧ p.2 ∈ Q) (fun _ p => p.2) :=
      boundedWithLinearDistBoundWhere_of_forall_norm_le R fun p x hx q => mem_closedBall_zero_iff.1 (hR q.2)
    have h1 : BoundedWithLinearDistBoundWhere U (fun x (p : Θ × RealFourSpace) => G x p.1 ∧ p.2 ∈ Q)
        (fun x p => h ((lam p.1)⁻¹ • F x p.1 (p.2 - y x p.1))) := by
      refine BoundedWithLinearDistBoundWhere.comp_of_linearDistBound (BoundedWithLinearDistBoundWhere.smul ?_ (BoundedWithLinearDistBoundWhere.apply ?_ (hu.sub ?_))) hh
      · exact (hi.reindex Prod.fst).mono subset_rfl fun x p _ q => q.1
      · exact (hF.reindex Prod.fst).mono subset_rfl fun x p _ q => q.1
      · exact (hy.reindex Prod.fst).mono subset_rfl fun x p _ q => q.1
    have h2 : BoundedWithLinearDistBoundWhere U (fun x (p : Θ × RealFourSpace) => G x p.1 ∧ p.2 ∈ Q) (fun x p => g x p.2) :=
      (hg.reindex Prod.snd).mono subset_rfl fun x p _ q => q.2
    refine BoundedWithLinearDistBoundWhere.integral (h1.mul h2) hQ.isClosed.measurableSet hQ.measure_lt_top (fun θ x hx q => ?_)
      fun θ x hx q u hu => hvan θ x hx q u hu
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hQ fun u hu => hvan θ x hx q u hu)
    have hc : Continuous fun u : RealFourSpace => (lam θ)⁻¹ • F x θ (u - y x θ) :=
      (continuous_const (y := (lam θ)⁻¹)).smul ((F x θ).continuous.comp (continuous_id.sub continuous_const))
    exact (hh.continuous.comp hc).mul (hgc x hx)
  · have h1 : BoundedWithLinearDistBoundWhere U (fun x θ => G x θ ∧ m c x θ ≠ 0) (fun x θ => h ((lam θ)⁻¹ • F x θ (pp c x θ - y x θ))) := by
      refine BoundedWithLinearDistBoundWhere.comp_of_linearDistBound (BoundedWithLinearDistBoundWhere.smul ?_ (BoundedWithLinearDistBoundWhere.apply ?_ ((hp c).sub ?_))) hh
      · exact hi.mono subset_rfl fun x θ _ q => q.1
      · exact hF.mono subset_rfl fun x θ _ q => q.1
      · exact hy.mono subset_rfl fun x θ _ q => q.1
    simpa [smul_eq_mul] using (hm c).smul_of_right_where_ne_zero h1

end MonopoleEquations.WeightDistControl
