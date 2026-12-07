import MonopoleEquations.SectionSpacesAndFibreAlgebras.SuperpositionJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorContinuity

theorem inner_self_le_sq_of_levelNorm_le {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) {R : ℝ}
    (h : σ.levelNorm k u ≤ R) : σ.innerForm k u u ≤ R ^ 2 := by
  have h0 := BilinearOperatorBounds.levelInner_self_nonneg σ k u
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt h0] at this

theorem levelNorm_smul {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) (c : ℝ) :
    σ.levelNorm k (c • u) = |c| * σ.levelNorm k u := by
  unfold InnerProductScale.levelNorm
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {n : ℝ → 𝒜.LocalFamily (W → W')}

theorem exists_smoothSection_comp_fibreMap (hn : κ.IsSmoothFibreMapFamily κ' n) (t : ℝ) (u : κ.smoothSections) :
    ∃ u' : κ'.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x) := by
  refine ⟨⟨fun a => (𝒜.chartTarget a).indicator fun x => n t a x (u.1 a x), ⟨fun a => ?_, fun a b x hx => ?_⟩,
    fun a x hx => indicator_of_notMem hx _⟩,
    fun a x hx => indicator_of_mem hx fun x => n t a x (u.1 a x)⟩
  · refine ContDiffOn.congr ?_ fun x hx => indicator_of_mem hx _
    exact (hn.contDiffOn a).comp (f := fun x => (t, x, u.1 a x))
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk (BilinearOperatorBounds.contDiffOn_smoothSections_apply u a)))
      fun x hx => ⟨trivial, hx, trivial⟩
  · have h1 : x ∈ 𝒜.chartTarget a := hx.1
    have h2 : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hx.2
    have h3 : u.1 a x = κ a b x (u.1 b (𝒜.transition a b x)) := u.2.1.2 a b x hx
    show (𝒜.chartTarget a).indicator _ x = κ' a b x ((𝒜.chartTarget b).indicator _ (𝒜.transition a b x))
    rw [indicator_of_mem h1, indicator_of_mem h2, h3, hn.apply_transition_eq t a b x hx]

theorem smoothSections_ext {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem exists_levelNorm_sub_le_of_fibreMap (hN : SmoothCompositionNormBound) (hJ : LocalJetEstimates) (hS : AtlasShrinkingExists) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (hn : κ.IsSmoothFibreMapFamily κ' n) {m : ℕ} (hm : 8 ≤ m) (R : ℝ) :
    ∃ C, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (t t' : ℝ) (u v : κ.smoothSections) (u' v' : κ'.smoothSections), |t| ≤ R →
      σ.levelNorm m u ≤ R → |t' - t| ≤ s → σ.levelNorm m (v - u) ≤ s →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x)) →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, v'.1 a x = n t' a x (v.1 a x)) → σ'.levelNorm m (v' - u') ≤ C * s := by
  obtain ⟨K⟩ := (hS X 𝒜).2.1
  obtain ⟨K', hK'⟩ := (hS X 𝒜).2.2.1 K
  obtain ⟨C1, h10, h1⟩ := hσ K' m
  obtain ⟨C2, h20, h2⟩ := hσ' K m
  set R' := |R| + 1 + C1 * (R ^ 2 + 1) with hR'
  have hp : 0 ≤ C1 * (R ^ 2 + 1) := by positivity
  have hR0 := abs_nonneg R
  choose E hE using fun a => exists_integralJetNormSq_comp_sub_le_sq hN hJ (hK' a) (hn.contDiffOn a) hm R'
  refine ⟨√(C2 * ∑ a, E a), fun s hs0 hs1 t t' u v u' v' ht hu htt huv hu' hv' => ?_⟩
  set w : κ.smoothSections := s⁻¹ • (v - u) with hw
  have hwn : σ.levelNorm m w ≤ 1 := by
    rw [hw, levelNorm_smul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]; simpa using huv
  have hτ : |(t' - t) / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs0, div_le_one hs0]; exact htt
  have hfu : ∀ a, integralJetNormSq (K'.compactPiece a) m (u.1 a) ≤ R' := fun a => by
    have a1 := (BilinearOperatorBounds.integralJetNormSq_le_jetNormSq K' m u.1 a).trans (h1 u).2
    have a2 := mul_le_mul_of_nonneg_left (inner_self_le_sq_of_levelNorm_le σ m u hu) h10.le
    nlinarith
  have hfw : ∀ a, integralJetNormSq (K'.compactPiece a) m (w.1 a) ≤ R' := fun a => by
    have a1 := (BilinearOperatorBounds.integralJetNormSq_le_jetNormSq K' m w.1 a).trans (h1 w).2
    have a2 := mul_le_mul_of_nonneg_left (inner_self_le_sq_of_levelNorm_le σ m w hwn) h10.le
    nlinarith [mul_nonneg h10.le (sq_nonneg R)]
  have hch : ∀ a, integralJetNormSq (K.compactPiece a) m ((v' - u').1 a) ≤ E a * s ^ 2 := fun a => by
    refine hE a t ((t' - t) / s) s (by linarith [le_abs_self R]) (by linarith)
      (by rw [abs_of_pos hs0]; linarith) (u.1 a) (w.1 a) _ (BilinearOperatorBounds.contDiffOn_smoothSections_apply u a)
      (BilinearOperatorBounds.contDiffOn_smoothSections_apply w a) (hfu a) (hfw a) fun x hx => ?_
    have e1 : t + s * ((t' - t) / s) = t' := by field_simp; ring
    have e2 : u.1 a x + s • w.1 a x = v.1 a x := by
      show u.1 a x + s • (s⁻¹ • (v.1 a x - u.1 a x)) = v.1 a x
      rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]; abel
    show v'.1 a x - u'.1 a x = _
    rw [e1, e2, hu' a x hx, hv' a x hx]
  have hip : σ'.innerForm m (v' - u') (v' - u') ≤ (C2 * ∑ a, E a) * s ^ 2 := by
    calc σ'.innerForm m (v' - u') (v' - u') ≤ C2 * K.jetNormSq m (v' - u').1 := (h2 _).1
      _ ≤ C2 * ∑ a, E a * s ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hch a) h20.le
      _ = _ := by rw [← Finset.sum_mul]; ring
  have := Real.sqrt_le_sqrt hip
  rwa [Real.sqrt_mul' _ (sq_nonneg s), Real.sqrt_sq hs0.le] at this
end
end SuperpositionOperatorContinuity
end MonopoleEquations
