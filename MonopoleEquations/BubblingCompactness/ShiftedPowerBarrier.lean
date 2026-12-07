import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusDecayBarrier

def shiftedPow (σ q : ℝ) (t : ℝ) : ℝ := (σ + t) ^ q

lemma shiftedPow_hasDerivAt (σ q t : ℝ) (ht : t ∈ Ioi (-σ)) :
    HasDerivAt (shiftedPow σ q) (q * (σ + t) ^ (q - 1)) t := by
  have ht' : (σ + t) ≠ 0 := by
    have : -σ < t := ht
    intro h0; linarith
  have := ((hasDerivAt_id t).const_add σ).rpow_const (p := q) (Or.inl ht')
  show HasDerivAt (fun y => (σ + y) ^ q) _ t
  simpa using this

lemma deriv_shiftedPow (σ q t : ℝ) (ht : t ∈ Ioi (-σ)) :
    deriv (shiftedPow σ q) t = q * (σ + t) ^ (q - 1) := (shiftedPow_hasDerivAt σ q t ht).deriv

lemma deriv_deriv_shiftedPow (σ q t : ℝ) (ht : t ∈ Ioi (-σ)) :
    deriv (deriv (shiftedPow σ q)) t = q * (q - 1) * (σ + t) ^ (q - 2) := by
  have hev : deriv (shiftedPow σ q) =ᶠ[𝓝 t] fun x => q * shiftedPow σ (q - 1) x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    rw [deriv_shiftedPow σ q x hx]; rfl
  rw [hev.deriv_eq, ((shiftedPow_hasDerivAt σ (q - 1) t ht).const_mul q).deriv]
  have : q - 1 - 1 = q - 2 := by ring
  rw [this]; ring

lemma contDiffOn_shiftedPow (σ q : ℝ) : ContDiffOn ℝ ∞ (shiftedPow σ q) (Ioi (-σ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => σ + t) (Ioi (-σ)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  exact h1.rpow_const_of_ne fun t ht => by
    have : -σ < t := ht
    intro h0; linarith

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

lemma iteratedCovariantDerivNormSq_one (e : Frame) (Γ : Connection W) (χ : RealFourSpace → W) (y : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 1 χ y = ∑ i, ‖covariantDerivAlong e Γ i χ y‖ ^ 2 := by
  unfold iteratedCovariantDerivNormSq
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ (fun I => ?_)
  have : List.ofFn I = [I 0] := by simp [List.ofFn_succ]
  rw [this]
  rfl

lemma frameSumSecondDeriv_shiftedPow_normSq (hcc : CovariantDerivCommutatorIdentities) (hlb : FrameSumSecondDerivRules) (hkr : AnticommutingSymbolRefinedBound) (γ : Fin 4 → (W →L[ℝ] W'))
    (hγ : IsAnticommutingSymbol γ) (e : Frame) (Γ : Connection W) (χ : RealFourSpace → W) (U : Set RealFourSpace) (he : e.IsSmoothOn U)
    (hΓ : Γ.IsMetricOn U) (hχ : ContDiffOn ℝ ∞ χ U) (σ p : ℝ) (hσ : 0 < σ) :
    ContDiffOn ℝ ∞ (fun y => shiftedPow σ p (‖χ y‖ ^ 2)) U ∧ ∀ y ∈ U,
    frameSumSecondDeriv e (fun y => shiftedPow σ p (‖χ y‖ ^ 2)) y =
      p * (σ + ‖χ y‖ ^ 2) ^ (p - 1) * (2 * iteratedCovariantDerivNormSq e Γ 1 χ y + 2 * ⟪χ y, sumCovariantDerivSq e Γ χ y⟫) +
      p * (p - 1) * (σ + ‖χ y‖ ^ 2) ^ (p - 2) * frameGradientSq e (fun y => ‖χ y‖ ^ 2) y ∧
    frameGradientSq e (fun y => ‖χ y‖ ^ 2) y ≤
      ‖χ y‖ ^ 2 * (16 / 5 * iteratedCovariantDerivNormSq e Γ 1 χ y + 80 * ‖covariantFirstOrderOperator e Γ γ χ y‖ ^ 2) := by
  have hf : ContDiffOn ℝ ∞ (fun y => ‖χ y‖ ^ 2) U := hχ.norm_sq ℝ
  have hmaps : MapsTo (fun y => ‖χ y‖ ^ 2) U (Ioi (-σ)) := fun y _ => by
    show -σ < ‖χ y‖ ^ 2
    have := sq_nonneg ‖χ y‖
    linarith
  refine ⟨(contDiffOn_shiftedPow σ p).comp hf hmaps, fun y hy => ?_⟩
  have hC := (hcc W e U Γ χ he hΓ.contDiffOn hχ).2.2 hΓ y hy
  have hch := ((hlb e U he).2.2.1 (fun y => ‖χ y‖ ^ 2) (shiftedPow σ p) (Ioi (-σ)) isOpen_Ioi
    (contDiffOn_shiftedPow σ p) hf hmaps y hy).1
  have hfy : ‖χ y‖ ^ 2 ∈ Ioi (-σ) := hmaps hy
  refine ⟨?_, ?_⟩
  · rw [hch, deriv_shiftedPow σ p _ hfy, deriv_deriv_shiftedPow σ p _ hfy, hC.2, iteratedCovariantDerivNormSq_one]
  · have hk := hkr W W' γ hγ (χ y) (fun i => covariantDerivAlong e Γ i χ y)
    have hg : frameGradientSq e (fun y => ‖χ y‖ ^ 2) y = 4 * ∑ i, ⟪χ y, covariantDerivAlong e Γ i χ y⟫ ^ 2 := by
      unfold frameGradientSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hC.1 i]; ring
    rw [hg, iteratedCovariantDerivNormSq_one]
    have hD : covariantFirstOrderOperator e Γ γ χ y = ∑ i, γ i (covariantDerivAlong e Γ i χ y) := rfl
    rw [hD]
    nlinarith [hk]
end

end AnnulusDecayBarrier
end MonopoleEquations
