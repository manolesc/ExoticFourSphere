import MonopoleEquations.NeckSplicingLimits.AdjointFormKernelEmbedding
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationKernelSubmodules
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def bubblePart {n : ℕ} {dims : Fin n → ℕ} (wv : ∀ v, Fin (dims v) → RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s))
    (q : Σ v, Fin (dims v)) (w : Fin n) : RealFourSpace → DeformationTargetFiber r s V :=
  if w = q.1 then embedFibre (wv q.1 q.2) else embedFibre 0

theorem integral_inner_embedFibre_zero_left (f : RealFourSpace → DeformationTargetFiber r s V) :
    (∫ y, ⟪(embedFibre (V := V) 0 y).snd, (f y).snd⟫) = 0 := by
  simp [embedFibre, orthogonalSumMk]

theorem integral_inner_embedFibre_zero_right (f : RealFourSpace → DeformationTargetFiber r s V) :
    (∫ y, ⟪(f y).snd, (embedFibre (V := V) 0 y).snd⟫) = 0 := by
  simp [embedFibre, orthogonalSumMk]

theorem sum_integral_inner_bubblePart_eq_ite {n : ℕ} {dims : Fin n → ℕ} (wv : ∀ v, Fin (dims v) → RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s))
    (hon : ∀ v i j, (∫ y, ⟪wv v i y, wv v j y⟫) = if i = j then 1 else 0) (q q' : Σ v, Fin (dims v)) :
    ∑ w, (∫ y, ⟪(bubblePart (V := V) wv q w y).snd, (bubblePart (V := V) wv q' w y).snd⟫) =
      if q = q' then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single q.1]
  · obtain ⟨v, i⟩ := q
    obtain ⟨v', j⟩ := q'
    by_cases hv : v = v'
    · subst hv
      simp only [bubblePart, if_true, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact hon v i j
    · have hne : (⟨v, i⟩ : Σ v, Fin (dims v)) ≠ ⟨v', j⟩ := fun h => hv (congrArg Sigma.fst h)
      simp only [bubblePart, if_true, if_neg hne]
      rw [if_neg (Ne.symm hv).symm]
      exact integral_inner_embedFibre_zero_right _
  · intro w _ hw
    simp only [bubblePart, if_neg hw]
    exact integral_inner_embedFibre_zero_left _
  · intro h; exact absurd (Finset.mem_univ _) h

end DeformationKernelSubmodules
end MonopoleEquations
