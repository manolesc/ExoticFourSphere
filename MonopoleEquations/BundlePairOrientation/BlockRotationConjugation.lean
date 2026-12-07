import MonopoleEquations.BundlePairOrientation.BlockOperator
open scoped ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace BlockRotationComplexStructure

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem commute_standardComplexStructure_blockRotation_conj {π J L : W →L[ℝ] W} (hππ : π * π = π) (hJJ : J * J = -π) (hJπ : J * π = J)
    (hπJ : π * J = J) (hL1 : L * (1 - π) = 1 - π) (hLπ : L * π = π * L) (hLJ : L * J = J * L)
    (c : ℝ) (hc : c * c = 1 / 2) :
    blockRotation c c π J * blockOperator L 0 0 1 * blockRotation c (-c) π J * standardComplexStructure W =
      standardComplexStructure W * (blockRotation c c π J * blockOperator L 0 0 1 * blockRotation c (-c) π J) := by
  set R := blockRotation c c π J
  set Ri := blockRotation c (-c) π J
  set M : OrthogonalSum W W →L[ℝ] OrthogonalSum W W := blockOperator J (-(1 - π)) (1 - π) (-J)
  have hRRi : R * Ri = 1 := blockRotation_mul_blockRotation_neg hππ hJJ hJπ hπJ c c (by linarith)
  have hM : Ri * standardComplexStructure W * R = M := blockRotation_conj_standardComplexStructure hππ hJJ hJπ hπJ c hc
  have hQL : (1 - π) * L = 1 - π := by
    calc (1 - π) * L = L * (1 - π) := by rw [sub_mul, mul_sub, one_mul, mul_one, hLπ]
      _ = 1 - π := hL1
  have hL1' : L * (π - 1) = π - 1 := by rw [← neg_sub, mul_neg, hL1]
  have hQL' : (π - 1) * L = π - 1 := by rw [← neg_sub, neg_mul, hQL]
  have hAM : blockOperator L 0 0 1 * M = M * blockOperator L 0 0 1 := by
    simp only [M]
    rw [blockOperator_mul_blockOperator, blockOperator_mul_blockOperator]
    apply blockOperator_congr <;> simp [hLJ, hL1, hQL, hL1', hQL']
  have e' : Ri * standardComplexStructure W = M * Ri := by
    rw [← hM, mul_assoc (Ri * standardComplexStructure W) R Ri, hRRi, mul_one]
  have e'' : R * M = standardComplexStructure W * R := by
    rw [← hM]; simp only [← mul_assoc, hRRi, one_mul]
  calc R * blockOperator L 0 0 1 * Ri * standardComplexStructure W = R * blockOperator L 0 0 1 * (Ri * standardComplexStructure W) := by rw [mul_assoc]
    _ = R * (blockOperator L 0 0 1 * M) * Ri := by rw [e']; simp only [mul_assoc]
    _ = (R * M) * blockOperator L 0 0 1 * Ri := by rw [hAM]; simp only [mul_assoc]
    _ = standardComplexStructure W * (R * blockOperator L 0 0 1 * Ri) := by rw [e'']; simp only [mul_assoc]
end

theorem isInvertible_of_mul_eq_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E →L[ℝ] E)
    (h1 : g * f = 1) (h2 : f * g = 1) : f.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse f g
    (fun x => by simpa using congrArg (fun T : E →L[ℝ] E => T x) h1)
    (fun x => by simpa using congrArg (fun T : E →L[ℝ] E => T x) h2), rfl⟩

theorem exists_smooth_cutoff {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω) :
    ∃ χ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ p ∈ K, χ p = 1) ∧ tsupport χ ⊆ Ω := by
  obtain ⟨u, hu, hKu, hcl⟩ := normal_exists_closure_subset hK hΩ hKΩ
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := ⊤)
    hu.isClosed_compl hK (Set.disjoint_compl_left_iff_subset.2 hKu)
  refine ⟨f, f.contMDiff, fun p hp => hf1 hp, ?_⟩
  refine (closure_mono ?_).trans hcl
  intro p hp
  by_contra h
  exact hp (hf0 h)

end BlockRotationComplexStructure
end MonopoleEquations
