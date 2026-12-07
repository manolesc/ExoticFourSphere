import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSolutionJetBounds

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_iteratedCovariantDerivAlong_le (e : Frame) (Γ : Connection W) (I : List (Fin 4)) (u : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
  simpa [List.ofFn_get] using this

end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V)

theorem jetNormSq_nonneg (k : ℕ) (x : RealFourSpace) : 0 ≤ D.jetNormSq P k x := by
  unfold LocalConfiguration.jetNormSq
  have := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x
  have : 0 ≤ ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  linarith

theorem fieldStrengthNormSq_nonneg (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetNormSq_zero (x : RealFourSpace) : D.jetNormSq P 0 x = D.fieldStrengthNormSq x + iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x := by
  simp [LocalConfiguration.jetNormSq, LocalConfiguration.fieldStrengthNormSq, iteratedCovariantDerivNormSq_zero]

theorem norm_sq_iteratedCovariantDeriv_fieldStrength_le (i j : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  unfold LocalConfiguration.jetNormSq
  have h0 := norm_sq_iteratedCovariantDerivAlong_le D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x
  set k := I.length
  have h1 : 0 ≤ iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x := iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  have h2 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x ≤ ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h3 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  linarith

theorem norm_sq_iteratedCovariantDeriv_spinor_le (i : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  unfold LocalConfiguration.jetNormSq
  have h0 := norm_sq_iteratedCovariantDerivAlong_le D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x
  rw [List.length_cons] at h0
  have : 0 ≤ ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  linarith

theorem fieldJetBound_of_jetNormSq_le (x : RealFourSpace) (d : ℕ) (E M : ℝ) (hE : ‖D.spinor x‖ ≤ E)
    (hM : ∀ k ≤ d, D.jetNormSq P k x ≤ M) : D.FieldJetBound P d x (1 + E + √M) := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hs := Real.sqrt_nonneg M
  have ht1 : 1 ≤ 1 + E + √M := by linarith
  have key : ∀ (a : ℝ) (k m : ℕ), 0 ≤ a → a ^ 2 ≤ D.jetNormSq P k x → k ≤ d → m ≠ 0 →
      a ≤ (1 + E + √M) ^ m := by
    intro a k m ha h hk hm
    have h1 : a ≤ √M := (le_abs_self a).trans (Real.abs_le_sqrt (h.trans (hM k hk)))
    exact h1.trans ((by linarith : √M ≤ 1 + E + √M).trans (le_self_pow₀ ht1 hm))
  refine ⟨fun i j I hI => key _ I.length _ (norm_nonneg _) (norm_sq_iteratedCovariantDeriv_fieldStrength_le P D i j I x) (by omega)
    (by omega), fun I hI => ?_⟩
  match I, hI with
  | [], _ =>
    simp only [iteratedCovariantDerivAlong, List.length_nil, zero_add, pow_one]
    linarith
  | i :: I', h =>
    exact key _ I'.length _ (norm_nonneg _) (norm_sq_iteratedCovariantDeriv_spinor_le P D i I' x)
      (by simp at h; omega) (by simp)

end LocalSolutionJetBounds
end MonopoleEquations
