import MonopoleEquations.APrioriEstimates.GeometricDataFirstOrderBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.LocalSupremumBound
open MonopoleEquations

variable {K : ℝ}

theorem norm_le_sum_norm_apply {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : PiLp 2 (fun _ : Fin n => W)) : ‖v‖ ≤ ∑ j, ‖v j‖ := by
  have hv : v = ∑ j, PiLp.single 2 j (v j) := by
    ext i
    simp
  conv_lhs => rw [hv]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [PiLp.norm_single]

theorem connectionFormICoeff_apply_eq_inner (e : Frame) (y : RealFourSpace) (i : Fin 4) : e.connectionFormICoeff y i = innerSL ℝ (imaginaryUnits 0) (e.selfDualConnectionForm y i) := by
  have := QuaternionicConnectionTensor.imCoords_eq_inner (e.selfDualConnectionForm y i) 0
  simp only [imCoords] at this
  simpa [Frame.connectionFormICoeff] using this

theorem uniformFirstOrderBound_connectionFormICoeff : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1.connectionFormICoeff :=
  (UniformFirstOrderBound.toLp fun i => (uniformFirstOrderBound_selfDualConnectionForm i).continuousLinearMap_comp (innerSL ℝ (imaginaryUnits 0))).congr_of_eq (by
    funext d y; ext i; simp only [connectionFormICoeff_apply_eq_inner])

theorem uniformFirstOrderBound_connectionFormJKPart (i : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d y => d.1.connectionFormJKPart y i :=
  ((uniformFirstOrderBound_selfDualConnectionForm i).sub (((uniformFirstOrderBound_connectionFormICoeff.apply i)).smul (UniformFirstOrderBound.const (imaginaryUnits 0)))).congr_of_eq (by
    funext d y; simp [Frame.connectionFormJKPart])

theorem exists_norm_directionalDeriv_le_of_uniformFirstOrderBound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Frame × (RealFourSpace → ℝ) × (RealFourSpace → ℝ) → RealFourSpace → W} (hg : UniformFirstOrderBound (BoundedSecondOrderDataAt K) g) :
    ∃ C, ∀ d x, BoundedSecondOrderDataAt K d x → ∀ i, ‖d.1.directionalDeriv i (g d) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg
  have hv : ∀ i, UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1.basisVector i := uniformFirstOrderBound_basisVector
  choose Cv hCv using hv
  refine ⟨C * ∑ i, |Cv i|, fun d x hS i => ?_⟩
  have h1 := hC d x hS
  have h2 := hCv i d x hS
  calc ‖d.1.directionalDeriv i (g d) x‖ = ‖fderiv ℝ (g d) x (d.1.basisVector i x)‖ := rfl
    _ ≤ ‖fderiv ℝ (g d) x‖ * ‖d.1.basisVector i x‖ := (fderiv ℝ (g d) x).le_opNorm _
    _ ≤ C * ∑ i, |Cv i| := by
        apply mul_le_mul h1.norm_fderiv_le _ (norm_nonneg _) h1.nonneg
        exact h2.norm_le.trans ((le_abs_self _).trans (Finset.single_le_sum
          (f := fun i => |Cv i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

theorem exists_forall_of_finite_of_monotone {α : Type*} [Fintype α] {P : α → ℝ → Prop} (hmono : ∀ a C D, P a C → C ≤ D → P a D)
    (h : ∀ a, ∃ C, P a C) : ∃ C, ∀ a, P a C := by
  choose C hC using h
  exact ⟨∑ a, |C a|, fun a => hmono a _ _ (hC a) ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))⟩

theorem exists_forall_connectionCoeff_bound : ∃ L, ∀ t : Fin 4 × Fin 4 × Fin 4, ∀ d x, BoundedSecondOrderDataAt K d x →
    |d.1.connectionCoeff t.1 t.2.1 t.2.2 x| ≤ L ∧ |d.1.structureCoeff t.1 t.2.1 t.2.2 x| ≤ L ∧
      ∀ i, |d.1.directionalDeriv i (d.1.connectionCoeff t.1 t.2.1 t.2.2) x| ≤ L := by
  refine exists_forall_of_finite_of_monotone (fun t C D h hCD d x hS => ?_) (fun t => ?_)
  · obtain ⟨h1, h2, h3⟩ := h d x hS
    exact ⟨h1.trans hCD, h2.trans hCD, fun i => (h3 i).trans hCD⟩
  obtain ⟨C1, h1⟩ := (uniformFirstOrderBound_connectionCoeff (K := K) t.1 t.2.1 t.2.2).exists_norm_le
  obtain ⟨C2, h2⟩ := (uniformFirstOrderBound_structureCoeff (K := K) t.1 t.2.1 t.2.2).exists_norm_le
  obtain ⟨C3, h3⟩ := exists_norm_directionalDeriv_le_of_uniformFirstOrderBound (uniformFirstOrderBound_connectionCoeff (K := K) t.1 t.2.1 t.2.2)
  refine ⟨|C1| + |C2| + |C3|, fun d x hS => ⟨?_, ?_, fun i => ?_⟩⟩
  · have := h1 d x hS; rw [Real.norm_eq_abs] at this
    have := le_abs_self C1; have := abs_nonneg C2; have := abs_nonneg C3; linarith
  · have := h2 d x hS; rw [Real.norm_eq_abs] at this
    have := le_abs_self C2; have := abs_nonneg C1; have := abs_nonneg C3; linarith
  · have := h3 d x hS i; rw [Real.norm_eq_abs] at this
    have := le_abs_self C3; have := abs_nonneg C1; have := abs_nonneg C2; linarith

theorem exists_abs_scalarCurvature_le [Fact CurvatureOfInducedConnections] : ∃ C, ∀ d x, BoundedSecondOrderDataAt K d x → |d.1.scalarCurvature x| ≤ C := by
  obtain ⟨L, hL⟩ := exists_forall_connectionCoeff_bound (K := K)
  refine ⟨16 * (2 * L + 12 * L ^ 2), fun d x hS => ?_⟩
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (0, 0, 0) d x hS).1
  obtain ⟨U, he, -, -, -, -, -, hx⟩ := id hS
  have hp : ∀ a b : ℝ, |a| ≤ L → |b| ≤ L → |a * b| ≤ L ^ 2 := fun a b ha hb => by
    rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) hL0
  have key : ∀ i j k l, |d.1.curvatureTensor x i j k l| ≤ 2 * L + 12 * L ^ 2 := by
    intro i j k l
    rw [(Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he x hx]
    have hA := (hL (j, k, l) d x hS).2.2 i
    have hB := (hL (i, k, l) d x hS).2.2 j
    have hX : |∑ m, (d.1.connectionCoeff j k m x * d.1.connectionCoeff i m l x - d.1.connectionCoeff i k m x * d.1.connectionCoeff j m l x)| ≤
        4 * (2 * L ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 2 * L ^ 2) fun m _ => ?_).trans (le_of_eq (by simp))
      refine (abs_sub _ _).trans ?_
      have := hp _ _ (hL (j, k, m) d x hS).1 (hL (i, m, l) d x hS).1
      have := hp _ _ (hL (i, k, m) d x hS).1 (hL (j, m, l) d x hS).1
      linarith
    have hY : |∑ m, d.1.structureCoeff i j m x * d.1.connectionCoeff m k l x| ≤ 4 * L ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => L ^ 2) fun m _ => ?_).trans (le_of_eq (by simp))
      exact hp _ _ (hL (i, j, m) d x hS).2.1 (hL (m, k, l) d x hS).1
    rw [abs_le] at hA hB hX hY ⊢
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hX.1, hX.2, hY.1, hY.2]
  simp only [Frame.scalarCurvature, Frame.contractedCurvature]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => key i j j i)).trans (le_of_eq ?_)
  simp; ring

end MonopoleEquations.LocalSupremumBound
