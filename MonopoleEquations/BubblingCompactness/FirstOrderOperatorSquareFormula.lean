import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
import MonopoleEquations.BubblingCompactness.SpinorFieldWeightCalculus
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorSquare
open SpinorFieldWeight

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem covariantDerivAlong_map {e : Frame} {Γ : Connection W} {Γ' : Connection W'} {x : RealFourSpace} (i : Fin 4) (L : W →L[ℝ] W')
    (hc : ∀ v, Γ' x i (L v) = L (Γ x i v)) {f : RealFourSpace → W} (hf : DifferentiableAt ℝ f x) :
    covariantDerivAlong e Γ' i (fun y => L (f y)) x = L (covariantDerivAlong e Γ i f x) := by
  simp only [covariantDerivAlong, directionalDeriv_continuousLinearMap_comp i L hf, map_add, hc]

theorem sum_sum_anticomm_apply_eq_diag_add_half_antisymm (a : Fin 4 → Fin 4 → (W →L[ℝ] W))
    (ha : ∀ i j v, a i j v + a j i v = if i = j then (2 : ℝ) • v else 0)
    (M : Fin 4 → Fin 4 → W) :
    ∑ j, ∑ i, a j i (M j i) =
      ∑ i, M i i + (1 / 2 : ℝ) • ∑ j, ∑ i, a j i (M j i - M i j) := by
  have h1 : ∑ j, ∑ i, a j i (M j i - M i j) =
      ∑ j, ∑ i, a j i (M j i) - ∑ j, ∑ i, a i j (M j i) := by
    simp only [map_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have h2 : ∀ j i, a i j (M j i) = -a j i (M j i) + if i = j then (2 : ℝ) • M j i else 0 := by
    intro j i
    rw [← ha i j (M j i)]
    abel
  simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
  rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.smul_sum]
  module

theorem firstOrderOperator_comp_eq_sumCovariantDerivSq_add_curvature (hcomm : CovariantDerivCommutatorIdentities) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)} {u : RealFourSpace → W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (hcl : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0)
    (hpar : ∀ x i j v, Γ' x i (γ j v) = γ j (Γ x i v)) {x : RealFourSpace} (hx : x ∈ U) :
    covariantFirstOrderOperator e Γ' γs (covariantFirstOrderOperator e Γ γ u) x = sumCovariantDerivSq e Γ u x + (1 / 2 : ℝ) • ∑ j, ∑ i, (γs j ∘L γ i)
      (curvature e Γ x j i (u x) + ∑ k, e.structureCoeff j i k x • covariantDerivAlong e Γ k u x) := by
  have dN : ∀ i, DifferentiableAt ℝ (covariantDerivAlong e Γ i u) x :=
    fun i => differentiableAt_of_contDiffOn he.isOpen (contDiffOn_covariantDerivAlong_of_contDiffOn he hΓ i hu) hx
  have s4 : ∀ j, covariantDerivAlong e Γ' j (covariantFirstOrderOperator e Γ γ u) x = ∑ i, γ i (covariantDerivAlong e Γ j (covariantDerivAlong e Γ i u) x) := by
    intro j
    have h0 : covariantFirstOrderOperator e Γ γ u = fun y => ∑ i, γ i (covariantDerivAlong e Γ i u y) := rfl
    rw [h0, covariantDerivAlong_sum_of_differentiableAt (f := fun i y => γ i (covariantDerivAlong e Γ i u y)) Finset.univ j
      (fun i _ => (γ i).differentiableAt.comp x (dN i))]
    exact Finset.sum_congr rfl fun i _ => covariantDerivAlong_map j (γ i) (hpar x j i) (dN i)
  have s5 : ∀ j i, covariantDerivAlong e Γ j (covariantDerivAlong e Γ i u) x - covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x =
      curvature e Γ x j i (u x) + ∑ k, e.structureCoeff j i k x • covariantDerivAlong e Γ k u x :=
    fun j i => (hcomm W e U Γ u he hΓ hu).2.1 x hx j i
  have q := sum_sum_anticomm_apply_eq_diag_add_half_antisymm (fun j i => γs j ∘L γ i) (fun i j v => hcl i j v)
    (fun j i => covariantDerivAlong e Γ j (covariantDerivAlong e Γ i u) x)
  simp only [s5] at q
  have h1 : covariantFirstOrderOperator e Γ' γs (covariantFirstOrderOperator e Γ γ u) x =
      ∑ j, ∑ i, (γs j ∘L γ i) (covariantDerivAlong e Γ j (covariantDerivAlong e Γ i u) x) := by
    have h2 : covariantFirstOrderOperator e Γ' γs (covariantFirstOrderOperator e Γ γ u) x = ∑ j, γs j (covariantDerivAlong e Γ' j (covariantFirstOrderOperator e Γ γ u) x) := rfl
    rw [h2]
    simp only [s4, map_sum, ContinuousLinearMap.comp_apply]
  rw [h1, q]
  rfl
end

section
variable {ι R W W' : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem hasWeight_sumCovariantDerivSq_of_firstOrderOperator_comp [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hcomm : CovariantDerivCommutatorIdentities) {F : FramedScaleFamily ι} {ΓR : ι → Connection R}
    {Γ : ι → Connection W} {Γ' : ι → Connection W'} {B : R →L[ℝ] W →L[ℝ] W} {f : Fin 4 → Fin 4 → ι → RealFourSpace → R}
    {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}
    (hB : ∀ n x i u v, Γ n x i (B u v) = B (ΓR n x i u) v + B u (Γ n x i v))
    (hcurv : ∀ n, ∀ x ∈ F.domain n, ∀ i j, curvature (F.frame n) (Γ n) x i j = B (f i j n x))
    (hf : ∀ i j, F.HasWeight ΓR (f i j) 2 2)
    (hc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1)
    (hcl : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0)
    (hpar : ∀ n x i j, (∀ v, Γ' n x i (γ j v) = γ j (Γ n x i v)) ∧
      ∀ v, Γ n x i (γs j v) = γs j (Γ' n x i v))
    {u : ι → RealFourSpace → W} {w : ℕ} (hw : 1 ≤ w) (hu : F.HasWeight Γ u w w)
    (hD : F.HasWeight Γ (fun n => covariantFirstOrderOperator (F.frame n) (Γ' n) γs (covariantFirstOrderOperator (F.frame n) (Γ n) γ (u n))) (w + 2) (w + 1)) :
    F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (u n)) (w + 2) (w + 1) := by
  have hΓ := hu.contDiffOn_connection
  have h1 : ∀ j i, F.HasWeight Γ (fun n x => B (f j i n x) (u n x)) (w + 2) (w + 1) := by
    intro j i
    have h := hasWeight_bilinear B hΓ hB (hasWeight_of_le_jetOrder (hf j i) (show 2 ≤ w + 1 by omega))
      (hasWeight_of_le_jetOrder hu (show w ≤ w + 1 by omega))
    rwa [show 2 + w = w + 2 by omega] at h
  have h2 : ∀ j i k, F.HasWeight Γ (fun n x => (F.frame n).structureCoeff j i k x •
      ContinuousLinearMap.id ℝ W (covariantDerivAlong (F.frame n) (Γ n) k (u n) x)) (w + 2) (w + 1) := by
    intro j i k
    have h := hasWeight_function_smul_map (ContinuousLinearMap.id ℝ W) (by intro n x i' v; simp)
      (hasWeight_of_le_jetOrder (hc j i k) (show 1 ≤ w + 1 by omega)) (hasWeight_covariantDerivAlong k hu)
    rwa [show 1 + (w + 1) = w + 2 by omega] at h
  have h3 : ∀ j i, F.HasWeight Γ (fun n x => (γs j ∘L γ i) (B (f j i n x) (u n x) +
      ∑ k, (F.frame n).structureCoeff j i k x • ContinuousLinearMap.id ℝ W (covariantDerivAlong (F.frame n) (Γ n) k (u n) x)))
      (w + 2) (w + 1) := fun j i =>
    hasWeight_map (γs j ∘L γ i) hΓ (by
        intro n x a v
        simp only [ContinuousLinearMap.comp_apply, (hpar n x a j).2, (hpar n x a i).1])
      (hasWeight_add (h1 j i) (hasWeight_sum Finset.univ hΓ fun k _ => h2 j i k))
  have h4 := hasWeight_sub hD (hasWeight_smul (1 / 2 : ℝ) (hasWeight_sum Finset.univ hΓ fun j _ =>
    hasWeight_sum Finset.univ hΓ fun i _ => h3 j i))
  refine hasWeight_congr h4 ?_
  intro n x hx
  beta_reduce
  rw [firstOrderOperator_comp_eq_sumCovariantDerivSq_add_curvature hcomm (F.frame_isSmoothOn n) (hΓ n) (hu.contDiffOn_section n) hcl (fun x i j v => (hpar n x i j).1 v) hx]
  simp only [hcurv n x hx, ContinuousLinearMap.id_apply, add_sub_cancel_right]
end

end FirstOrderOperatorSquare

theorem firstOrderSystemSumCovariantDerivSqHasWeight_holds [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] : FirstOrderSystemSumCovariantDerivSqHasWeight := by
  intro ι R W W' _ _ _ _ _ _ F ΓR Γ Γ' B f γ γs hB hcurv hf hc hcl hpar u w hw hu
  have hcomm : CovariantDerivCommutatorIdentities := Fact.out
  have second := fun hD => FirstOrderOperatorSquare.hasWeight_sumCovariantDerivSq_of_firstOrderOperator_comp (γ := γ) (γs := γs) (Γ' := Γ') hcomm hB hcurv hf hc
    hcl hpar hw hu hD
  refine ⟨fun hD => second ?_, fun _ hD => second hD⟩
  exact SpinorFieldWeight.hasWeight_congr (SpinorFieldWeight.hasWeight_sum Finset.univ hu.contDiffOn_connection fun j _ =>
    SpinorFieldWeight.hasWeight_map (γs j) hu.contDiffOn_connection (fun n x a v => (hpar n x a j).2 v)
      (SpinorFieldWeight.hasWeight_covariantDerivAlong j hD)) (by intro n x _; rfl)

instance instFactSpinorOperatorTermHasWeight [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] :
    Fact FirstOrderSystemSumCovariantDerivSqHasWeight := ⟨firstOrderSystemSumCovariantDerivSqHasWeight_holds⟩

end MonopoleEquations
