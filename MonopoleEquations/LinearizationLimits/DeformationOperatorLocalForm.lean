import MonopoleEquations.LinearizationLimits.CoupledOperatorOrthogonalSum
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace ShiftedInverseConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V)

theorem finrank_orthogonalSum (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] :
    Module.finrank ℝ (OrthogonalSum W W') = Module.finrank ℝ W + Module.finrank ℝ W' := by
  rw [(WithLp.linearEquiv 2 ℝ (W × W')).finrank_eq, Module.finrank_prod]
theorem finrank_piLp_const (k : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    Module.finrank ℝ (PiLp 2 (fun _ : Fin k => W)) = k * Module.finrank ℝ W := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin k → W)).finrank_eq, Module.finrank_pi_fintype]; simp
theorem finrank_deformationDomainFiber_eq_finrank_targetFiber (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ (DeformationDomainFiber r s V) = Module.finrank ℝ (DeformationTargetFiber r s V) := by
  simp only [DeformationDomainFiber, DeformationTargetFiber, SelfDualTensor, CotangentTensor, finrank_orthogonalSum, finrank_piLp_const]; ring

@[simp] theorem orthogonalSumFst_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (a : W) (b : W') : orthogonalSumFst W W' (orthogonalSumMk a b) = a := rfl
@[simp] theorem orthogonalSumSnd_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (a : W) (b : W') : orthogonalSumSnd W W' (orthogonalSumMk a b) = b := rfl

section
variable [Fact DeformationOperatorLocalCalculus]

theorem deformationOperator_eq_sum_add_zerothOrderTerm (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) {u : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : P.unperturbedDeformationOperator e A u x = ∑ i, P.deformationSymbol i (e.directionalDeriv i u x) + deformationZerothOrderTerm P e A x (u x) := by
  obtain ⟨h1, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  rw [h1 e A u x hu]
  simp only [covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib, deformationZerothOrderTerm, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply]

theorem adjointChiralCodiffOperator_eq_neg_sum_add_zerothOrderTerm (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) {u : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : P.adjointChiralCodiffOperator e A u x = -∑ i, P.adjointDeformationSymbol i (e.directionalDeriv i u x) + adjointDeformationZerothOrderTerm P e A x (u x) := by
  obtain ⟨-, h2, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  rw [h2 e A u x hu]
  simp only [covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib, adjointDeformationZerothOrderTerm, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    neg_add]

theorem firstOrderOperator_coupledSymbol_orthogonalSumMk (hP : P.IsQuaternionicUnitary) (m : ℝ) (e : Frame) (A : GaugePotential r s) {p : RealFourSpace → DeformationDomainFiber r s V} {q : RealFourSpace → DeformationTargetFiber r s V}
    {x : RealFourSpace} (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    firstOrderOperatorWithPotential e (coupledSymbol P) (coupledZerothOrderTerm P m e A) (fun y => orthogonalSumMk (p y) (q y)) x =
      orthogonalSumMk (P.unperturbedDeformationOperator e A p x - q x) (P.adjointChiralCodiffOperator e A q x + m • p x) := by
  unfold firstOrderOperatorWithPotential
  rw [Finset.sum_congr rfl fun i _ => by rw [directionalDeriv_orthogonalSumMk e i hp hq], deformationOperator_eq_sum_add_zerothOrderTerm P hP e A hp, adjointChiralCodiffOperator_eq_neg_sum_add_zerothOrderTerm P hP e A hq]
  apply orthogonalSum_ext
  · simp only [fst_add, fst_sum, coupledSymbol, coupledZerothOrderTerm, orthogonalSumProd_apply, orthogonalSumMk_fst, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.coe_sub', Pi.sub_apply, orthogonalSumFst_orthogonalSumMk, orthogonalSumSnd_orthogonalSumMk]
    abel
  · simp only [snd_add, snd_sum, coupledSymbol, coupledZerothOrderTerm, orthogonalSumProd_apply, orthogonalSumMk_snd, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, Finset.sum_neg_distrib, orthogonalSumFst_orthogonalSumMk, orthogonalSumSnd_orthogonalSumMk]
    abel

theorem deformationOperator_const (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (v : DeformationDomainFiber r s V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e A (fun _ => v) x = deformationZerothOrderTerm P e A x v := by
  rw [deformationOperator_eq_sum_add_zerothOrderTerm P hP e A (differentiableAt_const v)]; simp [Frame.directionalDeriv]

theorem adjointChiralCodiffOperator_const (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (v : DeformationTargetFiber r s V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (fun _ => v) x = adjointDeformationZerothOrderTerm P e A x v := by
  rw [adjointChiralCodiffOperator_eq_neg_sum_add_zerothOrderTerm P hP e A (differentiableAt_const v)]; simp [Frame.directionalDeriv]

theorem deformationOperator_congr_of_eventuallyEq (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) {p p' : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace}
    (h : p =ᶠ[𝓝 x] p') (hp : DifferentiableAt ℝ p x) : P.unperturbedDeformationOperator e A p x = P.unperturbedDeformationOperator e A p' x := by
  rw [deformationOperator_eq_sum_add_zerothOrderTerm P hP e A hp, deformationOperator_eq_sum_add_zerothOrderTerm P hP e A (hp.congr_of_eventuallyEq h.symm)]
  simp only [Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem adjointChiralCodiffOperator_congr_of_eventuallyEq (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) {p p' : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace}
    (h : p =ᶠ[𝓝 x] p') (hp : DifferentiableAt ℝ p x) : P.adjointChiralCodiffOperator e A p x = P.adjointChiralCodiffOperator e A p' x := by
  rw [adjointChiralCodiffOperator_eq_neg_sum_add_zerothOrderTerm P hP e A hp, adjointChiralCodiffOperator_eq_neg_sum_add_zerothOrderTerm P hP e A (hp.congr_of_eventuallyEq h.symm)]
  simp only [Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem inner_coupledSymbol_anticommutator (hP : P.IsQuaternionicUnitary) : ∀ i j v w, ⟪coupledSymbol P i v, coupledSymbol P j w⟫ + ⟪coupledSymbol P j v, coupledSymbol P i w⟫ =
    if i = j then 2 * ⟪v, w⟫ else 0 := by
  obtain ⟨-, -, h3, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  have hD := (h3 Frame.flat ∅ 0 ⟨isOpen_empty, contDiffOn_empty, fun _ h => h.elim⟩ contDiffOn_empty).1
  have cl2 := anticommutator_symm_of_finrank_eq (finrank_deformationDomainFiber_eq_finrank_targetFiber r s V) P.deformationSymbol P.adjointDeformationSymbol hD.adjoint_comp_add_adjoint_comp
  intro i j v w
  have e1 : ⟪P.deformationSymbol i v.fst, P.deformationSymbol j w.fst⟫ + ⟪P.deformationSymbol j v.fst, P.deformationSymbol i w.fst⟫ =
      ⟪v.fst, P.adjointDeformationSymbol i (P.deformationSymbol j w.fst) + P.adjointDeformationSymbol j (P.deformationSymbol i w.fst)⟫ := by
    rw [inner_add_right, hD.inner_apply_eq_inner_adjoint, hD.inner_apply_eq_inner_adjoint]
  have e2 : ⟪P.adjointDeformationSymbol i v.snd, P.adjointDeformationSymbol j w.snd⟫ + ⟪P.adjointDeformationSymbol j v.snd, P.adjointDeformationSymbol i w.snd⟫ =
      ⟪P.deformationSymbol j (P.adjointDeformationSymbol i v.snd) + P.deformationSymbol i (P.adjointDeformationSymbol j v.snd), w.snd⟫ := by
    rw [inner_add_left, hD.inner_apply_eq_inner_adjoint, hD.inner_apply_eq_inner_adjoint]
  have key : ⟪coupledSymbol P i v, coupledSymbol P j w⟫ + ⟪coupledSymbol P j v, coupledSymbol P i w⟫ =
      (⟪P.deformationSymbol i v.fst, P.deformationSymbol j w.fst⟫ + ⟪P.deformationSymbol j v.fst, P.deformationSymbol i w.fst⟫) +
      (⟪P.adjointDeformationSymbol i v.snd, P.adjointDeformationSymbol j w.snd⟫ + ⟪P.adjointDeformationSymbol j v.snd, P.adjointDeformationSymbol i w.snd⟫) := by
    simp only [coupledSymbol, orthogonalSumProd_apply]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪P.deformationSymbol i v.fst, P.deformationSymbol j w.fst⟫ + ⟪-P.adjointDeformationSymbol i v.snd, -P.adjointDeformationSymbol j w.snd⟫ +
      (⟪P.deformationSymbol j v.fst, P.deformationSymbol i w.fst⟫ + ⟪-P.adjointDeformationSymbol j v.snd, -P.adjointDeformationSymbol i w.snd⟫) = _
    rw [inner_neg_neg, inner_neg_neg]; ring
  rw [key, e1, e2, hD.adjoint_comp_add_adjoint_comp i j, cl2 j i]
  by_cases h : i = j
  · subst h
    have hvw : ⟪v, w⟫ = ⟪v.fst, w.fst⟫ + ⟪v.snd, w.snd⟫ := WithLp.prod_inner_apply v w
    simp only [if_true]
    rw [inner_smul_right, real_inner_smul_left, hvw]; ring
  · simp [h, Ne.symm h]

theorem contDiffOn_basisVector {e : Frame} {O : Set RealFourSpace} (he : e.IsSmoothOn O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) O := he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_zerothOrderTerms (hP : P.IsQuaternionicUnitary) {e : Frame} {A : GaugePotential r s} {O : Set RealFourSpace} (he : e.IsSmoothOn O)
    (hA : ContDiffOn ℝ ∞ A O) : ContDiffOn ℝ ∞ (deformationZerothOrderTerm P e A) O ∧ ContDiffOn ℝ ∞ (adjointDeformationZerothOrderTerm P e A) O := by
  obtain ⟨-, -, h3, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  obtain ⟨-, hp, hm⟩ := h3 e O A he hA
  have e1 : ∀ i, ContDiffOn ℝ ∞ (fun x => P.deformationSymbol i ∘L P.domainFiberConnection e A x i) O := fun i =>
    ((ContinuousLinearMap.compL ℝ (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) (DeformationTargetFiber r s V)) (P.deformationSymbol i)).contDiff.comp_contDiffOn
      ((contDiffOn_pi.1 hp.contDiffOn) i)
  have e2 : ∀ i, ContDiffOn ℝ ∞ (fun x => P.adjointDeformationSymbol i ∘L P.targetFiberConnection e A x i) O := fun i =>
    ((ContinuousLinearMap.compL ℝ (DeformationTargetFiber r s V) (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)) (P.adjointDeformationSymbol i)).contDiff.comp_contDiffOn
      ((contDiffOn_pi.1 hm.contDiffOn) i)
  refine ⟨?_, ?_⟩
  · have := ContDiffOn.sum (s := Finset.univ) fun i _ => e1 i
    exact this.congr fun x _ => by simp [deformationZerothOrderTerm]
  · have := (ContDiffOn.sum (s := Finset.univ) fun i _ => e2 i).neg
    exact this.congr fun x _ => by simp [adjointDeformationZerothOrderTerm]

theorem differentiableAt_of_contDiffOn_of_isOpen {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : RealFourSpace → W} {O : Set RealFourSpace}
    (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) {y : RealFourSpace} (hy : y ∈ O) : DifferentiableAt ℝ u y :=
  ((hu.differentiableOn (by simp)) y hy).differentiableAt (hO.mem_nhds hy)

theorem contDiffOn_deformationOperator (hP : P.IsQuaternionicUnitary) {e : Frame} {A : GaugePotential r s} {u : RealFourSpace → DeformationDomainFiber r s V} {O : Set RealFourSpace}
    (he : e.IsSmoothOn O) (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (P.unperturbedDeformationOperator e A u) O := by
  have hf : ContDiffOn ℝ ∞ (fun y => ∑ i, P.deformationSymbol i (fderiv ℝ u y (e.basisVector i y)) + deformationZerothOrderTerm P e A y (u y)) O :=
    ContDiffOn.add (ContDiffOn.sum (s := Finset.univ) fun i _ => (P.deformationSymbol i).contDiff.comp_contDiffOn
      ((hu.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)))
      ((contDiffOn_zerothOrderTerms P hP he hA).1.clm_apply hu)
  refine hf.congr fun y hy => ?_
  rw [deformationOperator_eq_sum_add_zerothOrderTerm P hP e A (differentiableAt_of_contDiffOn_of_isOpen he.isOpen hu hy)]; rfl

theorem exists_contDiff_clm_positiveGaugeAction (hP : P.IsQuaternionicUnitary) : ∃ G : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V, ContDiff ℝ ∞ G ∧ G 1 = 1 ∧
    ∀ g u, G g u = P.positiveGaugeAction g u := by
  obtain ⟨-, -, -, -, -, -, -, ⟨Gp, Gm, h1, h2, h3, h4, h5, h6⟩, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  exact ⟨Gp, h1, h3, h5⟩
theorem exists_contDiff_clm_negativeGaugeAction (hP : P.IsQuaternionicUnitary) : ∃ G : GaugeAmbientAlgebra r s → DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V, ContDiff ℝ ∞ G ∧ G 1 = 1 ∧
    ∀ g u, G g u = P.negativeGaugeAction g u := by
  obtain ⟨-, -, -, -, -, -, -, ⟨Gp, Gm, h1, h2, h3, h4, h5, h6⟩, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  exact ⟨Gm, h2, h4, h6⟩

theorem contDiffOn_positiveGaugeAction (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s} {u : RealFourSpace → DeformationDomainFiber r s V} {O : Set RealFourSpace}
    (hg : ContDiffOn ℝ ∞ g O) (hu : ContDiffOn ℝ ∞ u O) : ContDiffOn ℝ ∞ (fun y => P.positiveGaugeAction (g y) (u y)) O := by
  obtain ⟨G, hG, -, hGe⟩ := exists_contDiff_clm_positiveGaugeAction P hP
  exact ((hG.comp_contDiffOn hg).clm_apply hu).congr fun y _ => (hGe _ _).symm
theorem contDiffOn_negativeGaugeAction (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s} {u : RealFourSpace → DeformationTargetFiber r s V} {O : Set RealFourSpace}
    (hg : ContDiffOn ℝ ∞ g O) (hu : ContDiffOn ℝ ∞ u O) : ContDiffOn ℝ ∞ (fun y => P.negativeGaugeAction (g y) (u y)) O := by
  obtain ⟨G, hG, -, hGe⟩ := exists_contDiff_clm_negativeGaugeAction P hP
  exact ((hG.comp_contDiffOn hg).clm_apply hu).congr fun y _ => (hGe _ _).symm

theorem positiveGaugeAction_add (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (u v : DeformationDomainFiber r s V) : P.positiveGaugeAction g (u + v) = P.positiveGaugeAction g u + P.positiveGaugeAction g v := by
  obtain ⟨G, -, -, hGe⟩ := exists_contDiff_clm_positiveGaugeAction P hP; simp only [← hGe, map_add]
theorem positiveGaugeAction_smul (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (c : ℝ) (u : DeformationDomainFiber r s V) : P.positiveGaugeAction g (c • u) = c • P.positiveGaugeAction g u := by
  obtain ⟨G, -, -, hGe⟩ := exists_contDiff_clm_positiveGaugeAction P hP; simp only [← hGe, map_smul]
theorem positiveGaugeAction_zero (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : P.positiveGaugeAction g 0 = 0 := by
  obtain ⟨G, -, -, hGe⟩ := exists_contDiff_clm_positiveGaugeAction P hP; simp only [← hGe, map_zero]
theorem negativeGaugeAction_smul (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (c : ℝ) (u : DeformationTargetFiber r s V) : P.negativeGaugeAction g (c • u) = c • P.negativeGaugeAction g u := by
  obtain ⟨G, -, -, hGe⟩ := exists_contDiff_clm_negativeGaugeAction P hP; simp only [← hGe, map_smul]
theorem negativeGaugeAction_zero (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : P.negativeGaugeAction g 0 = 0 := by
  obtain ⟨G, -, -, hGe⟩ := exists_contDiff_clm_negativeGaugeAction P hP; simp only [← hGe, map_zero]

theorem positiveGaugeAction_positiveGaugeAction_star (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : DeformationDomainFiber r s V) :
    P.positiveGaugeAction g (P.positiveGaugeAction (star g) v) = v := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  obtain ⟨G, -, hG1, hGe⟩ := exists_contDiff_clm_positiveGaugeAction P hP
  rw [← ((h7 g hg).2.2 (star g) (Unitary.star_mem hg)).1, Unitary.mul_star_self_of_mem hg, ← hGe, hG1]; rfl
theorem negativeGaugeAction_negativeGaugeAction_star (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : DeformationTargetFiber r s V) :
    P.negativeGaugeAction g (P.negativeGaugeAction (star g) v) = v := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  obtain ⟨G, -, hG1, hGe⟩ := exists_contDiff_clm_negativeGaugeAction P hP
  rw [← ((h7 g hg).2.2 (star g) (Unitary.star_mem hg)).2, Unitary.mul_star_self_of_mem hg, ← hGe, hG1]; rfl

theorem deformationOperator_gaugeTransform (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) {x : RealFourSpace} (hx : x ∈ U)
    {u : RealFourSpace → DeformationDomainFiber r s V} (hu : DifferentiableAt ℝ u x) :
    P.unperturbedDeformationOperator e (gaugeTransform e g A) (fun y => P.positiveGaugeAction (g y) (u y)) x = P.negativeGaugeAction (g x) (P.unperturbedDeformationOperator e A u x) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  exact ((h9 e U A g he hA hg x hx).1 u hu).1
theorem adjointChiralCodiffOperator_gaugeTransform (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) {x : RealFourSpace} (hx : x ∈ U)
    {u : RealFourSpace → DeformationTargetFiber r s V} (hu : DifferentiableAt ℝ u x) :
    P.adjointChiralCodiffOperator e (gaugeTransform e g A) (fun y => P.negativeGaugeAction (g y) (u y)) x = P.positiveGaugeAction (g x) (P.adjointChiralCodiffOperator e A u x) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  exact (h9 e U A g he hA hg x hx).2 u hu

end

end ShiftedInverseConvergence
end MonopoleEquations
