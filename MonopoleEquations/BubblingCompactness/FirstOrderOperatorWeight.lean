import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorWeight

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem firstOrderOperator_congr {e : Frame} {Γ : Connection W} {γ : Fin 4 → (W →L[ℝ] W')} {f g : RealFourSpace → W} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) : covariantFirstOrderOperator e Γ γ f x = covariantFirstOrderOperator e Γ γ g x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem firstOrderOperator_add {e : Frame} {Γ : Connection W} {γ : Fin 4 → (W →L[ℝ] W')} {f g : RealFourSpace → W} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    covariantFirstOrderOperator e Γ γ (fun y => f y + g y) x = covariantFirstOrderOperator e Γ γ f x + covariantFirstOrderOperator e Γ γ g x := by
  have hd : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hd, ContinuousLinearMap.add_apply, map_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

theorem firstOrderOperator_eq_add_of_connection_eq {κ : Type} [Fintype κ] {e : Frame} {Γ Γ0 : Connection W} {γ : Fin 4 → (W →L[ℝ] W')}
    {a : Fin 4 → κ → ℝ} {S : κ → W →L[ℝ] W} {u : RealFourSpace → W} {x : RealFourSpace}
    (h : ∀ i, Γ x i = Γ0 x i + ∑ c, a i c • S c) :
    covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ0 γ u x + ∑ i, γ i (∑ c, a i c • S c (u x)) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_add, ← Finset.sum_add_distrib, add_assoc]
end

section
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {F : FramedScaleFamily ι}

theorem hasWeight_smul_of_hasWeight_zero [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] {Γ : ι → Connection W} (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n))
    {a : ι → RealFourSpace → ℝ} {s : ι → RealFourSpace → W} {w d : ℕ} (ha : F.HasWeight (fun _ => (0 : Connection ℝ)) a 0 0)
    (hs : F.HasWeight Γ s w d) : F.HasWeight Γ (fun n x => a n x • s n x) w d := by
  have ha' := ((Fact.out : HasWeightLinearityRules) ι ℝ ℝ F (fun _ => 0) (fun _ => 0)).2.1 a 0 0 d ha (Nat.zero_le _)
  have h := (Fact.out : HasWeightBilinearRule) ι ℝ W W F (fun _ => 0) Γ Γ (ContinuousLinearMap.lsmul ℝ ℝ) hΓ
    (by intro n x i c v; simp [map_smul]) a s 0 w d ha' hs
  rw [zero_add] at h
  exact h

theorem hasWeight_congr [Fact HasWeightLinearityRules] {Γ : ι → Connection W} {s s' : ι → RealFourSpace → W} {w d : ℕ} (h : F.HasWeight Γ s w d)
    (he : ∀ n, ∀ x ∈ F.domain n, s' n x = s n x) : F.HasWeight Γ s' w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).1 s s' w d h he

theorem hasWeight_mono [Fact HasWeightLinearityRules] {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {w d d' : ℕ} (h : F.HasWeight Γ s w d)
    (hd : d ≤ d') : F.HasWeight Γ s w d' :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.1 s w d d' h hd

theorem hasWeight_add [Fact HasWeightLinearityRules] {Γ : ι → Connection W} {s s' : ι → RealFourSpace → W} {w d : ℕ} (h : F.HasWeight Γ s w d)
    (h' : F.HasWeight Γ s' w d) : F.HasWeight Γ (fun n x => s n x + s' n x) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.1 s s' w d h h'

theorem hasWeight_sum [Fact HasWeightLinearityRules] {κ : Type} (S : Finset κ) {Γ : ι → Connection W} {s : κ → ι → RealFourSpace → W}
    {w d : ℕ} (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) (h : ∀ a ∈ S, F.HasWeight Γ (s a) w d) :
    F.HasWeight Γ (fun n x => ∑ a ∈ S, s a n x) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.1 κ S s w d hΓ h

theorem hasWeight_map [Fact HasWeightLinearityRules] (L : W →L[ℝ] W') {Γ : ι → Connection W} {Γ' : ι → Connection W'}
    {s : ι → RealFourSpace → W} {w d : ℕ} (hΓ' : ∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n))
    (hi : ∀ n x i v, Γ' n x i (L v) = L (Γ n x i v)) (h : F.HasWeight Γ s w d) :
    F.HasWeight Γ' (fun n x => L (s n x)) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W' F Γ Γ').2.2.2.2.1 L s w d hΓ' hi h

theorem hasWeight_covariantDerivAlong [Fact HasWeightLinearityRules] {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {w d : ℕ} (i : Fin 4)
    (h : F.HasWeight Γ s w d) : F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i (s n)) (w + 1) (d + 1) :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.2.2 s w d i h

theorem hasWeight_of_weight_le [Fact HasWeightMonotoneAndBoundedSections] (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) {Γ : ι → Connection W}
    {s : ι → RealFourSpace → W} {w w' d : ℕ} (h : F.HasWeight Γ s w d) (hw : w ≤ w') : F.HasWeight Γ s w' d :=
  ((Fact.out : HasWeightMonotoneAndBoundedSections) ι W F Γ h1).1 s w w' d h hw

def zerothOrderConnectionTerm (γ : Fin 4 → (W' →L[ℝ] W)) (S : Fin 4 × Fin 4 → W' →L[ℝ] W') (e : Frame) (χ : RealFourSpace → W')
    (y : RealFourSpace) : W := ∑ i, γ i (∑ c : Fin 4 × Fin 4, e.connectionCoeff i c.1 c.2 y • S c (χ y))

theorem hasWeight_zerothOrderConnectionTerm [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] {Γa : ι → Connection W'} {Γb : ι → Connection W}
    (γ : Fin 4 → (W' →L[ℝ] W)) (S : Fin 4 × Fin 4 → W' →L[ℝ] W')
    (hΓa : ∀ n, ContDiffOn ℝ ∞ (Γa n) (F.domain n)) (hΓb : ∀ n, ContDiffOn ℝ ∞ (Γb n) (F.domain n))
    (hS : ∀ c n x i v, Γa n x i (S c v) = S c (Γa n x i v))
    (hγ : ∀ j n x i v, Γb n x i (γ j v) = γ j (Γa n x i v))
    (hlcc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).connectionCoeff i j k) 0 0)
    {χ : ι → RealFourSpace → W'} {w d : ℕ} (hχ : F.HasWeight Γa χ w d) :
    F.HasWeight Γb (fun n => zerothOrderConnectionTerm γ S (F.frame n) (χ n)) w d :=
  hasWeight_congr (hasWeight_sum Finset.univ hΓb fun i _ => hasWeight_map (γ i) hΓb (hγ i)
    (hasWeight_sum Finset.univ hΓa fun c _ => hasWeight_smul_of_hasWeight_zero hΓa (hlcc i c.1 c.2) (hasWeight_map (S c) hΓa (hS c) hχ)))
    (fun _ _ _ => rfl)

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiffOn_associatedConnection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) {A : GaugePotential r s} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (associatedConnection ρ A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have h2 : ContDiffOn ℝ ∞ (fun x => (A x) i) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA
  exact ρ.contDiff.comp_contDiffOn h2

theorem firstOrderOperator_comp_eq_neg_deformationOperator_comp {P : QuaternionicRepresentation r s V} {Lp Lm Gp Sp Sneg} (hW : DeformationConnectionSplitting P Lp Lm Gp Sp Sneg)
    (hDp : ∀ e A (u : RealFourSpace → DeformationDomainFiber r s V) x, DifferentiableAt ℝ u x →
      P.unperturbedDeformationOperator e A u x = covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol u x)
    (hDm : ∀ e A (u : RealFourSpace → DeformationTargetFiber r s V) x, DifferentiableAt ℝ u x →
      P.adjointChiralCodiffOperator e A u x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol u x)
    {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {A : GaugePotential r s} {u : RealFourSpace → DeformationDomainFiber r s V}
    (hud : ∀ y ∈ U, DifferentiableAt ℝ u y)
    (hwd : ∀ y ∈ U, DifferentiableAt ℝ (covariantFirstOrderOperator e (associatedConnection Lp A) P.deformationSymbol u) y)
    (hzd : ∀ y ∈ U, DifferentiableAt ℝ (zerothOrderConnectionTerm P.deformationSymbol Sp e u) y) {x : RealFourSpace} (hx : x ∈ U) :
    covariantFirstOrderOperator e (associatedConnection Lm A) P.adjointDeformationSymbol (covariantFirstOrderOperator e (associatedConnection Lp A) P.deformationSymbol u) x =
      -(P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x +
        zerothOrderConnectionTerm P.adjointDeformationSymbol Sneg e (fun y => covariantFirstOrderOperator e (associatedConnection Lp A) P.deformationSymbol u y + zerothOrderConnectionTerm P.deformationSymbol Sp e u y) x +
        covariantFirstOrderOperator e (associatedConnection Lm A) P.adjointDeformationSymbol (zerothOrderConnectionTerm P.deformationSymbol Sp e u) x) := by
  have hv : P.unperturbedDeformationOperator e A u =ᶠ[𝓝 x] fun y => covariantFirstOrderOperator e (associatedConnection Lp A) P.deformationSymbol u y + zerothOrderConnectionTerm P.deformationSymbol Sp e u y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hDp e A u y (hud y hy), firstOrderOperator_eq_add_of_connection_eq (hW.domainConnection_eq e A y)]
    rfl
  have hvd : DifferentiableAt ℝ (fun y => covariantFirstOrderOperator e (associatedConnection Lp A) P.deformationSymbol u y + zerothOrderConnectionTerm P.deformationSymbol Sp e u y) x :=
    (hwd x hx).add (hzd x hx)
  have hDd : DifferentiableAt ℝ (P.unperturbedDeformationOperator e A u) x := hvd.congr_of_eventuallyEq hv
  rw [hDm e A _ x hDd, firstOrderOperator_congr hv, firstOrderOperator_eq_add_of_connection_eq (hW.targetConnection_eq e A x), firstOrderOperator_add (hwd x hx) (hzd x hx)]
  simp only [zerothOrderConnectionTerm]
  abel

end
end FirstOrderOperatorWeight

open FirstOrderOperatorWeight in
theorem sumCovariantDerivSqWeightOfOperatorSquareWeight_holds [Fact DeformationOperatorLocalCalculus] [Fact FirstOrderSystemSumCovariantDerivSqHasWeight] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections]
    [Fact FieldSpinorJetDensityInequalities] : SumCovariantDerivSqWeightOfOperatorSquareWeight := by
  intro r s V _ _ _ P τ hP Lp Lm Gp Sp Sneg hW ι F A h1 hFU hA hF u hu hDD
  have hDA := (Fact.out : DeformationOperatorLocalCalculus) r s V P τ hP
  have hΓ : ∀ n, ContDiffOn ℝ ∞ (associatedConnection Lp (A n)) (F.domain n) := hu.contDiffOn_connection
  have hΓ' : ∀ n, ContDiffOn ℝ ∞ (associatedConnection Lm (A n)) (F.domain n) := fun n => contDiffOn_associatedConnection Lm (hA n)
  have hO2 := ((Fact.out : HasWeightMonotoneAndBoundedSections) ι ℝ F (fun _ => 0) h1).2 hFU
  have hlcc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).connectionCoeff i j k) 0 0 := hO2.2.1
  have hc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1 := fun i j k =>
    hasWeight_mono (hasWeight_of_weight_le h1 (hO2.1 i j k) zero_le_one) zero_le_one
  have iPM : ∀ j, ∀ n x i v, associatedConnection Lm (A n) x i (P.deformationSymbol j v) = P.deformationSymbol j (associatedConnection Lp (A n) x i v) :=
    fun j n x i v => (hW.symbol_equivariant (A n x i) j).1 v
  have iMP : ∀ j, ∀ n x i v, associatedConnection Lp (A n) x i (P.adjointDeformationSymbol j v) = P.adjointDeformationSymbol j (associatedConnection Lm (A n) x i v) :=
    fun j n x i v => (hW.symbol_equivariant (A n x i) j).2 v
  have iSp : ∀ c, ∀ n x i v, associatedConnection Lp (A n) x i (Sp c v) = Sp c (associatedConnection Lp (A n) x i v) :=
    fun c n x i v => (hW.gaugeAction_comm_spin (A n x i) c).1 v
  have hcommS : ∀ c, ∀ n x i v, associatedConnection Lm (A n) x i (Sneg c v) = Sneg c (associatedConnection Lm (A n) x i v) :=
    fun c n x i v => (hW.gaugeAction_comm_spin (A n x i) c).2 v
  have hw : F.HasWeight (fun n => associatedConnection Lm (A n)) (fun n => covariantFirstOrderOperator (F.frame n) (associatedConnection Lp (A n)) P.deformationSymbol (u n)) 2 2 :=
    hasWeight_congr (hasWeight_sum Finset.univ hΓ' fun i _ => hasWeight_map (P.deformationSymbol i) hΓ' (iPM i) (hasWeight_covariantDerivAlong i hu))
      (fun _ _ _ => rfl)
  have hzp : F.HasWeight (fun n => associatedConnection Lm (A n)) (fun n => zerothOrderConnectionTerm P.deformationSymbol Sp (F.frame n) (u n)) 1 1 :=
    hasWeight_zerothOrderConnectionTerm P.deformationSymbol Sp hΓ hΓ' iSp iPM hlcc hu
  have hv : F.HasWeight (fun n => associatedConnection Lm (A n)) (fun n y => covariantFirstOrderOperator (F.frame n) (associatedConnection Lp (A n)) P.deformationSymbol (u n) y +
      zerothOrderConnectionTerm P.deformationSymbol Sp (F.frame n) (u n) y) 2 2 :=
    hasWeight_add hw (hasWeight_mono (hasWeight_of_weight_le h1 hzp (by norm_num)) (by norm_num))
  have hzm := hasWeight_of_weight_le h1 (hasWeight_zerothOrderConnectionTerm P.adjointDeformationSymbol Sneg hΓ' hΓ hcommS iMP hlcc hv) (show 2 ≤ 3 by norm_num)
  have hdz : F.HasWeight (fun n => associatedConnection Lp (A n))
      (fun n => covariantFirstOrderOperator (F.frame n) (associatedConnection Lm (A n)) P.adjointDeformationSymbol (zerothOrderConnectionTerm P.deformationSymbol Sp (F.frame n) (u n))) 3 2 :=
    hasWeight_of_weight_le h1 (hasWeight_congr (hasWeight_sum Finset.univ hΓ fun i _ => hasWeight_map (P.adjointDeformationSymbol i) hΓ (iMP i) (hasWeight_covariantDerivAlong i hzp))
      (fun _ _ _ => rfl)) (by norm_num)
  have hS := hasWeight_map (-ContinuousLinearMap.id ℝ (DeformationDomainFiber r s V)) hΓ (by intro n x i v; simp)
    (hasWeight_add (hasWeight_add hDD hzm) hdz)
  have hT : F.HasWeight (fun n => associatedConnection Lp (A n)) (fun n => covariantFirstOrderOperator (F.frame n) (associatedConnection Lm (A n)) P.adjointDeformationSymbol
      (covariantFirstOrderOperator (F.frame n) (associatedConnection Lp (A n)) P.deformationSymbol (u n))) 3 2 := by
    refine hasWeight_congr hS fun n x hx => ?_
    have hU := (F.frame_isSmoothOn n).isOpen
    have dif : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {f : RealFourSpace → W},
        ContDiffOn ℝ ∞ f (F.domain n) → ∀ y ∈ F.domain n, DifferentiableAt ℝ f y := fun h y hy =>
      (h.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy)
    rw [firstOrderOperator_comp_eq_neg_deformationOperator_comp hW hDA.1 hDA.2.1 hU (dif (hu.contDiffOn_section n)) (dif (hw.contDiffOn_section n)) (dif (hzp.contDiffOn_section n)) hx]
    simp
  have hB : ∀ n x i (a : InfinitesimalGaugeAlgebra r s) v, associatedConnection Lp (A n) x i (Lp a v) =
      Lp (adjointConnection (A n) x i a) v + Lp a (associatedConnection Lp (A n) x i v) := by
    intro n x i a v
    simp only [associatedConnection, adjointConnection, hW.isSkewAdjointRepresentation_domain.map_bracket, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
    abel
  have hcurv := ((Fact.out : FieldSpinorJetDensityInequalities) r s ι (DeformationDomainFiber r s V) Lp F.domain F.frame A (fun _ _ => 0) F.frame_isSmoothOn hW.isSkewAdjointRepresentation_domain hFU
    (fun n => ⟨hA n, contDiffOn_const⟩)).1.2.2
  have hDG := (Fact.out : FirstOrderSystemSumCovariantDerivSqHasWeight) ι (InfinitesimalGaugeAlgebra r s) (DeformationDomainFiber r s V) (DeformationTargetFiber r s V) F (fun n => adjointConnection (A n))
    (fun n => associatedConnection Lp (A n)) (fun n => associatedConnection Lm (A n)) Lp (fun i j n x => fieldStrength (F.frame n) (A n) x i j)
    P.deformationSymbol P.adjointDeformationSymbol hB hcurv hF hc hW.symbolMul_anticomm (fun n x i j => ⟨iPM j n x i, iMP j n x i⟩) u 1 le_rfl hu
  exact hDG.2 hΓ' hT

instance instFactSumCovariantDerivSqWeightOfOperatorSquareWeight [Fact DeformationOperatorLocalCalculus] [Fact FirstOrderSystemSumCovariantDerivSqHasWeight]
    [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections] [Fact FieldSpinorJetDensityInequalities] :
    Fact SumCovariantDerivSqWeightOfOperatorSquareWeight := ⟨sumCovariantDerivSqWeightOfOperatorSquareWeight_holds⟩

end MonopoleEquations
