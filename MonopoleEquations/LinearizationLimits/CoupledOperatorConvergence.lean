import MonopoleEquations.LinearizationLimits.ZerothOrderTermConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace ShiftedInverseConvergence

section
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] {U : Set RealFourSpace}

theorem contDiffOn_orthogonalSumMk {p : RealFourSpace → W} {q : RealFourSpace → W'} (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U) :
    ContDiffOn ℝ ∞ (fun y => orthogonalSumMk (p y) (q y)) U :=
  (((orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] W')).contDiff.comp_contDiffOn hp).add
    ((orthogonalSumProd (0 : W' →L[ℝ] W) (ContinuousLinearMap.id ℝ W')).contDiff.comp_contDiffOn hq)).congr
    fun y _ => orthogonalSumMk_eq_orthogonalSumProd_add _ _

theorem tendstoSmoothLocally_orthogonalSumMk [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {l : Ultrafilter ι} {p : ι → RealFourSpace → W}
    {q : ι → RealFourSpace → W'} {p' : RealFourSpace → W} {q' : RealFourSpace → W'} (hp : TendstoSmoothLocally (l : Filter ι) U p p')
    (hq : TendstoSmoothLocally (l : Filter ι) U q q') :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => orthogonalSumMk (p n y) (q n y)) (fun y => orthogonalSumMk (p' y) (q' y)) :=
  ((hp.continuousLinearMap (orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] W'))).add
    (hq.continuousLinearMap (orthogonalSumProd (0 : W' →L[ℝ] W) (ContinuousLinearMap.id ℝ W')))).congr_of_forall_eq
    (fun n y => (orthogonalSumMk_eq_orthogonalSumProd_add _ _).symm) (fun y => (orthogonalSumMk_eq_orthogonalSumProd_add _ _).symm)

theorem orthogonalSumMk_sub_orthogonalSumMk (a b : W) (c d : W') : orthogonalSumMk a c - orthogonalSumMk b d = orthogonalSumMk (a - b) (c - d) := rfl

theorem norm_orthogonalSumMk_sq (a : W) (c : W') : ‖orthogonalSumMk a c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V)

theorem tendstoSmoothLocally_coupledZerothOrderTerm [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace}
    (hU : IsOpen U) (m : ℝ) {e : ι → Frame} {A : ι → GaugePotential r s} {e' : Frame} {A' : GaugePotential r s}
    (hp : TendstoSmoothLocally (l : Filter ι) U (fun n => deformationZerothOrderTerm P (e n) (A n)) (deformationZerothOrderTerm P e' A'))
    (hm : TendstoSmoothLocally (l : Filter ι) U (fun n => adjointDeformationZerothOrderTerm P (e n) (A n)) (adjointDeformationZerothOrderTerm P e' A')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => coupledZerothOrderTerm P m (e n) (A n)) (coupledZerothOrderTerm P m e' A') := by
  refine tendstoSmoothLocally_clm_of_apply hU fun w => ?_
  have h1 := (hp.continuousLinearMap (ContinuousLinearMap.apply ℝ (DeformationTargetFiber r s V) w.fst)).sub (TendstoSmoothLocally.const hU w.snd)
  have h2 := (hm.continuousLinearMap (ContinuousLinearMap.apply ℝ (DeformationDomainFiber r s V) w.snd)).add (TendstoSmoothLocally.const hU (m • w.fst))
  exact (tendstoSmoothLocally_orthogonalSumMk h1 h2).congr_of_forall_eq (fun n y => rfl) (fun y => rfl)

section
variable [Fact DeformationOperatorLocalCalculus]

theorem firstOrderOperator_coupled_gaugeTransform_eq (hP : P.IsQuaternionicUnitary) (m : ℝ) {e : Frame} {A : GaugePotential r s} {gg : RealFourSpace → GaugeAmbientAlgebra r s}
    {u f0 : RealFourSpace → DeformationDomainFiber r s V} {O : Set RealFourSpace} (he : e.IsSmoothOn O) (hA : ContDiffOn ℝ ∞ A O) (hg : IsSmoothUnitaryOn gg O)
    (hu : ContDiffOn ℝ ∞ u O) (hIG : ∀ y ∈ O, m • u y + P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) y = f0 y) {y : RealFourSpace} (hy : y ∈ O) :
    firstOrderOperatorWithPotential e (coupledSymbol P) (coupledZerothOrderTerm P m e (gaugeTransform e gg A)) (fun z => orthogonalSumMk (P.positiveGaugeAction (gg z) (u z)) (P.negativeGaugeAction (gg z) (P.unperturbedDeformationOperator e A u z))) y =
      orthogonalSumMk 0 (P.positiveGaugeAction (gg y) (f0 y)) := by
  have hDcont := contDiffOn_deformationOperator P hP he hA hu
  have hGd := differentiableAt_of_contDiffOn_of_isOpen he.isOpen hu hy
  have hDd := differentiableAt_of_contDiffOn_of_isOpen he.isOpen hDcont hy
  have hpd := differentiableAt_of_contDiffOn_of_isOpen he.isOpen (contDiffOn_positiveGaugeAction P hP hg.contDiffOn hu) hy
  have hqd := differentiableAt_of_contDiffOn_of_isOpen he.isOpen (contDiffOn_negativeGaugeAction P hP hg.contDiffOn hDcont) hy
  rw [firstOrderOperator_coupledSymbol_orthogonalSumMk P hP m _ _ hpd hqd, deformationOperator_gaugeTransform P hP he hA hg hy hGd, adjointChiralCodiffOperator_gaugeTransform P hP he hA hg hy hDd, sub_self,
    ← positiveGaugeAction_smul P hP, ← positiveGaugeAction_add P hP, add_comm (P.adjointChiralCodiffOperator _ _ _ _), hIG y hy]

theorem firstOrderOperator_coupled_eq (hP : P.IsQuaternionicUnitary) (m : ℝ) {e : Frame} {A : GaugePotential r s} {u f0 : RealFourSpace → DeformationDomainFiber r s V} {O : Set RealFourSpace}
    (he : e.IsSmoothOn O) (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O)
    (hIG : ∀ y ∈ O, m • u y + P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) y = f0 y) {y : RealFourSpace} (hy : y ∈ O) :
    firstOrderOperatorWithPotential e (coupledSymbol P) (coupledZerothOrderTerm P m e A) (fun z => orthogonalSumMk (u z) (P.unperturbedDeformationOperator e A u z)) y = orthogonalSumMk 0 (f0 y) := by
  have hGd := differentiableAt_of_contDiffOn_of_isOpen he.isOpen hu hy
  have hDd := differentiableAt_of_contDiffOn_of_isOpen he.isOpen (contDiffOn_deformationOperator P hP he hA hu) hy
  rw [firstOrderOperator_coupledSymbol_orthogonalSumMk P hP m _ _ hGd hDd, sub_self, add_comm (P.adjointChiralCodiffOperator _ _ _ _), hIG y hy]

end

theorem tendstoSmoothLocally_positiveGaugeAction_of_tendsto_integral [Fact DeformationOperatorLocalCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact InteriorEllipticRegularity] {ι : Type}
    {l : Ultrafilter ι} {U : Set RealFourSpace} (hU : IsOpen U) (m : ℝ)
    {E : ι → Frame} {E' : Frame} {A : ι → GaugePotential r s} {A' : GaugePotential r s} {gg : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    {G F0 : ι → RealFourSpace → DeformationDomainFiber r s V} {G' F0' : RealFourSpace → DeformationDomainFiber r s V} (hP : P.IsQuaternionicUnitary)
    (hE' : E'.IsSmoothOn U) (hEc : TendstoSmoothLocally (l : Filter ι) U E E') (hA' : ContDiffOn ℝ ∞ A' U)
    (hG' : ContDiffOn ℝ ∞ G' U) (hG'eq : ∀ y ∈ U, m • G' y + P.adjointChiralCodiffOperator E' A' (P.unperturbedDeformationOperator E' A' G') y = F0' y)
    (hloc : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (gg n) (ball x ρ) ∧
      (E n).IsSmoothOn (ball x ρ) ∧ ContDiffOn ℝ ∞ (A n) (ball x ρ) ∧ ContDiffOn ℝ ∞ (G n) (ball x ρ) ∧
      ∀ y ∈ ball x ρ, m • G n y + P.adjointChiralCodiffOperator (E n) (A n) (P.unperturbedDeformationOperator (E n) (A n) (G n)) y = F0 n y)
    (hbp : TendstoSmoothLocally (l : Filter ι) U (fun n => deformationZerothOrderTerm P (E n) (gaugeTransform (E n) (gg n) (A n))) (deformationZerothOrderTerm P E' A'))
    (hbm : TendstoSmoothLocally (l : Filter ι) U (fun n => adjointDeformationZerothOrderTerm P (E n) (gaugeTransform (E n) (gg n) (A n))) (adjointDeformationZerothOrderTerm P E' A'))
    (hF0 : TendstoSmoothLocally (l : Filter ι) U (fun n y => P.positiveGaugeAction (gg n y) (F0 n y)) F0')
    (hL1 : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun n => ∫ x in K, ‖P.positiveGaugeAction (gg n x) (G n x) - G' x‖ ^ 2) (l : Filter ι) (𝓝 0))
    (hL2 : ∀ K ⊆ U, IsCompact K → Tendsto (fun n => ∫ x in K,
      ‖P.negativeGaugeAction (gg n x) (P.unperturbedDeformationOperator (E n) (A n) (G n) x) - P.unperturbedDeformationOperator E' A' G' x‖ ^ 2) (l : Filter ι) (𝓝 0)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.positiveGaugeAction (gg n x) (G n x)) G' := by
  have hsm : EventuallySmoothNear (l : Filter ι) (fun n y => orthogonalSumMk (P.positiveGaugeAction (gg n y) (G n y))
      (P.negativeGaugeAction (gg n y) (P.unperturbedDeformationOperator (E n) (A n) (G n) y))) U := fun x hx => by
    obtain ⟨ρ, hρ, -, hev'⟩ := hloc x hx
    exact ⟨ρ, hρ, hev'.mono fun n hn => contDiffOn_orthogonalSumMk (contDiffOn_positiveGaugeAction P hP hn.1.contDiffOn hn.2.2.2.1)
      (contDiffOn_negativeGaugeAction P hP hn.1.contDiffOn (contDiffOn_deformationOperator P hP hn.2.1 hn.2.2.1 hn.2.2.2.1))⟩
  have hDG' := contDiffOn_deformationOperator P hP hE' hA' hG'
  have hF' := contDiffOn_orthogonalSumMk hG' hDG'
  have hbcv := tendstoSmoothLocally_coupledZerothOrderTerm P hU m hbp hbm
  have hcop : TendstoSmoothLocally (l : Filter ι) U
      (fun n => firstOrderOperatorWithPotential (E n) (coupledSymbol P) (coupledZerothOrderTerm P m (E n) (gaugeTransform (E n) (gg n) (A n)))
        (fun y => orthogonalSumMk (P.positiveGaugeAction (gg n y) (G n y)) (P.negativeGaugeAction (gg n y) (P.unperturbedDeformationOperator (E n) (A n) (G n) y))))
      (firstOrderOperatorWithPotential E' (coupledSymbol P) (coupledZerothOrderTerm P m E' A') (fun y => orthogonalSumMk (G' y) (P.unperturbedDeformationOperator E' A' G' y))) := by
    have h0 := tendstoSmoothLocally_orthogonalSumMk (TendstoSmoothLocally.const (l := l) hU (0 : DeformationTargetFiber r s V)) hF0
    refine tendstoSmoothLocally_congr h0 (fun x hx => ?_) (fun y hy => firstOrderOperator_coupled_eq P hP m hE' hA' hG' hG'eq hy)
    obtain ⟨ρ, hρ, hsub, hev'⟩ := hloc x hx
    exact ⟨ρ, hρ, hev'.mono fun n hn y hy =>
      firstOrderOperator_coupled_gaugeTransform_eq P hP m hn.2.1 hn.2.2.1 hn.1 hn.2.2.2.1 hn.2.2.2.2 hy⟩
  have hL : ∀ K ⊆ U, IsCompact K → Tendsto (fun n => ∫ x in K,
      ‖orthogonalSumMk (P.positiveGaugeAction (gg n x) (G n x)) (P.negativeGaugeAction (gg n x) (P.unperturbedDeformationOperator (E n) (A n) (G n) x)) -
       orthogonalSumMk (G' x) (P.unperturbedDeformationOperator E' A' G' x)‖ ^ 2) (l : Filter ι) (𝓝 0) := by
    intro K hKU hK
    have hc1 := eventually_continuousOn_of_isCompact (l := (l : Filter ι)) (f := fun n x => ‖P.positiveGaugeAction (gg n x) (G n x) - G' x‖ ^ 2)
      (fun x hx => by
        obtain ⟨ρ, hρ, hsub, hev'⟩ := hloc x hx
        exact ⟨ρ, hρ, hev'.mono fun n hn =>
          (((contDiffOn_positiveGaugeAction P hP hn.1.contDiffOn hn.2.2.2.1).continuousOn.sub
            (hG'.mono hsub).continuousOn).norm.pow 2)⟩) hK hKU
    have hc2 := eventually_continuousOn_of_isCompact (l := (l : Filter ι)) (f := fun n x =>
        ‖P.negativeGaugeAction (gg n x) (P.unperturbedDeformationOperator (E n) (A n) (G n) x) - P.unperturbedDeformationOperator E' A' G' x‖ ^ 2)
      (fun x hx => by
        obtain ⟨ρ, hρ, hsub, hev'⟩ := hloc x hx
        exact ⟨ρ, hρ, hev'.mono fun n hn =>
          (((contDiffOn_negativeGaugeAction P hP hn.1.contDiffOn (contDiffOn_deformationOperator P hP hn.2.1 hn.2.2.1 hn.2.2.2.1)).continuousOn.sub
            (hDG'.mono hsub).continuousOn).norm.pow 2)⟩) hK hKU
    have hsum := (hL1 K hKU hK).add (hL2 K hKU hK)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hc1, hc2] with n n1 n2
    rw [← integral_add (n1.integrableOn_compact hK) (n2.integrableOn_compact hK)]
    congr 1; ext x
    simp only [orthogonalSumMk_sub_orthogonalSumMk, norm_orthogonalSumMk_sq]
  have hLE := ((Fact.out : InteriorEllipticRegularity) (OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V)) (OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)) ι (l : Filter ι)
    U E E' (coupledSymbol P) (fun n => coupledZerothOrderTerm P m (E n) (gaugeTransform (E n) (gg n) (A n))) (coupledZerothOrderTerm P m E' A') _ (inner_coupledSymbol_anticommutator P hP)
    hE' hEc hbcv hsm).2 _ hF' hcop hL
  exact (hLE.continuousLinearMap (orthogonalSumFst _ _)).congr_of_forall_eq (fun n y => rfl) (fun y => rfl)

theorem equivalentOffFinite_metric_frame {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
    {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) : (B'.metric M t).frame = (M t).frame := rfl

end ShiftedInverseConvergence
end MonopoleEquations
