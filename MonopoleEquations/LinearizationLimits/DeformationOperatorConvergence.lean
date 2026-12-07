import MonopoleEquations.LinearizationLimits.SpinorOperatorConvergence
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OperatorSmoothConvergence
open SmoothLocalConvergenceGaugeFields ConnectionConvergence

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : ι → Frame} {e' : Frame} {A : ι → GaugePotential r s} {A' : GaugePotential r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem tendstoSmoothLocally_deformationZeroOrder (P : QuaternionicRepresentation r s V) (hU : IsOpen U) {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) {v : ι → RealFourSpace → V} {v' : RealFourSpace → V}
    {w : ι → RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} {w' : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V}
    (hv : TendstoSmoothLocally (l : Filter ι) U v v') (hw : TendstoSmoothLocally (l : Filter ι) U w w') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.zerothOrderDeformation (τ n) (v n x) (w n x))
      (fun x => P.zerothOrderDeformation τ' (v' x) (w' x)) := by
  have h2 := hw.continuousLinearMap (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)
  have h1 := hw.continuousLinearMap (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)
  have hm : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.infinitesimalActionDual (v n x) (w n x).snd) (fun x => P.infinitesimalActionDual (v' x) (w' x).snd) :=
    TendstoSmoothLocally.piLp hU fun α => (hv.bilinear ((innerSL ℝ).comp (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α))) h2).congr_of_forall_eq
      (fun _ _ => by simp [QuaternionicRepresentation.infinitesimalActionDual]; rfl) (fun _ => by simp [QuaternionicRepresentation.infinitesimalActionDual]; rfl)
  have ht := (tendstoSmoothLocally_scaledMomentMap P hU hτ hv h2).continuousLinearMap ((-(2 : ℝ)) • ContinuousLinearMap.id ℝ (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
  have hs := TendstoSmoothLocally.sum (f := fun i n x => P.symbol i (P.infinitesimalAction ((w n x).fst i) (v n x)))
    (g := fun i x => P.symbol i (P.infinitesimalAction ((w' x).fst i) (v' x))) Finset.univ hU
    fun i _ => (((h1.continuousLinearMap (piLpProj (InfinitesimalGaugeAlgebra r s) i)).bilinear P.infinitesimalAction hv).continuousLinearMap (P.symbol i)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  exact (tendstoSmoothLocally_orthogonalSumMk (tendstoSmoothLocally_orthogonalSumMk hm.neg ht) hs).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_deformationOperator [Fact DeformationOperatorLocalCalculus] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact PrincipalSymbolEquivariance] (P : QuaternionicRepresentation r s V)
    (hV : P.IsQuaternionicUnitary) (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g)
    (hZ : ∀ (g : GaugeAmbientAlgebra r s) z, P.gaugeSumNegativeAction ((1 : ℍ), (1 : ℍ), g) z =
      orthogonalSumMk (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction g z.fst.fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) z.fst.snd)) (P.groupAction g z.snd))
    (hX : ∀ (g : GaugeAmbientAlgebra r s) u, P.configurationFibreAction ((1 : ℍ), (1 : ℍ), g) u =
      orthogonalSumMk (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd))
    {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ} (hτ : Tendsto τ (l : Filter ι) (𝓝 τ'))
    {Ψ : ι → RealFourSpace → V} {Ψ' : RealFourSpace → V} (hΨ : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.groupAction (g n x) (Ψ n x)) Ψ')
    {u : ι → RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} {u' : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V}
    (hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (u n) U)
    (hu : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.configurationFibreAction ((1 : ℍ), (1 : ℍ), g n x) (u n x)) u') :
    TendstoSmoothLocally (l : Filter ι) U
      (fun n x => P.gaugeSumNegativeAction ((1 : ℍ), (1 : ℍ), g n x) (P.deformationOperator (τ n) (e n) (A n) (Ψ n) (u n) x))
      (fun x => P.deformationOperator τ' e' A' Ψ' u' x) := by
  have hU := h.frame_tendsto.isOpen
  let jm : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationTargetFiber r s V := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ _)
  have hχs : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (fun x => orthogonalSumMk (0 : V) (u n x).fst) U :=
    hsm.mono fun n hn => ((jm ∘L orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hn).congr
      (fun x _ => rfl)
  have hχ : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.negativeGaugeAction (g n x) (orthogonalSumMk (0 : V) (u n x).fst))
      (fun x => orthogonalSumMk (0 : V) (u' x).fst) :=
    ((hu.continuousLinearMap (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)).continuousLinearMap jm).congr_of_forall_eq (fun n x => by
      rw [hX]
      show orthogonalSumMk 0 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n x)) (u n x).fst) =
        orthogonalSumMk (P.groupAction (g n x) 0) (pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (InfinitesimalGaugeAlgebra.adjointAction (g n x)) (u n x).fst)
      rw [map_zero]; rfl) (fun _ => rfl)
  have hd := (tendstoSmoothLocally_minusOperator P hV h hχs hχ).continuousLinearMap (orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))
  have hφ : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.groupAction (g n x) (u n x).snd) (fun x => (u' x).snd) :=
    (hu.continuousLinearMap (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)).congr_of_forall_eq (fun n x => by rw [hX]; rfl) (fun _ => rfl)
  have hD := (tendstoSmoothLocally_spinorOperator_and_adjoint P hV h (hsm.mono fun n hn => (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hn) hφ).1
  have h1 := tendstoSmoothLocally_orthogonalSumMk hd hD
  have h0 : TendstoSmoothLocally (l : Filter ι) U
      (fun n x => P.gaugeSumNegativeAction ((1 : ℍ), (1 : ℍ), g n x) (P.zerothOrderDeformation (τ n) (Ψ n x) (u n x)))
      (fun x => P.zerothOrderDeformation τ' (Ψ' x) (u' x)) := by
    refine tendstoSmoothLocally_congr_of_eventuallyEqOn (tendstoSmoothLocally_deformationZeroOrder P hU hτ hΨ hu) (fun _ _ => rfl) fun x hx => ?_
    obtain ⟨ρ, hρ, hev⟩ := h.eventuallyUnitaryLocally x hx
    refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
    have hz := (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant (k := ((1 : ℍ), (1 : ℍ), g n y)) (τ n) (Ψ n y) (u n y).fst
      (u n y).snd hV (mk_one_one_mem_unitary (hn.mem_unitary y hy))
    dsimp only
    rw [hZ, ← negativeAction_one_one_mk P hV (g n y) (P.zerothOrderDeformation (τ n) (Ψ n y) (u n y)).snd,
      ← positiveAction_one_one_mk P hV (g n y) (Ψ n y)]
    exact hz.symm
  refine (h1.add h0).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  rw [QuaternionicRepresentation.deformationOperator, map_add]
  congr 1
  rw [hZ]; rfl

end OperatorSmoothConvergence
end MonopoleEquations
