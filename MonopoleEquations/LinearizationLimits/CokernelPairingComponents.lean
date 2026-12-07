import MonopoleEquations.LinearizationLimits.CokernelPairingIntegralBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelPairingLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

variable [MeasurableSpace X] [FiniteDimensional ℝ V]

section
variable {B : LiftedPrincipalBundle P 𝒜}
  (hD : ∀ u : 𝒜.LocalFamily (DeformationDomainFiber r s V), B.positiveFieldCocycle.IsSmoothSection u ↔ B.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧
    B.adjointCocycle.IsSmoothSection (fun a x => (u a x).snd.fst) ∧ (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x => (u a x).snd.snd)
include hD

theorem fst_mem_smoothSections {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : σ ∈ B.positiveFieldCocycle.smoothSections) : (fun a x => (σ a x).fst) ∈ B.positiveActionCocycle.smoothSections := by
  have h' : B.positiveFieldCocycle.IsSmoothSection σ ∧ ∀ a x, x ∉ 𝒜.chartTarget a → σ a x = 0 := h
  refine ⟨((hD σ).1 h'.1).1, fun a x hx => ?_⟩
  simp [h'.2 a x hx]

theorem mk_selfDualPart_mem_smoothSections (hY : ∀ u : 𝒜.LocalFamily (EquationFibre r s V), B.equationCocycle.IsSmoothSection u ↔
      (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (fun a x => (u a x).fst) ∧ B.negativeActionCocycle.IsSmoothSection fun a x => (u a x).snd)
    (hz : B.negativeActionCocycle.IsSmoothSection 0) {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : σ ∈ B.positiveFieldCocycle.smoothSections) :
    (fun a x => (orthogonalSumMk (σ a x).snd.snd 0 : EquationFibre r s V)) ∈ B.equationCocycle.smoothSections := by
  have h' : B.positiveFieldCocycle.IsSmoothSection σ ∧ ∀ a x, x ∉ 𝒜.chartTarget a → σ a x = 0 := h
  refine ⟨(hY _).2 ⟨((hD σ).1 h'.1).2.2, hz⟩, fun a x hx => ?_⟩
  simp [h'.2 a x hx, orthogonalSumMk]
end

theorem vanishesOn_fst {O : Set X} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : 𝒜.VanishesOn O σ) :
    𝒜.VanishesOn O (fun a x => (σ a x).fst) := fun a x hx => by simp [h a x hx]

theorem vanishesOn_mk_selfDualPart {O : Set X} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : 𝒜.VanishesOn O σ) :
    𝒜.VanishesOn O (fun a x => (orthogonalSumMk (σ a x).snd.snd 0 : EquationFibre r s V)) := fun a x hx => by simp [h a x hx, orthogonalSumMk]

theorem vanishesNear_fst {S : Finset X} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : 𝒜.VanishesNear S σ) :
    𝒜.VanishesNear S (fun a x => (σ a x).fst) := by
  obtain ⟨O, hO, hS, hv⟩ := h
  exact ⟨O, hO, hS, vanishesOn_fst hv⟩

theorem vanishesNear_mk_selfDualPart {S : Finset X} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : 𝒜.VanishesNear S σ) :
    𝒜.VanishesNear S (fun a x => (orthogonalSumMk (σ a x).snd.snd 0 : EquationFibre r s V)) := by
  obtain ⟨O, hO, hS, hv⟩ := h
  exact ⟨O, hO, hS, vanishesOn_mk_selfDualPart hv⟩

section
variable {ι : Type} {l : Ultrafilter ι} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSectionsModGauge_fst {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (h : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction σn σ) :
    TendstoSectionsModGauge (l : Filter ι) S g (fun g v => P.groupAction g v) (fun n a x => (σn n a x).fst)
      fun a x => (σ a x).fst :=
  fun a => TendstoSmoothLocally.congr_of_forall_eq (TendstoSmoothLocally.continuousLinearMap (orthogonalSumFst V _) (h a)) (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSectionsModGauge_mk_selfDualPart {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (h : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction σn σ) :
    TendstoSectionsModGauge (l : Filter ι) S g (fun g (u : EquationFibre r s V) => orthogonalSumMk (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd))
      (fun n a x => (orthogonalSumMk (σn n a x).snd.snd 0 : EquationFibre r s V)) fun a x => orthogonalSumMk (σ a x).snd.snd 0 := by
  intro a
  refine TendstoSmoothLocally.congr_of_forall_eq (TendstoSmoothLocally.continuousLinearMap (orthogonalSumProd (ContinuousLinearMap.id ℝ (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V) ∘L orthogonalSumSnd _ _ ∘L orthogonalSumSnd V _) (h a)) (fun n x => ?_) (fun x => rfl)
  show orthogonalSumMk (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (σn n a x).snd.snd) (0 : V) =
    orthogonalSumMk (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n a x)) (σn n a x).snd.snd) (P.groupAction (g n a x) 0)
  rw [map_zero]

variable {B : LiftedPrincipalBundle P 𝒜} {Bn : ι → B.EquivalentOffFinite}
  (hD : ∀ n, ∀ u : 𝒜.LocalFamily (DeformationDomainFiber r s V), (Bn n).1.positiveFieldCocycle.IsSmoothSection u ↔ (Bn n).1.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧
    (Bn n).1.adjointCocycle.IsSmoothSection (fun a x => (u a x).snd.fst) ∧
    ((Bn n).1.selfDualCocycle (Bn n).1.adjointCocycle).IsSmoothSection fun a x => (u a x).snd.snd)
  (h1 : ∀ n, (Bn n).1.associatedCocycle P.domainFiberTangentAction = (Bn n).1.positiveFieldCocycle) (g1 : gaugeAction P.domainFiberTangentAction = P.positiveGaugeAction)
include hD h1 g1

theorem tendstoVanishingNearSections_fst (h2 : ∀ n, (Bn n).1.associatedCocycle P.positiveAction = (Bn n).1.positiveActionCocycle) (g2 : gaugeAction P.positiveAction = fun g v => P.groupAction g v)
    {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : TendstoVanishingNearSections l S g P.domainFiberTangentAction Bn σn σ) :
    TendstoVanishingNearSections l S g P.positiveAction Bn (fun n a x => (σn n a x).fst) (fun a x => (σ a x).fst) := by
  obtain ⟨⟨O, hO, hSO, hev⟩, hc⟩ := h
  refine ⟨⟨O, hO, hSO, hev.mono fun n hn => ?_⟩, ?_⟩
  · rw [h2 n]
    rw [h1 n] at hn
    exact ⟨fst_mem_smoothSections (hD n) hn.1, vanishesOn_fst hn.2⟩
  · rw [g2]
    rw [g1] at hc
    exact tendstoSectionsModGauge_fst hc

theorem tendstoVanishingNearSections_mk_selfDualPart (h3 : ∀ n, (Bn n).1.associatedCocycle P.equationFibreAction = (Bn n).1.equationCocycle)
    (g3 : gaugeAction P.equationFibreAction = fun g u => orthogonalSumMk (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd))
    (hY : ∀ n, ∀ u : 𝒜.LocalFamily (EquationFibre r s V), (Bn n).1.equationCocycle.IsSmoothSection u ↔
      ((Bn n).1.selfDualCocycle (Bn n).1.adjointCocycle).IsSmoothSection (fun a x => (u a x).fst) ∧ (Bn n).1.negativeActionCocycle.IsSmoothSection fun a x => (u a x).snd)
    (hz : ∀ n, (Bn n).1.negativeActionCocycle.IsSmoothSection 0)
    {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : TendstoVanishingNearSections l S g P.domainFiberTangentAction Bn σn σ) :
    TendstoVanishingNearSections l S g P.equationFibreAction Bn (fun n a x => (orthogonalSumMk (σn n a x).snd.snd 0 : EquationFibre r s V))
      (fun a x => orthogonalSumMk (σ a x).snd.snd 0) := by
  obtain ⟨⟨O, hO, hSO, hev⟩, hc⟩ := h
  refine ⟨⟨O, hO, hSO, hev.mono fun n hn => ?_⟩, ?_⟩
  · rw [h3 n]
    rw [h1 n] at hn
    exact ⟨mk_selfDualPart_mem_smoothSections (hD n) (hY n) (hz n) hn.1, vanishesOn_mk_selfDualPart hn.2⟩
  · rw [g3]
    rw [g1] at hc
    exact tendstoSectionsModGauge_mk_selfDualPart hc
end

end CokernelPairingLimit
end MonopoleEquations
