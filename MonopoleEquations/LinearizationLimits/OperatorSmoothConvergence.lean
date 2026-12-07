import MonopoleEquations.LinearizationLimits.DeformationOperatorConvergence
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OperatorSmoothConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem localSmoothConvergence_of_chartConvergence [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}
    (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
    {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n)) (a : Fin 𝒜.numCharts) :
    LocalSmoothConvergence (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n => (M (tn n)).frame a) ((M t').frame a) (fun n => (cn n).potential a)
      (c'.potential a) (fun n => g n a) where
  frame_tendsto := tendstoSmoothLocally_of_contDiffOn_path (F := fun t => (M t).frame a) (𝒜.chart a).open_target (hM a) hR.tendsto_time (hR.tendsto_potential a).isOpen
    inter_subset_left
  frame_isSmoothOn := frame_isSmoothOn_mono ((M t').frame_isSmoothOn a) (hR.tendsto_potential a).isOpen inter_subset_left
  gaugeTransformed_tendsto := hR.tendsto_potential a
  eventuallyUnitaryLocally := hR.eventuallyUnitary a
  eventually_isSmoothOn := hev.mono fun n hn => ⟨frame_isSmoothOn_mono ((M (tn n)).frame_isSmoothOn a) (hR.tendsto_potential a).isOpen inter_subset_left,
    (hn.isConnection.smooth a).mono inter_subset_left⟩

end OperatorSmoothConvergence

open OperatorSmoothConvergence in
theorem operators_tendstoSmoothLocally [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorLocalCalculus] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : OperatorsTendstoModGauge := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hV hM ι l Bn tn cn B' t' c' S g hR hev
  have hL := localSmoothConvergence_of_chartConvergence hM hR (hev.mono fun n hn => hn.2)
  obtain ⟨hWp, hneg, hP, hMm, -, hSD, -, hX, -, hZ⟩ :=
    ((Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M t') hV).2.2.1
  have hsub : ∀ a, 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := fun a => inter_subset_left
  refine ⟨fun a => ?_, fun u u' hsm hu => ⟨fun a => ?_, fun a => ?_⟩, fun u u' hsm hu a => ?_,
    fun u u' hsm hu => ⟨fun a => ?_, fun a => ?_⟩, fun τ τ' Ψ Ψ' u u' hτ hΨ => ⟨fun a => ?_,
      fun hsm hu a => ?_⟩⟩
  · exact (tendstoSmoothLocally_selfDualCurvature P hV (hL a)).congr_of_forall_eq (fun n x => by rw [hSD]; rfl) (fun _ => rfl)
  · exact (tendstoSmoothLocally_plusOperator P hV (hL a) (u := fun n => u n a) (hsm.mono fun n hn => (hn a).mono (hsub a))
      ((hu a).congr_of_forall_eq (fun n x => by rw [hWp]) (fun _ => rfl))).congr_of_forall_eq
      (fun n x => by rw [hneg]; rfl) (fun _ => rfl)
  · exact (tendstoSmoothLocally_norm_covariantDeriv_sq P hV (hL a) (u := fun n => u n a) (hsm.mono fun n hn => (hn a).mono (hsub a))
      ((hu a).congr_of_forall_eq (fun n x => by rw [hWp]) (fun _ => rfl))).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  · exact (tendstoSmoothLocally_minusOperator P hV (hL a) (u := fun n => u n a) (hsm.mono fun n hn => (hn a).mono (hsub a))
      ((hu a).congr_of_forall_eq (fun n x => by rw [hneg]) (fun _ => rfl))).congr_of_forall_eq
      (fun n x => by rw [hWp]; rfl) (fun _ => rfl)
  · exact (tendstoSmoothLocally_spinorOperator_and_adjoint P hV (hL a) (u := fun n => u n a) (hsm.mono fun n hn => (hn a).mono (hsub a))
      ((hu a).congr_of_forall_eq (fun n x => by rw [hP]) (fun _ => rfl))).1.congr_of_forall_eq
      (fun n x => by rw [hMm]) (fun _ => rfl)
  · exact (tendstoSmoothLocally_spinorOperator_and_adjoint P hV (hL a) (u := fun n => u n a) (hsm.mono fun n hn => (hn a).mono (hsub a))
      ((hu a).congr_of_forall_eq (fun n x => by rw [hP]) (fun _ => rfl))).2.congr_of_forall_eq
      (fun n x => by rw [hP]) (fun _ => rfl)
  · exact (tendstoSmoothLocally_adjoint_scaledMomentMap P hV (hR.tendsto_potential a).isOpen (hR.eventuallyUnitary a) hτ
      ((hΨ a).congr_of_forall_eq (fun n x => by rw [hP]) (fun _ => rfl))).congr_of_forall_eq (fun n x => by rw [hSD]) (fun _ => rfl)
  · exact tendstoSmoothLocally_deformationOperator P hV (hL a) (fun g z => congrFun (congrFun hZ g) z) (fun g u => congrFun (congrFun hX g) u)
      hτ ((hΨ a).congr_of_forall_eq (fun n x => by rw [hP]) (fun _ => rfl))
      (hsm.mono fun n hn => (hn a).mono (hsub a)) (hu a)

instance instFactOperatorsTendstoModGauge
    [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorLocalCalculus] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : Fact OperatorsTendstoModGauge := ⟨operators_tendstoSmoothLocally⟩

end MonopoleEquations
