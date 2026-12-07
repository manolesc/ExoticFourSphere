import MonopoleEquations.APrioriEstimates.UnitarySliceGaugeCondition
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

def potentialInChart (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (a b : Fin 𝒜.numCharts) (α : GaugePotential 2 2) : GaugePotential 2 2 := fun x =>
  pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (B.adjointCocycle a b x) (α (𝒜.transition a b x))

def matterFieldInChart (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (a b : Fin 𝒜.numCharts) (φ : RealFourSpace → RepresentationSpace) : RealFourSpace → RepresentationSpace := fun x =>
  B.positiveActionCocycle a b x (φ (𝒜.transition a b x))

variable {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem gaugePart_liftedTransition_mem_unitary (hTE : FieldEquationTransitionCovariance) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) {a b : Fin 𝒜.numCharts} {z : RealFourSpace} (hz : z ∈ 𝒜.overlap a b) :
    SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  (hTE.norm_action_of_mem_unitary (P := bifundamentalDoubletFirstRep) hV (B.liftedTransition_mem_unitary a b z hz)).2.2.2.2.2.1

theorem isUnitarySliceGaugeAt_conj_transition (hTC : ConnectionTransitionCovariance) (hTCo : TransitionGroupoidLaws) (hTE : FieldEquationTransitionCovariance) (hLP : InterpolatedPotentialIsConnection) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
    (hA : 𝒜.IsAdmissible) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω : Set X}
    (hok : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {O : Set X} (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) {αb : GaugePotential 2 2} {φb : RealFourSpace → RepresentationSpace}
    {gb : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hg : IsUnitarySliceGaugeAt (S.metric.frame b) (𝒜.localize S.conformalFactor b) (c.potential b) (c.matterField b) (𝒜.chartTargetOver O b) αb φb (𝒜.transition a b x) gb) :
    IsUnitarySliceGaugeAt (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) (potentialInChart B a b αb) (matterFieldInChart B a b φb) x
      (fun z => SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z * gb (𝒜.transition a b z) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z)) := by
  obtain ⟨rb, hrb, hbsub, hgu, heqb⟩ := hg
  have hVo : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) := (hA.isOpen_overlap a b).inter (hA.isOpen_chartImage O hO a)
  have hψc : ContinuousOn (𝒜.transition a b) (𝒜.overlap a b) := (hA.contDiffOn_transition a b).continuousOn
  have hW : IsOpen ((𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) ∩ 𝒜.transition a b ⁻¹' ball (𝒜.transition a b x) rb) :=
    (hψc.mono inter_subset_left).isOpen_inter_preimage hVo isOpen_ball
  have hxW : x ∈ (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) ∩ 𝒜.transition a b ⁻¹' ball (𝒜.transition a b x) rb :=
    ⟨hx, mem_preimage.2 (mem_ball_self hrb)⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x hxW
  have hbV : ball x r ⊆ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a := fun z hz => (hrW hz).1
  have hbov : ball x r ⊆ 𝒜.overlap a b := fun z hz => (hbV hz).1
  have hmaps : MapsTo (𝒜.transition a b) (ball x r) (ball (𝒜.transition a b x) rb) := fun z hz => (hrW hz).2
  have hunit : ∀ z ∈ 𝒜.overlap a b, SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z ∈ unitary (GaugeAmbientAlgebra 2 2) := fun z hz => gaugePart_liftedTransition_mem_unitary hTE hV hz
  have hk : ContDiffOn ℝ ∞ (B.liftedTransition a b) (ball x r) := (B.contDiffOn_liftedTransition a b).mono hbov
  have hks : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) (ball x r) :=
    contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)
  have hgbψ : ContDiffOn ℝ ∞ (fun z => gb (𝒜.transition a b z)) (ball x r) :=
    hgu.contDiffOn.comp ((hA.contDiffOn_transition a b).mono hbov) hmaps
  have hga_s : ContDiffOn ℝ ∞
      (fun z => SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z * gb (𝒜.transition a b z) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z)) (ball x r) :=
    (hks.mul hgbψ).mul ((QuaternionStarNorm.starContinuousLinearMap (r := 2) (s := 2)).contDiff.comp_contDiffOn hks)
  have hga_u : ∀ z ∈ ball x r,
      SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z * gb (𝒜.transition a b z) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    fun z hz => Submonoid.mul_mem _ (Submonoid.mul_mem _ (hunit z (hbov hz)) (hgu.mem_unitary _ (hmaps hz)))
      (Unitary.star_mem (hunit z (hbov hz)))
  refine ⟨r, hr, hbV, ⟨hga_s, hga_u⟩, fun z hz => ⟨?_, ?_⟩⟩
  · have hzov := hbov hz
    have hea : (S.metric.frame a).IsSmoothOn (ball x r) :=
      frame_smoothOn_mono (S.metric.frame_isSmoothOn a) isOpen_ball (hbov.trans (hA.overlap_subset a b))
    have heb : (S.metric.frame b).IsSmoothOn (ball (𝒜.transition a b x) rb) :=
      frame_smoothOn_mono (S.metric.frame_isSmoothOn b) isOpen_ball (hbsub.trans inter_subset_left)
    obtain ⟨T1, E1⟩ := hTC.gaugeTransform_isTransition hea hga_s hga_u
    obtain ⟨htrans, E4'⟩ := hTC.gaugeTransform_isTransition heb hgu.contDiffOn hgu.mem_unitary
    have T2 : IsTransition (S.metric.frame a) (ball x r) (S.metric.frame b) (𝒜.chartTarget b) (𝒜.transition a b) (B.liftedTransition a b) :=
      isTransition_restrict (S.metric.isTransition a b) isOpen_ball hbov (hA.isOpen_chartTarget b) subset_rfl
        (fun w hw => transition_mem_chartTarget (hbov hw))
    have T3 : IsTransition (S.metric.frame a) (ball x r) (S.metric.frame b) (ball (𝒜.transition a b x) rb) (𝒜.transition a b) (B.liftedTransition a b) :=
      isTransition_restrict (S.metric.isTransition a b) isOpen_ball hbov isOpen_ball (hbsub.trans inter_subset_left) hmaps
    have hcA : c.potential a z = transitionPotential (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b) (c.potential b) z := hc.isConnection.eq_transitionPotential a b z hzov
    rw [gaugeTransform_apply_congr _ _ hcA, ← E1, (hTCo.isTransition_comp_and_potential_comp T1 T2).2 (c.potential b) z hz]
    have hev : ∀ᶠ w in 𝓝 z, (fun w => ((1 : ℍ), (1 : ℍ),
        SpinGaugeMonoid.gaugePart (B.liftedTransition a b) w * gb (𝒜.transition a b w) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) w)) * B.liftedTransition a b (id w)) w =
        1 * (fun w => B.liftedTransition a b w * ((1 : ℍ), (1 : ℍ), gb (𝒜.transition a b w))) w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hu := hunit w (hbov hw)
      simp only [id, one_mul]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Prod.snd_mul, Prod.fst_mul, SpinGaugeMonoid.gaugePart] at hu ⊢
      rw [mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
    have hk1 := (hTCo.transition_eq_of_isIneffectiveCentral (P := bifundamentalDoubletFirstRep) (e := S.metric.frame a) hV (hTCo.isIneffectiveCentral_group (P := bifundamentalDoubletFirstRep) hV).1 hev
      (ψ := id ∘ 𝒜.transition a b) (ψ' := 𝒜.transition a b ∘ id) rfl).1 (c.potential b)
    rw [hk1, ← (hTCo.isTransition_comp_and_potential_comp T3 htrans).2 (c.potential b) z hz, E4']
    have hb' : gaugeTransform (S.metric.frame b) gb (c.potential b) (𝒜.transition a b z) =
        (fun w => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) w + αb w) (𝒜.transition a b z) := (heqb _ (hmaps hz)).1
    rw [transitionPotential_apply_congr (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b)
      (A' := fun w => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) w + αb w) hb']
    have hsub := hTCo.transitionPotential_sub (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b)
      (fun w => seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b) w + αb w) (seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b)) z
    rw [sub_eq_iff_eq_add] at hsub
    rw [hsub, transitionPotential_seedPotential hLP hV S hok hzov (hOΩ (hbV hz).2.2), add_sub_cancel_left, add_comm]
    rfl
  · have hzov := hbov hz
    have hcP : c.matterField a z = B.positiveActionCocycle a b z (c.matterField b (𝒜.transition a b z)) := hc.isSmoothSection.2 a b z hzov
    show bifundamentalDoubletFirstRep.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z * gb (𝒜.transition a b z) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z)) (c.matterField a z) =
      firstRepBasePointAtOne + B.positiveActionCocycle a b z (φb (𝒜.transition a b z))
    rw [hcP]
    show bifundamentalDoubletFirstRep.groupAction ((B.liftedTransition a b z).2.2 * gb (𝒜.transition a b z) * star (B.liftedTransition a b z).2.2)
      (bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b z) (c.matterField b (𝒜.transition a b z))) = firstRepBasePointAtOne + bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b z) (φb (𝒜.transition a b z))
    rw [groupAction_conj_transition hV (B.liftedTransition a b z) (hunit z hzov), (heqb _ (hmaps hz)).2, map_add]
    congr 1
    have hd := hok.hasDiagonalTransitions a b z hzov
    have hp1 : ‖(B.liftedTransition a b z).1‖ = 1 := (hTE.norm_action_of_mem_unitary (P := bifundamentalDoubletFirstRep) hV (B.liftedTransition_mem_unitary a b z hzov)).2.2.2.1
    have hN : NormalizesImagI (B.liftedTransition a b z).1 := hok.normalizesImagIOn a b z ⟨hzov, (hbV hz).2.1, hOΩ (hbV hz).2.2⟩
    rw [hd]
    exact (hT.diagonal_fixes_seed_and_slice _ hp1 hN).1

end

end GlobalUnitaryGauge
end MonopoleEquations
