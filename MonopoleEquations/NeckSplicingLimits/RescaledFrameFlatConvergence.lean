import MonopoleEquations.NeckSplicingLimits.FlatCoordinatePotential
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFlatLimit

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} {A : ι → GaugePotential r s}
  {z : ι → RealFourSpace} {lam : ι → ℝ} {pq : ℍ × ℍ} {x₀ : RealFourSpace}

theorem exists_ball_eventually_isSmoothOn [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (he' : e'.IsSmoothOn U) (hx₀ : x₀ ∈ U) (he : TendstoSmoothLocally (l : Filter ι) U e e') :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧ ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn (ball x₀ ρ) := by
  have h0 : TendstoSmoothLocally (l : Filter ι) U (fun _ => (0 : GaugePotential r s)) 0 :=
    ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) l U).2.1 0
      he.isOpen contDiffOn_const
  have hc := ((Fact.out : ConnectionContinuousDependence) r s V P τ hP ι l U e e' (fun _ => 0) 0 he' he h0).2.2.2.2.2 x₀ hx₀
  obtain ⟨ρ, hρ, hsub, hUB⟩ := hc
  obtain ⟨K, hK⟩ := hUB 0
  exact ⟨ρ, hρ, hsub, hK.mono fun n hn => hn.1⟩

theorem tendstoSmoothLocally_rescaledFrame_flat_and_mapsTo [Fact BlowUpFrameTendstoFlat] [Fact LeftRightMulIsDoubleCover] (he' : e'.IsSmoothOn U) (hx₀ : x₀ ∈ U)
    (he : TendstoSmoothLocally (l : Filter ι) U e e') (hs : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat ∧
    ∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible ∧
      MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball 0 R) (ball x₀ ρ) := by
  have hB := (Fact.out : BlowUpFrameTendstoFlat).1 ι l e e' U z x₀ lam (fun _ => leftRightMulCLM (star pq.1) (star pq.2)) he' hx₀
    he hs.tendsto_center hs.tendsto_scale_zero (fun _ v => (leftRightMulCLM_star_isInvertible_isometry_det pq.1 pq.2 hs.norm_rotation_eq_one.1 hs.norm_rotation_eq_one.2).2.1 v)
  exact ⟨hB.1, fun ρ hρ R => (hB.2 ρ hρ R).mono fun n hn => ⟨hn.1, fun y hy => hn.2 y hy⟩⟩

theorem eventually_coordinatePotential_rescaledPotential_eq [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] [Fact BlowUpFrameTendstoFlat] [Fact LeftRightMulIsDoubleCover] [Fact RescalingNaturality]
    (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (he' : e'.IsSmoothOn U) (hx₀ : x₀ ∈ U) (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) U) (hs : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀)
    {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {W : Set RealFourSpace} (hg : EventuallyUnitaryLocally (l : Filter ι) g W) :
    ∀ y ∈ W, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), ∀ y' ∈ ball y ρ,
      (rescaledFrame (e n) (z n) (lam n) pq y').IsInvertible ∧
      coordinatePotential (rescaledFrame (e n) (z n) (lam n) pq) (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n)
        (rescaledPotential (e n) (A n) (z n) (lam n) pq)) y' =
      gaugeTransform Frame.flat (g n) (affinePullback (coordinatePotential (e n) (A n)) (z n) (lam n) (frameLeftRightMulConj (e n) (z n) pq)) y' := by
  intro y hy
  obtain ⟨ρ0, hρ0, hsub, hev⟩ := exists_ball_eventually_isSmoothOn P τ hP he' hx₀ he
  obtain ⟨ρ1, hρ1, hu⟩ := hg y hy
  have hm := (tendstoSmoothLocally_rescaledFrame_flat_and_mapsTo he' hx₀ he hs).2 ρ0 hρ0 (‖y‖ + ρ1)
  refine ⟨ρ1, hρ1, ?_⟩
  filter_upwards [hev, hu, hm, hA] with n hen hun hmn hAn
  have hmaps : MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball y ρ1) (ball x₀ ρ0) := fun y' hy' => by
    refine hmn.2 ?_
    rw [mem_ball, dist_eq_norm] at hy'
    rw [mem_ball_zero_iff]
    calc ‖y'‖ = ‖y + (y' - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖y' - y‖ := norm_add_le _ _
      _ < ‖y‖ + ρ1 := by linarith
  have R := (Fact.out : RescalingNaturality) r s V P τ hP (e n) (ball x₀ ρ0) (ball y ρ1) (A n) (z n) (lam n) pq
    (g n) hen (hAn.mono hsub) hmn.1 (hs.scale_pos n) hs.norm_rotation_eq_one.1 hs.norm_rotation_eq_one.2 isOpen_ball hmaps hun
  intro y' hy'
  exact ⟨R.1.isInvertible y' hy', (R.2.2.2.2 y' hy').2.2.2.2.1⟩

end
end BlowUpFlatLimit
end MonopoleEquations
