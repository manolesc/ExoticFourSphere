import MonopoleEquations.NeckSplicingLimits.RescaledWordBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledWordBounds

theorem locallyUniformContDiffBounded_rescaled_domainFiberAction [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact CovariantCoordinateBounds] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact FiberActionProperties]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {ι : Type} (l : Ultrafilter ι)
    (e : ι → Frame) (e' : Frame) (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (K : Set RealFourSpace) (A0 : GaugePotential r s) (x₀ : RealFourSpace) (R : ℝ) (C : ℕ → ℝ → ℝ)
    (Kc : ℕ → ℝ) (j : ι → ℕ → RealFourSpace → ℝ) (w : ι → RealFourSpace → DeformationDomainFiber r s V) (Kw : ℕ → ℝ) (hK : IsClosed K)
    (hLF : ControlledFamilyOnBall (l : Filter ι) C Kc e A j x₀ R e')
    (hW : ∀ᶠ n in (l : Filter ι), DomainSectionControl P Kw (e n) (A n) (ball x₀ R) (j n) (w n))
    (hS : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀) (hV : TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g K A0)
    (hJ : RescaledWeightedBoundedAwayFrom (l : Filter ι) e j z lam pq K) :
    LocallyUniformContDiffBounded (l : Filter ι) Kᶜ (fun n y => lam n • P.domainFiberAction (pq.1, pq.2, g n y)
      (w n (rescalingMap (e n) (z n) (lam n) pq y))) := by
  intro y₀ hy₀ k
  have hKo : IsOpen Kᶜ := hK.isOpen_compl
  have hsmA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) (ball x₀ R) := hLF.eventually_controlled.mono fun n h => h.contDiffOn
  have hVF := (Fact.out : CoordinatePotentialComparison).2 r s V P (fun _ => 0) hP ι l (ball x₀ R) e e' A z lam pq x₀ hLF.smoothOn_limitFrame
    (mem_ball_self hLF.radius_pos_and_le_one.1) hLF.tendstoSmoothLocally_frames hsmA hS
  obtain ⟨-, -, hfr0, hmap0, -⟩ := hVF
  have hSC1 := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ
    (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat).1 l hfr0
  have hfr : TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat :=
    hSC1.2.2.2.2 Kᶜ (subset_univ _) hKo
  have hcont := (Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP ι l Kᶜ (fun n => rescaledFrame (e n) (z n) (lam n) pq)
    Frame.flat (fun n => gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)) A0
    (flat_isSmoothOn _ hKo) hfr hV.tendstoSmoothLocally_gaugeTransform
  obtain ⟨-, hΓ, -, -, -, hFr⟩ := hcont
  have hRO := (Fact.out : RescalingNaturality) r s V P (fun _ => 0) hP
  have hact : ContDiff ℝ ∞ P.domainFiberAction := ((Fact.out : FiberActionProperties) r s V P (fun _ => 0) hP).2.2.1
  set Γ : ι → Connection (DeformationDomainFiber r s V) := fun n => P.domainFiberConnection (rescaledFrame (e n) (z n) (lam n) pq)
    (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)) with hΓdef
  have : FiniteDimensional ℝ (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) := inferInstance
  have : FiniteDimensional ℝ (Fin 4 → (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) := Module.Finite.pi
  have hSC2 := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (Fin 4 → (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) Kᶜ Γ (P.domainFiberConnection Frame.flat A0)).1 l hΓ
  obtain ⟨ρ5, hρ5, hUBΓ⟩ := hSC2.1 y₀ hy₀ k
  obtain ⟨ρ4, hρ4, -, hFUB⟩ := hFr y₀ hy₀
  obtain ⟨ρ1, hρ1, hJ1⟩ := hJ y₀ hy₀
  obtain ⟨ρ3, hρ3, hU3⟩ := hV.eventuallyUnitaryLocally_gauge y₀ hy₀
  choose M hM using hJ1
  set ρ := min (min ρ1 ρ3) (min ρ4 ρ5) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hρ3) (lt_min hρ4 hρ5)
  have hb1 : ball y₀ ρ ⊆ ball y₀ ρ1 := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hb3 : ball y₀ ρ ⊆ ball y₀ ρ3 := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hb4 : ball y₀ ρ ⊆ ball y₀ ρ4 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hb5 : ball y₀ ρ ⊆ ball y₀ ρ5 := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hUB := (Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (Fin 4 → (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) (Fin 4 → (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) (Fin 4 → (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) l
    (fun _ => ball y₀ ρ5)
  have hUBΓ' : UniformContDiffBound (l : Filter ι) (fun _ => ball y₀ ρ) k Γ :=
    hUB.2.1 k k (fun _ => ball y₀ ρ) Γ hUBΓ le_rfl (Eventually.of_forall fun _ => ⟨isOpen_ball, hb5⟩)
  have hFUB' := uniformlyBoundedFrames_mono hFUB isOpen_ball hb4
  have hCov := ((Fact.out : CovariantCoordinateBounds) ι (DeformationDomainFiber r s V) l (fun _ => ball y₀ ρ) _ hFUB').2.1 k Γ
  set sf : ι → RealFourSpace → DeformationDomainFiber r s V := fun n y => lam n • P.domainFiberAction (pq.1, pq.2, g n y)
    (w n (rescalingMap (e n) (z n) (lam n) pq y)) with hsf
  have hMev : ∀ᶠ n in (l : Filter ι), ∀ i ∈ Finset.range (k + 2), ∀ y' ∈ ball y₀ ρ1,
      lam n ^ (2 * i + 4) * j n i (rescalingMap (e n) (z n) (lam n) pq y') ≤ M i :=
    (Finset.range (k + 2)).eventually_all.2 fun i _ => hM i
  have hlam1 : ∀ᶠ n in (l : Filter ι), lam n < 1 := hS.tendsto_scale_zero.eventually (eventually_lt_nhds zero_lt_one)
  have hev : ∃ Cb : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (sf n) (ball y₀ ρ) ∧
      ∀ I : List (Fin 4), I.length ≤ k + 1 → ∀ x ∈ ball y₀ ρ,
        ‖iteratedCovariantDerivAlong (rescaledFrame (e n) (z n) (lam n) pq) (Γ n) I (sf n) x‖ ≤ Cb := by
    refine ⟨1 + ∑ m ∈ Finset.range (k + 2), |rescaledWordBound Kw M m|, ?_⟩
    filter_upwards [hW, hLF.eventually_controlled, hU3, hMev, hmap0 R hLF.radius_pos_and_le_one.1 (ρ + dist y₀ 0), hlam1]
      with n hWn hCn hUn hMn hmn hln
    obtain ⟨hinv, hmaps⟩ := hmn
    have hmapsρ : MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball y₀ ρ) (ball x₀ R) :=
      hmaps.mono_left (ball_subset_ball' le_rfl)
    have hU' : IsSmoothUnitaryOn (g n) (ball y₀ ρ) := ⟨hUn.contDiffOn.mono hb3, fun x hx => hUn.mem_unitary x (hb3 hx)⟩
    obtain ⟨-, -, -, -, hR'⟩ := hRO (e n) (ball x₀ R) (ball y₀ ρ) (A n) (z n) (lam n) pq (g n)
      (hCn.jetDensityInequalities 0).frame_isSmoothOn hCn.contDiffOn hinv (hS.scale_pos n) hS.norm_rotation_eq_one.1 hS.norm_rotation_eq_one.2 isOpen_ball hmapsρ hU'
    have hψs : ContDiff ℝ ∞ (rescalingMap (e n) (z n) (lam n) pq) := by
      unfold rescalingMap
      exact contDiff_const.add
        (((e n (z n)).comp (leftRightMulCLM (star pq.1) (star pq.2))).contDiff.const_smul (lam n))
    have hk : ContDiffOn ℝ ∞ (fun y => ((pq.1, pq.2, g n y) : SpinGaugeMonoid r s)) (ball y₀ ρ) :=
      contDiffOn_const.prodMk (contDiffOn_const.prodMk hU'.contDiffOn)
    have hw' : ContDiffOn ℝ ∞ (fun y => w n (rescalingMap (e n) (z n) (lam n) pq y)) (ball y₀ ρ) :=
      hWn.contDiffOn.comp hψs.contDiffOn hmapsρ
    refine ⟨((hact.comp_contDiffOn hk).clm_apply hw').const_smul (lam n), ?_⟩
    intro I hI x hx
    have hψx := hmapsρ hx
    have hsq : iteratedCovariantDerivNormSq (rescaledFrame (e n) (z n) (lam n) pq) (Γ n) I.length
        (fun x => P.domainFiberAction (pq.1, pq.2, g n x) (w n (rescalingMap (e n) (z n) (lam n) pq x))) x =
        lam n ^ (2 * I.length) * iteratedCovariantDerivNormSq (e n) (P.domainFiberConnection (e n) (A n)) I.length (w n)
          (rescalingMap (e n) (z n) (lam n) pq x) :=
      (hR' x hx).2.2.2.2.2.2.2 (w n) hWn.contDiffOn I.length
    have hs2 : iteratedCovariantDerivNormSq (rescaledFrame (e n) (z n) (lam n) pq) (Γ n) I.length (sf n) x =
        lam n ^ 2 * (lam n ^ (2 * I.length) * iteratedCovariantDerivNormSq (e n) (P.domainFiberConnection (e n) (A n)) I.length (w n)
          (rescalingMap (e n) (z n) (lam n) pq x)) := by
      rw [← hsq]; exact iteratedCovariantDerivNormSq_smul _ _ _ _ _ _
    have hB := sq_mul_pow_mul_le_rescaledWordBound (lam n) (iteratedCovariantDerivNormSq (e n) (P.domainFiberConnection (e n) (A n)) I.length (w n)
      (rescalingMap (e n) (z n) (lam n) pq x)) I.length k Kw M (fun i => j n i (rescalingMap (e n) (z n) (lam n) pq x))
      (hS.scale_pos n).le hln.le hI (Finset.sum_nonneg fun _ _ => by positivity)
      (fun h0 => by
        rw [h0, iteratedCovariantDerivNormSq_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (hWn.norm_le _ hψx) 2)
      (fun m' hm' => by rw [hm']; exact hWn.iteratedDerivNormSq_succ_le m' _ hψx)
      (fun i => (hCn.jetDensityInequalities 0).nonneg i _ hψx)
      (fun i hi => hMn i (Finset.mem_range.2 (by omega)) x (hb1 hx))
    have hmem : I.length ∈ Finset.range (k + 2) := Finset.mem_range.2 (by omega)
    calc ‖iteratedCovariantDerivAlong (rescaledFrame (e n) (z n) (lam n) pq) (Γ n) I (sf n) x‖
        ≤ 1 + iteratedCovariantDerivNormSq (rescaledFrame (e n) (z n) (lam n) pq) (Γ n) I.length (sf n) x :=
          le_one_add_of_sq_le (sq_norm_iteratedCovariantDerivAlong_le _ _ _ _ _)
      _ ≤ 1 + |rescaledWordBound Kw M I.length| := by rw [hs2]; linarith [le_abs_self (rescaledWordBound Kw M I.length)]
      _ ≤ 1 + ∑ m ∈ Finset.range (k + 2), |rescaledWordBound Kw M m| := by
          have := Finset.single_le_sum (f := fun m => |rescaledWordBound Kw M m|) (fun _ _ => abs_nonneg _) hmem
          linarith
  have h1 := hCov sf hUBΓ' hev
  exact ⟨ρ, hρ0, (Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) l (fun _ => ball y₀ ρ)
    |>.2.1 (k + 1) k (fun _ => ball y₀ ρ) sf h1 (Nat.le_succ k)
      (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)⟩

end RescaledWordBounds
end MonopoleEquations
