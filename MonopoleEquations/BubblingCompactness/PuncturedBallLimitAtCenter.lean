import MonopoleEquations.BubblingCompactness.SlitBallJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SlitBallExtension
variable {ι : Type} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def starContinuousLinearMap (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => Prod.ext (funext fun i => Quaternion.star_smul c (a.1 i))
      (funext fun j => by
        show star (c • a.2 j) = c • star (a.2 j)
        rw [star_smul, star_trivial]) }

theorem exists_contDiffOn_extension_of_uniformContDiffBound [Fact SmoothExtensionAcrossRay] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : Set RealFourSpace} (hB : IsOpen B) (q : RealFourSpace) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f (B \ negRay q))
    (hUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => B \ negRay q) k (fun _ => f)) :
    ∃ g : RealFourSpace → W, ContDiffOn ℝ ∞ g B ∧ EqOn g f (B \ negRay q) := by
  refine (Fact.out : SmoothExtensionAcrossRay) W B q f hB hf (fun x hx => ?_)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hB x hx
  refine ⟨ρ, hρ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hUB k
  obtain ⟨-, -, hb⟩ := eventually_top.1 hC ()
  exact ⟨C, fun y hy => hb k le_rfl y ⟨hsub hy.1, hy.2⟩⟩

theorem exists_contDiffOn_extension_across_negRay [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds]
    [Fact SmoothExtensionAcrossRay] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {e' : Frame} {R ρ : ℝ}
    {q : RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} (he' : e'.IsSmoothOn (ball 0 R)) (hρR : ρ < R)
    (hq : ‖q‖ ≤ ρ) (hG : ConvergesAfterGauge P (l : Filter ι) D g ⟨ball 0 ρ \ negRay q, e', A, Φ⟩)
    (hrad : IsRadialGauge e' A q (ball 0 ρ \ negRay q))
    (hstar : StarConvex ℝ q (ball 0 ρ \ negRay q))
    (hJ : ∀ d, ∃ t, ∀ y ∈ ball 0 ρ \ negRay q, ∀ᶠ n in (l : Filter ι), (D n).FieldJetBound P d y t) :
    (∃ A' : GaugePotential r s, ContDiffOn ℝ ∞ A' (ball 0 ρ) ∧ EqOn A' A (ball 0 ρ \ negRay q)) ∧
    (∃ Φ' : RealFourSpace → V, ContDiffOn ℝ ∞ Φ' (ball 0 ρ) ∧ EqOn Φ' Φ (ball 0 ρ \ negRay q)) := by
  have hΩo : IsOpen (ball (0 : RealFourSpace) ρ \ negRay q) := isOpen_ball_diff_negRay q ρ
  have hFUB : UniformlyBoundedFrames (⊤ : Filter Unit) (fun _ => ball (0 : RealFourSpace) ρ \ negRay q) (fun _ => e') :=
    uniformlyBoundedFrames_of_subset_closedBall he' hρR (sdiff_subset.trans ball_subset_closedBall) hΩo
  have hjets := exists_jet_bound_of_convergesAfterGauge P τ hP hG hJ
  have hAUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => ball (0 : RealFourSpace) ρ \ negRay q) k (fun _ => A) := by
    refine (Fact.out : RadialGaugeBound) r s Unit ⊤ (fun _ => ball (0 : RealFourSpace) ρ \ negRay q) (fun _ => q)
      (fun _ => e') (fun _ => A) (2 * ρ) hFUB
      (eventually_top.2 fun _ => ⟨hstar, ?_, hG.tendsto_potential.contDiffOn, hrad⟩) (fun k => ?_)
    · intro y hy
      have h1 := mem_ball_zero_iff.1 hy.1
      rw [mem_ball, dist_eq_norm]
      calc ‖y - q‖ ≤ ‖y‖ + ‖q‖ := norm_sub_le _ _
        _ < 2 * ρ := by linarith
    · obtain ⟨C, hC⟩ := hjets k
      exact ⟨C, eventually_top.2 fun _ I hI i j x hx => (hC I hI x hx).1 i j⟩
  let L : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (Fin 4 → (V →L[ℝ] V)) :=
    ContinuousLinearMap.pi fun i => P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i
  have hΓUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => ball (0 : RealFourSpace) ρ \ negRay q) k
      (fun _ => P.gaugeConnection A) := fun k =>
    ((hAUB k).continuousLinearMap_comp L).congr_eventuallyEqOn (eventually_top.2 fun _ => fun x _ => funext fun i => rfl)
  have hΦUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => ball (0 : RealFourSpace) ρ \ negRay q) k (fun _ => Φ) := by
    intro k
    have := ((Fact.out : CovariantCoordinateBounds) Unit V ⊤ (fun _ => ball (0 : RealFourSpace) ρ \ negRay q) (fun _ => e')
      hFUB).2.1 k (fun _ => P.gaugeConnection A) (fun _ => Φ) (hΓUB k) ?_
    · exact this.mono (Nat.le_succ k) (eventually_top.2 fun _ => ⟨hΩo, subset_rfl⟩)
    · obtain ⟨C, hC⟩ := hjets (k + 1)
      exact ⟨C, eventually_top.2 fun _ => ⟨hG.tendsto_spinor.contDiffOn, fun I hI x hx => (hC I hI x hx).2⟩⟩
  exact ⟨exists_contDiffOn_extension_of_uniformContDiffBound isOpen_ball q hG.tendsto_potential.contDiffOn hAUB, exists_contDiffOn_extension_of_uniformContDiffBound isOpen_ball q hG.tendsto_spinor.contDiffOn hΦUB⟩

end SlitBallExtension
open SlitBallExtension

theorem puncturedBallLimitAtZero_holds [Fact StarConvexGaugeLimitExists] [Fact GaugeLimitsDifferByTransform] [Fact GaugeLimitPatching] [Fact GaugeTransformExtendsAcrossRay]
    [Fact SmoothExtensionAcrossRay] [Fact GaugeInvariantsConverge] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundComp]
    [Fact TendstoSmoothLocallyProperties] : PuncturedBallLimitAtZero := by
  intro r s V _ _ _ P τ hP ι l D e' R hR he' hok hse hjl hJ
  set ρ : ℝ := R / 2 with hρ
  set q : RealFourSpace := EuclideanSpace.single 0 (R / 4) with hqdef
  have hqn : ‖q‖ = R / 4 := by
    rw [hqdef, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hqn; linarith
  have hqρ : ‖q‖ < ρ := by rw [hqn]; linarith
  have hmqρ : ‖-q‖ < ρ := by rw [norm_neg]; exact hqρ
  have hρR : ρ < R := by linarith
  set Ωp := ball (0 : RealFourSpace) ρ \ negRay q with hΩp
  set Ωm := ball (0 : RealFourSpace) ρ \ negRay (-q) with hΩm
  set Ωi := Ωm \ negRay q with hΩi
  have hUn : Ωp ∪ Ωm = ball (0 : RealFourSpace) ρ \ {0} := ball_diff_negRay_union_neg q ρ hq0
  have hIn : Ωp ∩ Ωm = Ωi := ball_diff_negRay_inter_neg q ρ
  have hΩpo : IsOpen Ωp := isOpen_ball_diff_negRay q ρ
  have hΩmo : IsOpen Ωm := isOpen_ball_diff_negRay (-q) ρ
  have hΩio : IsOpen Ωi := hΩmo.sdiff (isClosed_negRay q)
  have hBR : ball (0 : RealFourSpace) ρ ⊆ ball 0 R := ball_subset_ball hρR.le
  have hsub : ∀ S ⊆ ball (0 : RealFourSpace) ρ \ {0}, S ⊆ ball (0 : RealFourSpace) R \ {0} := fun S hS =>
    hS.trans (sdiff_subset_sdiff_left hBR)
  have hpsub : Ωp ⊆ ball 0 R \ {0} := hsub Ωp (hUn ▸ subset_union_left)
  have hmsub : Ωm ⊆ ball 0 R \ {0} := hsub Ωm (hUn ▸ subset_union_right)
  have hSL := (Fact.out : StarConvexGaugeLimitExists) r s V P τ hP ι l D
  obtain ⟨gp, Ap, Φp, hGp, hRp⟩ := hSL Ωp q e' (isSmoothOn_mono he' (sdiff_subset.trans hBR) hΩpo)
    (starConvex_ball_diff_negRay q ρ hqρ hq0) (fun x hx => hok x (hpsub hx)) (hse.mono hpsub hΩpo)
    (fun x hx => hjl x (hpsub hx))
  obtain ⟨gm, Am, Φm, hGm, -⟩ := hSL Ωm (-q) e' (isSmoothOn_mono he' (sdiff_subset.trans hBR) hΩmo)
    (starConvex_ball_diff_negRay (-q) ρ hmqρ (neg_ne_zero.2 hq0)) (fun x hx => hok x (hmsub hx))
    (hse.mono hmsub hΩmo) (fun x hx => hjl x (hmsub hx))
  obtain ⟨⟨A', hA'sm, hA'eq⟩, ⟨Φ', hΦ'sm, hΦ'eq⟩⟩ := exists_contDiffOn_extension_across_negRay P τ hP he' hρR hqρ.le hGp hRp
    (starConvex_ball_diff_negRay q ρ hqρ hq0)
    (fun d => by obtain ⟨t, ht⟩ := hJ d; exact ⟨t, fun y hy => ht y (hpsub hy)⟩)
  have hinvConv := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D gp _ hGp
  have hIm := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D gm _ hGm
  have hip : Ωi ⊆ Ωp := fun x hx => ⟨hx.1.1, hx.2⟩
  have hGp' := hinvConv.2.2.1 Ωi hip hΩio
  have hGm' := hIm.2.2.1 Ωi sdiff_subset hΩio
  obtain ⟨t, htU, htS, htA, htΦ⟩ := (Fact.out : GaugeLimitsDifferByTransform) r s V P τ hP ι l D gp gm Ωi e' Ap Am
    Φp Φm hGp' hGm'
  obtain ⟨t', ht'U, ht't, ht'A⟩ := (Fact.out : GaugeTransformExtendsAcrossRay) r s e' Ωm q Am A' t
    (isSmoothOn_mono he' (sdiff_subset.trans hBR) hΩmo) hGm.tendsto_potential.contDiffOn (hA'sm.mono sdiff_subset) htU
    (fun x hx => (hA'eq (hip hx)).trans (htA hx))
  have hact : ContinuousOn (fun x => P.groupAction (t' x) (Φm x)) Ωm :=
    (hP.contDiff_groupAction.continuous.comp_continuousOn ht'U.contDiffOn.continuousOn).clm_apply
      hGm.tendsto_spinor.contDiffOn.continuousOn
  have hΦ'm : EqOn Φ' (fun x => P.groupAction (t' x) (Φm x)) Ωm :=
    EqOn.of_subset_closure (fun x hx => (hΦ'eq (hip hx)).trans ((htΦ hx).trans
        (by simp only [ht't hx]))) (hΦ'sm.continuousOn.mono sdiff_subset) hact sdiff_subset
      (subset_closure_diff_negRay hΩmo q)
  have hGm3 : ConvergesAfterGauge P (l : Filter ι) D (fun n x => t' x * gm n x) ⟨Ωm, e', A', Φ'⟩ :=
    convergesAfterGauge_congr (A := gaugeTransform e' t' Am) (Φ := fun x => P.groupAction (t' x) (Φm x)) (hIm.2.2.2.1 t' ht'U)
      (fun x hx => (ht'A hx).symm) (fun x hx => (hΦ'm hx).symm)
  have hGp3 : ConvergesAfterGauge P (l : Filter ι) D gp ⟨Ωp, e', A', Φ'⟩ :=
    convergesAfterGauge_congr hGp (fun x hx => (hA'eq hx).symm) (fun x hx => (hΦ'eq hx).symm)
  have hstar : ContDiffOn ℝ ∞ (fun x => star (t' x)) Ωi :=
    (starContinuousLinearMap r s).contDiff.comp_contDiffOn (ht'U.contDiffOn.mono (sdiff_subset : Ωi ⊆ Ωm))
  have h1 := tendstoSmoothLocally_mul_right htS hstar
  have h2 : TendstoSmoothLocally (l : Filter ι) (Ωp ∩ Ωm) (fun n x => gp n x * star (t' x * gm n x))
      (fun _ => 1) := by
    rw [hIn]
    refine tendstoSmoothLocally_congr_limit (h1.congr_of_forall_eq (fun n x => by rw [star_mul, mul_assoc]) (fun _ => rfl))
      (fun x hx => ?_)
    show t x * star (t' x) = 1
    rw [ht't hx]; exact (htU.mem_unitary x hx).2
  obtain ⟨u, hu⟩ := (Fact.out : GaugeLimitPatching) r s V P τ hP ι l D gp (fun n x => t' x * gm n x) Ωp Ωm
    e' A' Φ' hGp3 hGm3 h2
  rw [hUn] at hu
  exact ⟨u, A', Φ', hA'sm, hΦ'sm, hu⟩

instance instFactPuncturedBallLimitAtZero
    [Fact StarConvexGaugeLimitExists] [Fact GaugeLimitsDifferByTransform] [Fact GaugeLimitPatching] [Fact GaugeTransformExtendsAcrossRay]
    [Fact SmoothExtensionAcrossRay] [Fact GaugeInvariantsConverge] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundComp]
    [Fact TendstoSmoothLocallyProperties] : Fact PuncturedBallLimitAtZero := ⟨puncturedBallLimitAtZero_holds⟩

end MonopoleEquations
