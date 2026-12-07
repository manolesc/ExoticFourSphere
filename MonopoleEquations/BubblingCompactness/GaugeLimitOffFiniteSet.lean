import MonopoleEquations.BubblingCompactness.SmoothExtensionAcrossShadowRays
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialLimitExtension
variable {ι : Type} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem tendstoSmoothLocally_empty {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : Filter ι)
    (f : ι → RealFourSpace → W) (g : RealFourSpace → W) : TendstoSmoothLocally l ∅ f g :=
  ⟨isOpen_empty, contDiffOn_empty, fun _ hx => hx.elim⟩

theorem convergesAfterGauge_of_eq_empty (P : QuaternionicRepresentation r s V) (l : Filter ι) (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s)
    (e' : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) {U : Set RealFourSpace} (hU : U = ∅) :
    ConvergesAfterGauge P l D g ⟨U, e', A, Φ⟩ := by
  subst hU
  exact ⟨⟨isOpen_empty, contDiffOn_empty, fun _ hx => hx.elim⟩, fun _ hx => hx.elim,
    fun _ hx => hx.elim, tendstoSmoothLocally_empty _ _ _, tendstoSmoothLocally_empty _ _ _, tendstoSmoothLocally_empty _ _ _⟩

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => Prod.ext (funext fun i => Quaternion.star_smul c (a.1 i))
      (funext fun j => by
        show star (c • a.2 j) = c • star (a.2 j)
        rw [star_smul, star_trivial]) }

end RadialLimitExtension
open RadialLimitExtension SlitBallExtension

theorem gaugeLimitOffFiniteSet_holds [Fact ShadowRaysGeometry] [Fact SmoothExtensionAcrossShadowRays] [Fact StarConvexGaugeLimitExists] [Fact GaugeLimitsDifferByTransform]
    [Fact GaugeLimitPatching] [Fact GaugeInvariantsConverge] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundComp]
    [Fact TendstoSmoothLocallyProperties] : GaugeLimitOffFiniteSet := by
  intro r s V _ _ _ P τ hP ι l D U S e' hconv hSf he' hok hse hjl hpj
  have hU : IsOpen U := he'.isOpen
  set S₀ := S ∩ U with hS₀
  have hS₀f : S₀.Finite := hSf.subset inter_subset_left
  have hUS : U \ S = U \ S₀ := by
    ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h, h1⟩⟩
  rw [hUS] at hok hse hjl ⊢
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · refine ⟨fun _ _ => 1, 0, 0, by rw [hUe]; exact contDiffOn_empty,
      by rw [hUe]; exact contDiffOn_empty, convergesAfterGauge_of_eq_empty _ _ _ _ _ _ _ (by rw [hUe, empty_sdiff])⟩
  obtain ⟨hall, q, hqU, q', hq'U, hgq, hgq', hinter, -⟩ :=
    (Fact.out : ShadowRaysGeometry) U S₀ hU hconv hUne hS₀f
  have hZp := hall q
  have hZm := hall q'
  set Ωp := U \ shadowRays q S₀ with hΩp
  set Ωm := U \ shadowRays q' S₀ with hΩm
  set Ωi := Ωm \ shadowRays q S₀ with hΩi
  have hΩpo : IsOpen Ωp := hU.sdiff hZp.1
  have hΩmo : IsOpen Ωm := hU.sdiff hZm.1
  have hΩio : IsOpen Ωi := hΩmo.sdiff hZp.1
  have hpsub : Ωp ⊆ U \ S₀ := fun x hx => ⟨hx.1, fun h => hx.2 (hZp.2.2.1 h)⟩
  have hmsub : Ωm ⊆ U \ S₀ := fun x hx => ⟨hx.1, fun h => hx.2 (hZm.2.2.1 h)⟩
  have hUn : Ωp ∪ Ωm = U \ S₀ := diff_shadowRays_union_diff_shadowRays hinter
  have hIn : Ωp ∩ Ωm = Ωi := by
    ext x; constructor
    · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩
  have hip : Ωi ⊆ Ωp := fun x hx => ⟨hx.1.1, hx.2⟩
  have hSL := (Fact.out : StarConvexGaugeLimitExists) r s V P τ hP ι l D
  obtain ⟨gp, Ap, Φp, hGp, hRp⟩ := hSL Ωp q e' (RadialLimitExtension.isSmoothOn_of_subset_of_isOpen he' sdiff_subset hΩpo)
    (hZp.2.2.2 hqU hgq.1) (fun x hx => hok x (hpsub hx)) (hse.mono hpsub hΩpo)
    (fun x hx => hjl x (hpsub hx))
  obtain ⟨gm, Am, Φm, hGm, -⟩ := hSL Ωm q' e' (RadialLimitExtension.isSmoothOn_of_subset_of_isOpen he' sdiff_subset hΩmo)
    (hZm.2.2.2 hq'U hgq'.1) (fun x hx => hok x (hmsub hx)) (hse.mono hmsub hΩmo)
    (fun x hx => hjl x (hmsub hx))
  obtain ⟨⟨A', hA'sm, hA'eq⟩, ⟨Φ', hΦ'sm, hΦ'eq⟩⟩ :=
    exists_smooth_extension_across_shadowRays P τ hP hconv hS₀f hqU hgq he' hGp hRp hjl hpj
  have hinvConv := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D gp _ hGp
  have hIm := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D gm _ hGm
  have hGp' := hinvConv.2.2.1 Ωi hip hΩio
  have hGm' := hIm.2.2.1 Ωi sdiff_subset hΩio
  obtain ⟨t, htU, htS, htA, htΦ⟩ := (Fact.out : GaugeLimitsDifferByTransform) r s V P τ hP ι l D gp gm Ωi e' Ap Am
    Φp Φm hGp' hGm'
  obtain ⟨t', ht'U, ht't, ht'A⟩ := ((Fact.out : SmoothExtensionAcrossShadowRays) Ωm S₀ (shadowRays q S₀) hΩmo hS₀f
    (Or.inr ⟨q, hgq, rfl⟩)).2 r s e' Am A' t (RadialLimitExtension.isSmoothOn_of_subset_of_isOpen he' sdiff_subset hΩmo)
    hGm.tendsto_potential.contDiffOn (hA'sm.mono sdiff_subset) htU (fun x hx => (hA'eq (hip hx)).trans (htA hx))
  have hact : ContinuousOn (fun x => P.groupAction (t' x) (Φm x)) Ωm :=
    (hP.contDiff_groupAction.continuous.comp_continuousOn ht'U.contDiffOn.continuousOn).clm_apply
      hGm.tendsto_spinor.contDiffOn.continuousOn
  have hΦ'm : EqOn Φ' (fun x => P.groupAction (t' x) (Φm x)) Ωm :=
    EqOn.of_subset_closure (fun x hx => (hΦ'eq (hip hx)).trans ((htΦ hx).trans
        (by simp only [ht't hx]))) (hΦ'sm.continuousOn.mono sdiff_subset) hact sdiff_subset
      (RadialLimitExtension.subset_closure_diff_of_dense_compl hΩmo hZp.2.1)
  have hGm3 : ConvergesAfterGauge P (l : Filter ι) D (fun n x => t' x * gm n x) ⟨Ωm, e', A', Φ'⟩ :=
    convergesAfterGauge_congr (A := gaugeTransform e' t' Am) (Φ := fun x => P.groupAction (t' x) (Φm x)) (hIm.2.2.2.1 t' ht'U)
      (fun x hx => (ht'A hx).symm) (fun x hx => (hΦ'm hx).symm)
  have hGp3 : ConvergesAfterGauge P (l : Filter ι) D gp ⟨Ωp, e', A', Φ'⟩ :=
    convergesAfterGauge_congr hGp (fun x hx => (hA'eq hx).symm) (fun x hx => (hΦ'eq hx).symm)
  have hstar : ContDiffOn ℝ ∞ (fun x => star (t' x)) Ωi :=
    (RadialLimitExtension.starCLM r s).contDiff.comp_contDiffOn (ht'U.contDiffOn.mono (sdiff_subset : Ωi ⊆ Ωm))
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

instance instFactGaugeLimitOffFiniteSet
    [Fact ShadowRaysGeometry] [Fact SmoothExtensionAcrossShadowRays] [Fact StarConvexGaugeLimitExists] [Fact GaugeLimitsDifferByTransform]
    [Fact GaugeLimitPatching] [Fact GaugeInvariantsConverge] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundComp]
    [Fact TendstoSmoothLocallyProperties] : Fact GaugeLimitOffFiniteSet := ⟨gaugeLimitOffFiniteSet_holds⟩

end MonopoleEquations
