import MonopoleEquations.LinearizationLimits.InverseGaugeTransport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionLimitModGauge

theorem tendstoSmoothLocally_mono {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U U' : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hU' : U' ⊆ U) (ho : IsOpen U') : TendstoSmoothLocally l U' f g :=
  ⟨ho, h.contDiffOn.mono hU', fun x hx k => h.tendsto_iteratedFDeriv x (hU' hx) k⟩

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem isOpen_compl_finset (S : Finset X) : IsOpen ((↑S : Set X)ᶜ) := S.finite_toSet.isClosed.isOpen_compl

theorem tendstoSmoothLocally_extendByZero_inverseGaugeTransport [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hA : 𝒜.IsAdmissible) {B : LiftedPrincipalBundle P 𝒜}
    {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hρ : IsQuotientOrthogonalRep P ρ) {ι : Type} {l : Ultrafilter ι} (Bn : ι → B.EquivalentOffFinite) (B' : B.EquivalentOffFinite)
    (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hunit : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    (hk : ∀ a b, TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) x * star (g n b (𝒜.transition a b x))) (SpinGaugeMonoid.gaugePart (B'.1.liftedTransition a b)))
    (a b : Fin 𝒜.numCharts) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) {K : Set RealFourSpace} (hK : IsCompact K)
    (hKS : K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a) (hfK : ∀ y, y ∉ K → f y = 0)
    (hF : ContDiffOn ℝ ∞ ((B'.1.associatedCocycle ρ).extendByZero a f b) (𝒜.chartTargetOver (↑S)ᶜ b)) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ b)
      (fun n x => ρ (1, 1, g n b x) (((Bn n).1.associatedCocycle ρ).extendByZero a (inverseGaugeTransport ρ (g n a) f) b x))
      ((B'.1.associatedCocycle ρ).extendByZero a f b) := by
  have hSc := isOpen_compl_finset S
  refine tendstoSmoothLocally_of_local (hA.isOpen_chartImage _ hSc b) hF fun x₀ hx₀ => ?_
  by_cases h0 : x₀ ∈ 𝒜.overlap b a
  · obtain ⟨hy₀, -⟩ := transition_mem_chartTargetOver (Ω := (↑S)ᶜ) h0 hx₀.2
    obtain ⟨ρ1, hρ1, hU1⟩ := hunit b x₀ hx₀
    obtain ⟨ρ2, hρ2, hU2⟩ := hunit a (𝒜.transition b a x₀) hy₀
    set Vs := ((𝒜.overlap b a ∩ 𝒜.chartTargetOver (↑S)ᶜ b) ∩ ball x₀ ρ1) ∩ (𝒜.overlap b a ∩ 𝒜.transition b a ⁻¹' ball (𝒜.transition b a x₀) ρ2)
      with hVs
    have hVo : IsOpen Vs := (((hA.isOpen_overlap b a).inter (hA.isOpen_chartImage _ hSc b)).inter isOpen_ball).inter
      ((hA.contDiffOn_transition b a).continuousOn.isOpen_inter_preimage (hA.isOpen_overlap b a) isOpen_ball)
    have hx₀V : x₀ ∈ Vs := by
      rw [hVs]
      exact ⟨⟨⟨h0, hx₀⟩, mem_ball_self hρ1⟩, h0, show 𝒜.transition b a x₀ ∈ ball (𝒜.transition b a x₀) ρ2 from mem_ball_self hρ2⟩
    have hVov : Vs ⊆ 𝒜.overlap b a := fun x hx => hx.1.1.1
    have hG := tendstoSmoothLocally_mono (hk b a) (fun x hx => hx.1.1) hVo
    have hks : ContDiffOn ℝ ∞ (B'.1.liftedTransition b a) Vs := (B'.1.contDiffOn_liftedTransition b a).mono hVov
    set L1 : GaugeAmbientAlgebra r s →L[ℝ] SpinGaugeMonoid r s :=
      ContinuousLinearMap.inr ℝ ℍ (ℍ × GaugeAmbientAlgebra r s) ∘L ContinuousLinearMap.inr ℝ ℍ (GaugeAmbientAlgebra r s) with hL1
    have hc : ContDiffOn ℝ ∞ (fun x => (((B'.1.liftedTransition b a x).1, (B'.1.liftedTransition b a x).2.1, 0) : SpinGaugeMonoid r s)) Vs :=
      (contDiff_fst.comp_contDiffOn hks).prodMk
        ((contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hks)).prodMk contDiffOn_const)
    have hT := ((tendstoSmoothLocally_const (l := (l : Filter ι)) hVo hc).add (hG.continuousLinearMap L1)).congr_of_forall_eq
      (f' := fun n x => (((B'.1.liftedTransition b a x).1, (B'.1.liftedTransition b a x).2.1,
        g n b x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition b a) x * star (g n a (𝒜.transition b a x))) : SpinGaugeMonoid r s))
      (g' := B'.1.liftedTransition b a) (fun n x => by simp [hL1]) (fun x => by simp [hL1, SpinGaugeMonoid.gaugePart])
    have hρT := hT.comp_contDiffOn isOpen_univ hρ.contDiff.contDiffOn (mapsTo_univ _ _)
    have hfψ : TendstoSmoothLocally (l : Filter ι) Vs (fun _ x => f (𝒜.transition b a x)) (fun x => f (𝒜.transition b a x)) :=
      tendstoSmoothLocally_const hVo (hf.comp_contDiffOn ((hA.contDiffOn_transition b a).mono hVov))
    refine ⟨Vs, hVo, hx₀V, _, _, hρT.bilinear (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) hfψ, fun x hx => ?_, ?_⟩
    · rw [extendByZero_of_mem_overlap _ a b f (hVov hx)]; rfl
    · filter_upwards [hU1, hU2] with n h1 h2 x hx
      have hxo := hVov hx
      have hgb : g n b x ∈ unitary (GaugeAmbientAlgebra r s) := h1.mem_unitary x hx.1.2
      have hga : star (g n a (𝒜.transition b a x)) ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem (h2.mem_unitary _ hx.2.2)
      have hkn := (Bn n).1.liftedTransition_mem_unitary b a x hxo
      have e1 := hρ.map_mul _ hkn _ (mk_one_one_mem_unitary hga)
      have e2 := hρ.map_mul _ (mk_one_one_mem_unitary hgb) _ (mul_mem hkn (mk_one_one_mem_unitary hga))
      have hs1 := (Bn n).2.1 b a x hxo
      have hs2 := B'.2.1 b a x hxo
      beta_reduce
      rw [extendByZero_of_mem_overlap _ a b _ hxo]
      show ρ (1, 1, g n b x) (ρ ((Bn n).1.liftedTransition b a x) (ρ (1, 1, star (g n a (𝒜.transition b a x))) (f (𝒜.transition b a x)))) = _
      rw [← ContinuousLinearMap.mul_apply (ρ ((Bn n).1.liftedTransition b a x)), ← e1, ← ContinuousLinearMap.mul_apply, ← e2]
      simp only [ContinuousLinearMap.id_apply]
      congr 2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [hs1.1, hs2.1]
      · simp [hs1.2, hs2.2]
      · simp [SpinGaugeMonoid.gaugePart, mul_assoc]
  · have hKU : K ⊆ 𝒜.chartTarget a := fun y hy => (hKS hy).1
    have hC : IsCompact ((𝒜.chart a).symm '' K) :=
      hK.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
    set Vs := 𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' ((𝒜.chart a).symm '' K)ᶜ with hVs
    have hVo : IsOpen Vs := (𝒜.chart b).isOpen_inter_preimage_symm hC.isClosed.isOpen_compl
    have hnot : ∀ x ∈ Vs, x ∈ 𝒜.overlap b a → 𝒜.transition b a x ∉ K := by
      intro x hx hxo hK'
      apply hx.2
      exact ⟨𝒜.transition b a x, hK', (𝒜.chart a).left_inv hxo.2⟩
    have hx₀V : x₀ ∈ Vs := by
      refine ⟨hx₀.1, fun ⟨y, hy, hy'⟩ => h0 ⟨hx₀.1, ?_⟩⟩
      show (𝒜.chart b).symm x₀ ∈ (𝒜.chart a).source
      rw [← hy']; exact (𝒜.chart a).map_target (hKU hy)
    refine ⟨Vs, hVo, hx₀V, fun _ _ => 0, fun _ => 0, tendstoSmoothLocally_const hVo contDiffOn_const, fun x hx => ?_,
      Eventually.of_forall fun n x hx => ?_⟩
    · exact extendByZero_eq_zero _ a b f x fun hxo => hfK _ (hnot x hx hxo)
    · show ρ (1, 1, g n b x) _ = 0
      rw [extendByZero_eq_zero _ a b _ x fun hxo => inverseGaugeTransport_eq_zero ρ (g n a) f (hfK _ (hnot x hx hxo)), map_zero]

end SectionLimitModGauge
end MonopoleEquations
