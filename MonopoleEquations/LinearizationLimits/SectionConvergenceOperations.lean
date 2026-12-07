import MonopoleEquations.LinearizationLimits.SectionConvergenceNormBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionConvergenceModGauge
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {ι : Type} {l : Ultrafilter ι} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSmoothLocally_const_of_tendsto {U : Set RealFourSpace} (hU : IsOpen U) {c : ι → ℝ} {c' : ℝ}
    (h : Tendsto c (l : Filter ι) (𝓝 c')) : TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) (fun _ => c') := by
  refine ⟨hU, contDiffOn_const, fun x _ k => ⟨1, one_pos, fun ε hε => ?_⟩⟩
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn
  refine ⟨contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq, ← dist_eq_norm]; exact hn.le
  · rw [iteratedFDeriv_const_of_ne hj.ne', iteratedFDeriv_const_of_ne hj.ne']; simp [hε.le]

theorem tendstoSectionsModGauge_smul {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W} (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    {c : ι → ℝ} {c' : ℝ} (h : Tendsto c (l : Filter ι) (𝓝 c')) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) (fun n => c n • u n) (c' • u') := fun a =>
  ((tendstoSmoothLocally_const_of_tendsto (hc a).isOpen h).smul (hc a)).congr_of_forall_eq (fun n x => by simp [gaugeAction_smul]) (fun x => rfl)

theorem tendstoSectionsModGauge_add {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W} (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    (hd : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) v v') :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) (fun n => u n + v n) (u' + v') := fun a =>
  ((hc a).add (hd a)).congr_of_forall_eq (fun n x => by simp [gaugeAction_add]) (fun x => rfl)

theorem tendstoSectionsModGauge_sub {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W} (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    (hd : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) v v') :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) (fun n => u n - v n) (u' - v') := fun a =>
  ((hc a).sub (hd a)).congr_of_forall_eq (fun n x => by simp [gaugeAction_sub]) (fun x => rfl)

section
variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] [Fact StandardRepresentationsCompatible] [Fact IntegralTendstoOfBoundedConvergence] [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}

theorem tendsto_l2Inner (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hρ : IsQuotientOrthogonalRep P ρ) {tn : ι → ℝ} {t' : ℝ}
    (ht : Tendsto tn (l : Filter ι) (𝓝 t'))
    (hU : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    {Bn : ι → LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P 𝒜} (Mn : ∀ n, CompatibleMetric (Bn n)) (M' : CompatibleMetric B')
    {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W}
    (huv : ∀ᶠ n in (l : Filter ι), ((Bn n).associatedCocycle ρ).IsSmoothSection (u n) ∧ ((Bn n).associatedCocycle ρ).IsSmoothSection (v n))
    (hu' : (B'.associatedCocycle ρ).IsSmoothSection u') (hv' : (B'.associatedCocycle ρ).IsSmoothSection v')
    (hcu : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u') (hcv : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) v v')
    {C : ℝ} (hC : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C ∧ 𝒜.IsNormBoundedBy (v n) C) :
    Tendsto (fun n => (M (tn n)).l2Inner (u n) (v n)) (l : Filter ι) (𝓝 ((M t').l2Inner u' v')) := by
  have val : ∀ n, ((Bn n).associatedCocycle ρ).IsOrthogonalCocycle := fun n =>
    (‹Fact StandardRepresentationsCompatible›.out r s V X P 𝒜 (Bn n) (Mn n) hP).2.2.2 W ρ hρ
  have val' : (B'.associatedCocycle ρ).IsOrthogonalCocycle := (‹Fact StandardRepresentationsCompatible›.out r s V X P 𝒜 B' M' hP).2.2.2 W ρ hρ
  refine ‹Fact IntegralTendstoOfBoundedConvergence›.out r s V X P 𝒜 B M hP hM ι l tn t' S (fun n a x => ⟪u n a x, v n a x⟫)
    (fun a x => ⟪u' a x, v' a x⟫) (C * C) ht ?_ ?_ ?_
  · exact ((‹Fact HasSmoothSectionCalculus›.out (M 0).frameGeometry (B'.associatedCocycle ρ) (B'.associatedCocycle ρ)).isSmooth_inner val' hu' hv').1
  · filter_upwards [huv, hC] with n h1 h2
    refine ⟨((‹Fact HasSmoothSectionCalculus›.out (M 0).frameGeometry ((Bn n).associatedCocycle ρ) ((Bn n).associatedCocycle ρ)).isSmooth_inner (val n) h1.1 h1.2).1,
      fun a x hx => ?_⟩
    have e1 := h2.1 a x hx
    have e2 := h2.2 a x hx
    have hC0 : 0 ≤ C := (norm_nonneg _).trans e1
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul e1 e2 (norm_nonneg _) hC0)
  · intro a K hK hKc
    have h1 := (hcu a).bilinear (innerSL ℝ) (hcv a)
    have h2 := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ _ _ _).1 (l : Filter ι) h1).2.2.2.1 K hK hKc
    have h3 := h2.1.congr ((eventually_forall_mem_unitary_of_isCompact (hU a) hK hKc).mono fun n hn x hx =>
      (show innerSL ℝ (gaugeAction ρ (g n a x) (u n a x)) (gaugeAction ρ (g n a x) (v n a x)) = ⟪u n a x, v n a x⟫ by
        rw [innerSL_apply_apply]; exact inner_gaugeAction_of_mem_unitary hρ (hn x hx) _ _))
    refine h3.congr_right ?_
    intro x _
    show innerSL ℝ (u' a x) (v' a x) = ⟪u' a x, v' a x⟫
    rw [innerSL_apply_apply]

theorem tendsto_l2NormSq_sub (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hρ : IsQuotientOrthogonalRep P ρ) {tn : ι → ℝ} {t' : ℝ}
    (ht : Tendsto tn (l : Filter ι) (𝓝 t'))
    (hU : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    {Bn : ι → LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P 𝒜} (Mn : ∀ n, CompatibleMetric (Bn n)) (M' : CompatibleMetric B')
    {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W}
    (huv : ∀ᶠ n in (l : Filter ι), ((Bn n).associatedCocycle ρ).IsSmoothSection (u n) ∧ ((Bn n).associatedCocycle ρ).IsSmoothSection (v n))
    (hu' : (B'.associatedCocycle ρ).IsSmoothSection u') (hv' : (B'.associatedCocycle ρ).IsSmoothSection v')
    (hcu : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u') (hcv : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) v v')
    {C : ℝ} (hC : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C ∧ 𝒜.IsNormBoundedBy (v n) C) :
    Tendsto (fun n => (M (tn n)).l2NormSq (u n - v n)) (l : Filter ι) (𝓝 ((M t').l2NormSq (u' - v'))) := by
  have hw : ∀ᶠ n in (l : Filter ι), ((Bn n).associatedCocycle ρ).IsSmoothSection (u n - v n) ∧ ((Bn n).associatedCocycle ρ).IsSmoothSection (u n - v n) :=
    huv.mono fun n h =>
      have e : ((Bn n).associatedCocycle ρ).IsSmoothSection (u n - v n) :=
        (‹Fact HasSmoothSectionCalculus›.out (M 0).frameGeometry ((Bn n).associatedCocycle ρ) ((Bn n).associatedCocycle ρ)).isSmoothSection_sub h.1 h.2
      ⟨e, e⟩
  have hw' : (B'.associatedCocycle ρ).IsSmoothSection (u' - v') := (‹Fact HasSmoothSectionCalculus›.out (M 0).frameGeometry (B'.associatedCocycle ρ) (B'.associatedCocycle ρ)).isSmoothSection_sub hu' hv'
  have hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n - v n) (C + C) ∧ 𝒜.IsNormBoundedBy (u n - v n) (C + C) :=
    hC.mono fun n h =>
      have e : 𝒜.IsNormBoundedBy (u n - v n) (C + C) := fun a x hx =>
        (norm_sub_le _ _).trans (add_le_add (h.1 a x hx) (h.2 a x hx))
      ⟨e, e⟩
  have := tendsto_l2Inner (M := M) hP hM hρ ht hU Mn M' hw hw' hw' (tendstoSectionsModGauge_sub hcu hcv) (tendstoSectionsModGauge_sub hcu hcv) hb
  simpa only [CompatibleMetric.l2NormSq, CompatibleMetric.l2Inner, real_inner_self_eq_norm_sq] using this
end

end SectionConvergenceModGauge
end MonopoleEquations
