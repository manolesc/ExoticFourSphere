import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetInnerContinuity
open scoped Topology ContDiff RealInnerProductSpace Manifold
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoordinateScaleExistence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem isSmoothSection_and_eq_zero_off_chartTarget (u : κ.smoothSections) : κ.IsSmoothSection u.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u.1 a x = 0 := u.2

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem contDiffOn_smoothSection (u : κ.smoothSections) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (u.1 a) (𝒜.chartTarget a) := (isSmoothSection_and_eq_zero_off_chartTarget u).1.1 a

theorem contDiffAt_smoothSection (u : κ.smoothSections) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : ContDiffAt ℝ ∞ (u.1 a) x :=
  (contDiffOn_smoothSection u a).contDiffAt ((isOpen_chartTarget a).mem_nhds hx)

theorem isCompatible_inner (hκ : κ.IsOrthogonalCocycle) (u v : κ.smoothSections) : 𝒜.IsCompatible fun a x => ⟪u.1 a x, v.1 a x⟫ := by
  intro a b x hx
  simp only
  rw [(isSmoothSection_and_eq_zero_off_chartTarget u).1.2 a b x hx, (isSmoothSection_and_eq_zero_off_chartTarget v).1.2 a b x hx]
  let L : W →ₗᵢ[ℝ] W := { toLinearMap := (κ a b x : W →ₗ[ℝ] W), norm_map' := hκ.norm_apply_eq a b x hx }
  exact L.inner_map_map _ _

theorem continuousOn_inner_smoothSection (u v : κ.smoothSections) (a : Fin 𝒜.numCharts) :
    ContinuousOn (fun x => ⟪u.1 a x, v.1 a x⟫) (𝒜.chartTarget a) :=
  (contDiffOn_smoothSection u a).continuousOn.inner (contDiffOn_smoothSection v a).continuousOn

theorem compactShrinking_jetNormSq_nonneg (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun a _ => integral_nonneg fun x => zero_le_jetNormSq k (u a) x

theorem exists_compactShrinking_jetNormSq_le_mul [Fact ChartJetNormBound] (hκ : κ.IsOrthogonalCocycle) (K K' : CompactShrinking 𝒜) (k : ℕ) :
    ∃ D, 0 ≤ D ∧ ∀ u : κ.smoothSections, K'.jetNormSq k u.1 ≤ D * K.jetNormSq k u.1 := by
  choose C hC using fun a =>
    (Fact.out : ChartJetNormBound) X 𝒜 W κ hκ K a (K'.compactPiece a) k (K'.isCompact a) (K'.subset_chartTarget a)
  refine ⟨∑ a, |C a|, Finset.sum_nonneg fun a _ => abs_nonneg _, fun u => ?_⟩
  show ∑ a, integralJetNormSq (K'.compactPiece a) k (u.1 a) ≤ _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ =>
    ((hC a u).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (compactShrinking_jetNormSq_nonneg K k u.1))

theorem exists_symm_bilinear_eq_integral_inner [Fact IntegralOfCompatibleFamily] (hκ : κ.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜) :
    ∃ B : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] ℝ, (∀ u v, B u v = G.integral fun a x => ⟪u.1 a x, v.1 a x⟫) ∧
      ∀ u v, B u v = B v u := by
  have hI := (Fact.out : IntegralOfCompatibleFamily) X 𝒜 G
  obtain ⟨B, hB, hBs⟩ := exists_symm_bilinear_eq_integral G.frameVolumeMeasure (fun (u v : κ.smoothSections) p => 𝒜.globalize (fun a x => ⟪u.1 a x, v.1 a x⟫) p)
    (fun u v => (hI.2.1 _ (isCompatible_inner hκ u v) (fun a => continuousOn_inner_smoothSection u v a)).2.1)
    (fun u v => by funext p; simp only [FiniteAtlas.globalize]; exact real_inner_comm _ _)
    (fun u u' v => Eventually.of_forall fun p => by
      simp only [FiniteAtlas.globalize, Submodule.coe_add, Pi.add_apply, inner_add_left])
    (fun c u v => Eventually.of_forall fun p => by
      simp only [FiniteAtlas.globalize, Submodule.coe_smul, Pi.smul_apply, inner_smul_left, smul_eq_mul]; simp)
  exact ⟨B, fun u v => hB u v, hBs⟩

theorem exists_symm_bilinear_eq_setIntegral_jetInner (K0 : CompactShrinking 𝒜) (k : ℕ) (a : Fin 𝒜.numCharts) :
    ∃ B : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] ℝ, (∀ u v, B u v = ∫ x in K0.compactPiece a, jetInner k (u.1 a) (v.1 a) x) ∧
      ∀ u v, B u v = B v u := by
  have hm : MeasurableSet (K0.compactPiece a) := (K0.isCompact a).isClosed.measurableSet
  exact exists_symm_bilinear_eq_integral (volume.restrict (K0.compactPiece a)) (fun (u v : κ.smoothSections) x => jetInner k (u.1 a) (v.1 a) x)
    (fun u v => ((continuousOn_jetInner (isOpen_chartTarget a) (contDiffOn_smoothSection u a) (contDiffOn_smoothSection v a) k).mono (K0.subset_chartTarget a)).integrableOn_compact
      (K0.isCompact a))
    (fun u v => by funext x; exact jetInner_comm _ _ _ _)
    (fun u u' v => ae_restrict_of_forall_mem hm fun x hx => by
      show jetInner k (u.1 a + u'.1 a) (v.1 a) x = jetInner k (u.1 a) (v.1 a) x + jetInner k (u'.1 a) (v.1 a) x
      exact jetInner_add_left (contDiffAt_smoothSection u (K0.subset_chartTarget a hx)) (contDiffAt_smoothSection u' (K0.subset_chartTarget a hx)))
    (fun c u v => ae_restrict_of_forall_mem hm fun x hx => by
      show jetInner k (c • u.1 a) (v.1 a) x = c * jetInner k (u.1 a) (v.1 a) x
      exact jetInner_smul_left c (contDiffAt_smoothSection u (K0.subset_chartTarget a hx)))

theorem eq_zero_of_integral_inner_self_eq_zero [Fact IntegralOfCompatibleFamily] (hκ : κ.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜) (K0 : CompactShrinking 𝒜) (u : κ.smoothSections)
    (h : G.integral (fun a x => ⟪u.1 a x, u.1 a x⟫) = 0) : u = 0 := by
  obtain ⟨C0, _, hC0'⟩ := ((Fact.out : IntegralOfCompatibleFamily) X 𝒜 G).2.2.2 K0
  have h1 := (hC0' _ (isCompatible_inner hκ u u) (fun a => continuousOn_inner_smoothSection u u a)
    (fun a x _ => real_inner_self_nonneg)).2
  rw [h, mul_zero] at h1
  have hnn : ∀ a, 0 ≤ ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ := fun a =>
    integral_nonneg fun x => real_inner_self_nonneg
  have h0 : ∀ a, ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ = 0 := fun a =>
    le_antisymm ((Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)).trans h1) (hnn a)
  have hz : ∀ a, ∀ x ∈ interior (K0.compactPiece a), u.1 a x = 0 := by
    intro a
    have hint : IntegrableOn (fun x => ⟪u.1 a x, u.1 a x⟫) (K0.compactPiece a) :=
      ((continuousOn_inner_smoothSection u u a).mono (K0.subset_chartTarget a)).integrableOn_compact (K0.isCompact a)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => real_inner_self_nonneg) hint).1 (h0 a)
    have hae' : (fun x => ⟪u.1 a x, u.1 a x⟫) =ᵐ[volume.restrict (interior (K0.compactPiece a))] 0 :=
      ae_restrict_of_ae_restrict_of_subset interior_subset hae
    have heq := Measure.eqOn_open_of_ae_eq hae' isOpen_interior
      ((continuousOn_inner_smoothSection u u a).mono (interior_subset.trans (K0.subset_chartTarget a))) continuousOn_const
    intro x hx
    exact inner_self_eq_zero.1 (heq hx)
  apply Subtype.ext
  funext a x
  show u.1 a x = 0
  by_cases hx : x ∈ 𝒜.chartTarget a
  · obtain ⟨b, hb, hbK⟩ := K0.exists_mem_interior ((𝒜.chart a).symm x)
    have hov : x ∈ 𝒜.overlap a b := ⟨hx, hb⟩
    rw [(isSmoothSection_and_eq_zero_off_chartTarget u).1.2 a b x hov]
    have hψ : 𝒜.transition a b x = 𝒜.chart b ((𝒜.chart a).symm x) := rfl
    rw [hψ, hz b _ hbK, map_zero]
  · exact (isSmoothSection_and_eq_zero_off_chartTarget u).2 a x hx

end CoordinateScaleExistence
end MonopoleEquations
