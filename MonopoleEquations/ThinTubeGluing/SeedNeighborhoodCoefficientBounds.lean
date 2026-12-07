import MonopoleEquations.ThinTubeGluing.LinearizedGaugeCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LinearizedGaugeCoefficients
variable (y : Fin 4 → ℝ) (Xi : RealFourSpace × MatterSpace → MatterSpace →L[ℝ] GaugeAlgebra)

def seedNeighborhood (δ₁ : ℝ) : Set (RealFourSpace × FieldSpace) := {q | planeComplexCoord q.1 ≠ 0 ∧ ‖q.2.snd - rotatingSeedOfType y q.1‖ < δ₁}
def compactSeedNeighborhood (δ₁ a r₁ r₂ M : ℝ) : Set (RealFourSpace × FieldSpace) :=
  (annularBox a r₁ r₂ ×ˢ closedBall (0 : FieldSpace) M) ∩ (fun q : RealFourSpace × FieldSpace => ‖q.2.snd - rotatingSeedOfType y q.1‖) ⁻¹' Iic (δ₁ / 2)

theorem continuousOn_norm_sub_rotatingSeed [Fact CoverCoordinateDeckProperties] (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}) :
    ContinuousOn (fun q : RealFourSpace × FieldSpace => ‖q.2.snd - rotatingSeedOfType y q.1‖) {q | planeComplexCoord q.1 ≠ 0} := by
  have h1 : ContinuousOn (fun q : RealFourSpace × FieldSpace => rotatingSeedOfType y q.1) {q | planeComplexCoord q.1 ≠ 0} :=
    hsd.continuousOn.comp continuous_fst.continuousOn fun q hq => hq
  have h2 : Continuous fun q : RealFourSpace × FieldSpace => q.2.snd := matterProjection.continuous.comp continuous_snd
  exact (h2.continuousOn.sub h1).norm

theorem isOpen_seedNeighborhood [Fact CoverCoordinateDeckProperties] (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}) (δ₁ : ℝ) :
    IsOpen (seedNeighborhood y δ₁) := by
  have hpz : Continuous planeComplexCoord := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.1.continuous
  have hs : IsOpen {q : RealFourSpace × FieldSpace | planeComplexCoord q.1 ≠ 0} :=
    isOpen_ne_fun (hpz.comp continuous_fst) continuous_const
  exact (continuousOn_norm_sub_rotatingSeed y hsd).isOpen_inter_preimage hs isOpen_Iio

theorem isCompact_compactSeedNeighborhood [Fact CoverCoordinateDeckProperties] (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}) {δ₁ a r₁ r₂ M : ℝ}
    (hr : 0 < r₁) : IsCompact (compactSeedNeighborhood y δ₁ a r₁ r₂ M) := by
  have hb : IsCompact (annularBox a r₁ r₂) :=
    ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.1 a r₁ r₂).1
  have hS0 : IsCompact (annularBox a r₁ r₂ ×ˢ closedBall (0 : FieldSpace) M) := hb.prod (isCompact_closedBall 0 M)
  have hsub : annularBox a r₁ r₂ ×ˢ closedBall (0 : FieldSpace) M ⊆ {q : RealFourSpace × FieldSpace | planeComplexCoord q.1 ≠ 0} :=
    fun q hq => complexCoord_ne_zero_of_le hr hq.1.2.2.1
  have hcl : IsClosed (compactSeedNeighborhood y δ₁ a r₁ r₂ M) :=
    ((continuousOn_norm_sub_rotatingSeed y hsd).mono hsub).preimage_isClosed_of_isClosed hS0.isClosed isClosed_Iic
  exact hS0.of_isClosed_subset hcl inter_subset_left

theorem compactSeedNeighborhood_subset_seedNeighborhood [Fact CoverCoordinateDeckProperties] {δ₁ a r₁ r₂ M : ℝ} (hδ₁ : 0 < δ₁) (hr : 0 < r₁) :
    compactSeedNeighborhood y δ₁ a r₁ r₂ M ⊆ seedNeighborhood y δ₁ := fun q hq =>
  ⟨complexCoord_ne_zero_of_le hr hq.1.1.2.2.1, lt_of_le_of_lt (show ‖q.2.snd - rotatingSeedOfType y q.1‖ ≤ δ₁ / 2 from hq.2) (by linarith)⟩

theorem contDiffOn_infinitesimalGaugeOfSeedDeviation [Fact CoverCoordinateDeckProperties] (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}) {δ₁ : ℝ}
    (hXi : ContDiffOn ℝ ∞ Xi ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) : ContDiffOn ℝ ∞ (infinitesimalGaugeOfSeedDeviation y Xi) (seedNeighborhood y δ₁) := by
  have hg : ContDiffOn ℝ ∞ (fun q : RealFourSpace × FieldSpace => (q.1, q.2.snd - rotatingSeedOfType y q.1)) (seedNeighborhood y δ₁) := by
    refine contDiff_fst.contDiffOn.prodMk ?_
    exact (matterProjection.contDiff.comp contDiff_snd).contDiffOn.sub
      (hsd.comp contDiff_fst.contDiffOn fun q hq => hq.1)
  exact hXi.comp hg fun q hq => ⟨hq.1, mem_ball_zero_iff.2 hq.2⟩

theorem uniformContDiffBound_coefficients [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CoverCoordinateDeckProperties] {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hXi : ContDiffOn ℝ ∞ Xi ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) {R a M : ℝ} (hR : 0 < R + 2)
    {ι : Type} (l : Filter ι) (c : ι → RealFourSpace → FieldSpace) (e : ι → Frame)
    (hc : ∀ n, ContDiffOn ℝ ∞ (c n) (farAnnulus R)) (he : ∀ n, ContDiffOn ℝ ∞ (e n) (farAnnulus R))
    (hw : ∀ n, ∀ x ∈ farAnnulus R, ‖(c n x).snd - rotatingSeedOfType y x‖ ≤ δ₁ / 2) :
    UniformContDiffBound l (fun n => boundedJetSlab R a M (c n) (e n)) 9 (fun n => infinitesimalGaugeAlongField y Xi (c n)) ∧
    UniformContDiffBound l (fun n => boundedJetSlab R a M (c n) (e n)) 8 (fun n => firstOrderCoefficient y Xi (c n) (e n)) ∧
    UniformContDiffBound l (fun n => boundedJetSlab R a M (c n) (e n)) 8 (fun n => zerothOrderCoefficient y Xi (c n) (e n)) := by
  set V : ι → Set RealFourSpace := fun n => boundedJetSlab R a M (c n) (e n) with hVdef
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_boundedJetSlab (hc n) (he n)
  have hVo' : ∀ᶠ n in l, IsOpen (V n) := Eventually.of_forall hVo
  have hcU : UniformContDiffBound l V 9 c := ⟨M, Eventually.of_forall fun n =>
    ⟨hVo n, (hc n).mono boundedJetSlab_subset_farAnnulus, fun j hj x hx => (norm_iteratedFDeriv_le_of_mem_boundedJetSlab hx hj).1⟩⟩
  have heU : UniformContDiffBound l V 9 e := ⟨M, Eventually.of_forall fun n =>
    ⟨hVo n, (he n).mono boundedJetSlab_subset_farAnnulus, fun j hj x hx => (norm_iteratedFDeriv_le_of_mem_boundedJetSlab hx hj).2⟩⟩
  have hbox : IsCompact (annularBox a (R + 2) (R + 6)) :=
    ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.1 a (R + 2) (R + 6)).1
  have hid : UniformContDiffBound l V 9 (fun _ (x : RealFourSpace) => x) :=
    uniformContDiffBound_const univ (annularBox a (R + 2) (R + 6)) (fun x : RealFourSpace => x) isOpen_univ hbox (subset_univ _)
      contDiffOn_id (Eventually.of_forall fun n => ⟨hVo n, boundedJetSlab_subset_annularBox⟩)
  have hX : UniformContDiffBound l V 9 (fun n => infinitesimalGaugeAlongField y Xi (c n)) := by
    refine uniformContDiffBound_comp (seedNeighborhood y δ₁) (compactSeedNeighborhood y δ₁ a (R + 2) (R + 6) M) (infinitesimalGaugeOfSeedDeviation y Xi) (isOpen_seedNeighborhood y hsd δ₁)
      (isCompact_compactSeedNeighborhood y hsd hR) (compactSeedNeighborhood_subset_seedNeighborhood y hδ₁ hR) (contDiffOn_infinitesimalGaugeOfSeedDeviation y Xi hsd hXi) (uniformContDiffBound_prodMk hid hcU)
      (Eventually.of_forall fun n x hx => ?_)
    refine ⟨⟨boundedJetSlab_subset_annularBox hx, mem_closedBall_zero_iff.2 ?_⟩, hw n x (boundedJetSlab_subset_farAnnulus hx)⟩
    have := (norm_iteratedFDeriv_le_of_mem_boundedJetSlab hx (j := 0) (by omega)).1
    rwa [norm_iteratedFDeriv_zero] at this
  have hX8 : UniformContDiffBound l V 8 (fun n => infinitesimalGaugeAlongField y Xi (c n)) := uniformContDiffBound_mono hX (by omega)
  have hdX : UniformContDiffBound l V 8 (fun n => fderiv ℝ (infinitesimalGaugeAlongField y Xi (c n))) := uniformContDiffBound_fderiv hX
  have hc8 : UniformContDiffBound l V 8 c := uniformContDiffBound_mono hcU (by omega)
  have he8 : UniformContDiffBound l V 8 e := uniformContDiffBound_mono heU (by omega)
  have hvec : ∀ i : Fin 4, UniformContDiffBound l V 8 (fun n x => (e n).basisVector i x) := fun i =>
    uniformContDiffBound_clm_apply (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))) he8
  have hXs : UniformContDiffBound l V 8 (fun n x => (infinitesimalGaugeAlongField y Xi (c n) x).comp matterProjection) :=
    uniformContDiffBound_clm_apply ((ContinuousLinearMap.compL ℝ FieldSpace MatterSpace GaugeAlgebra).flip matterProjection) hX8
  refine ⟨hX, ?_, ?_⟩
  · have ht : ∀ i : Fin 4, UniformContDiffBound l V 8 (fun n x => (infinitesimalGaugeAlongField y Xi (c n) x).comp (matterDerivApply ((e n).basisVector i x))) := fun i =>
      uniformContDiffBound_bilinear (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] FieldSpace) MatterSpace GaugeAlgebra) hX8 (uniformContDiffBound_clm_apply matterDerivApply (hvec i))
    have hs := uniformContDiffBound_sum Finset.univ hVo' fun i _ =>
      uniformContDiffBound_clm_apply (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] FieldSpace) GaugeAlgebra (CotangentTensor GaugeAlgebra) (componentInclusion i)) (ht i)
    refine uniformContDiffBound_congr (uniformContDiffBound_clm_apply (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] FieldSpace) (CotangentTensor GaugeAlgebra) FieldSpace connectionInclusion) hs)
      (Eventually.of_forall fun n x _ => ?_)
    simp only [firstOrderCoefficient, piLpCLM_eq_sum_comp]
    rfl
  · have hid' : UniformContDiffBound l V 8 (fun _ (_ : RealFourSpace) => ContinuousLinearMap.id ℝ FieldSpace) :=
      uniformContDiffBound_const univ (annularBox a (R + 2) (R + 6)) (fun _ : RealFourSpace => ContinuousLinearMap.id ℝ FieldSpace) isOpen_univ
        hbox (subset_univ _) contDiffOn_const (Eventually.of_forall fun n => ⟨hVo n, boundedJetSlab_subset_annularBox⟩)
    have hT1 : ∀ i : Fin 4, UniformContDiffBound l V 8 (fun n x => (fderiv ℝ (infinitesimalGaugeAlongField y Xi (c n)) x ((e n).basisVector i x)).comp matterProjection) :=
      fun i => uniformContDiffBound_clm_apply ((ContinuousLinearMap.compL ℝ FieldSpace MatterSpace GaugeAlgebra).flip matterProjection)
        (uniformContDiffBound_bilinear (ContinuousLinearMap.apply ℝ (MatterSpace →L[ℝ] GaugeAlgebra)) (hvec i) hdX)
    have hT2 : ∀ i : Fin 4, UniformContDiffBound l V 8
        (fun n x => (InfinitesimalGaugeAlgebra.bracket ((c n x).fst i)).comp ((infinitesimalGaugeAlongField y Xi (c n) x).comp matterProjection)) := fun i =>
      uniformContDiffBound_bilinear (ContinuousLinearMap.compL ℝ FieldSpace GaugeAlgebra GaugeAlgebra)
        (uniformContDiffBound_clm_apply ((InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).comp ((piLpProj GaugeAlgebra i).comp connectionProjection)) hc8) hXs
    have hT3 : UniformContDiffBound l V 8 (fun n x => (-matterInclusion).comp ((infinitesimalRepresentation.flip (c n x).snd).comp ((infinitesimalGaugeAlongField y Xi (c n) x).comp matterProjection))) :=
      uniformContDiffBound_clm_apply (ContinuousLinearMap.compL ℝ FieldSpace MatterSpace FieldSpace (-matterInclusion))
        (uniformContDiffBound_bilinear (ContinuousLinearMap.compL ℝ FieldSpace GaugeAlgebra MatterSpace) (uniformContDiffBound_clm_apply (infinitesimalRepresentation.flip.comp matterProjection) hc8) hXs)
    have hs := uniformContDiffBound_sum Finset.univ hVo' fun i _ =>
      uniformContDiffBound_clm_apply (ContinuousLinearMap.compL ℝ FieldSpace GaugeAlgebra (CotangentTensor GaugeAlgebra) (componentInclusion i)) (uniformContDiffBound_add (hT1 i) (hT2 i))
    refine uniformContDiffBound_congr (uniformContDiffBound_add (uniformContDiffBound_add hid' (uniformContDiffBound_clm_apply (ContinuousLinearMap.compL ℝ FieldSpace (CotangentTensor GaugeAlgebra) FieldSpace connectionInclusion) hs))
      hT3) (Eventually.of_forall fun n x _ => ?_)
    simp only [zerothOrderCoefficient, piLpCLM_eq_sum_comp]
    rfl

end LinearizedGaugeCoefficients
end MonopoleEquations
