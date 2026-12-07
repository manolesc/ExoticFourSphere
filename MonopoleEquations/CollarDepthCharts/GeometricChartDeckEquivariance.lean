import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.CollarDepthCharts.GeometricChartLocalDiffeomorphism
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartDeckSymmetry
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isDeckRelated_deckTranslation (K : BubblingData) (j k m : ℤ) (y : RealFourSpace) : IsDeckRelated K.gluing y (K.deckTranslation j k m y) :=
  ⟨j, k, m, by rw [BubblingData.deckTranslation, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_complexPairToRealFourSpace]; rfl⟩

theorem exists_eq_deckTranslation_of_isDeckRelated (K : BubblingData) {x x' : RealFourSpace} (h : IsDeckRelated K.gluing x x') : ∃ j k m : ℤ, x' = K.deckTranslation j k m x := by
  obtain ⟨j, k, m, h⟩ := h
  refine ⟨j, k, m, ?_⟩
  rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair x', h, BubblingData.deckTranslation, show (((realFourSpaceToComplexPair x).1 + (m : ℂ) * (2 * π * Complex.I), (realFourSpaceToComplexPair x).2 + K.gluing.torusLattice j k) :
    ℂ × ℂ) = realFourSpaceToComplexPair x + ((m : ℂ) * (2 * π * Complex.I), K.gluing.torusLattice j k) from rfl, complexPairToRealFourSpace_add, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem isDeckRelated_trans {g : GluingData} {x y z : RealFourSpace} (h1 : IsDeckRelated g x y) (h2 : IsDeckRelated g y z) : IsDeckRelated g x z := by
  obtain ⟨j, k, m, h1⟩ := h1
  obtain ⟨j', k', m', h2⟩ := h2
  refine ⟨j + j', k + k', m + m', ?_⟩
  rw [h2, h1]; simp only [Prod.mk.injEq, GluingData.torusLattice]; constructor <;> push_cast <;> ring

theorem isDeckRelated_symm {g : GluingData} {x y : RealFourSpace} (h : IsDeckRelated g x y) : IsDeckRelated g y x := by
  obtain ⟨j, k, m, h⟩ := h
  refine ⟨-j, -k, -m, ?_⟩
  rw [h]; apply Prod.ext <;> dsimp only <;> (try simp only [GluingData.torusLattice]) <;> push_cast <;> ring

theorem isDeckOrFoldRelated_trans_isDeckRelated {g : GluingData} {x y z : RealFourSpace} (h1 : IsDeckOrFoldRelated g x y) (h2 : IsDeckRelated g y z) : IsDeckOrFoldRelated g x z := by
  rcases h1 with h | ⟨w, hw, h⟩
  · exact Or.inl (isDeckRelated_trans h h2)
  · exact Or.inr ⟨w, hw, isDeckRelated_trans h h2⟩

theorem apply_zero_eq_of_isDeckRelated {g : GluingData} {x y : RealFourSpace} (h : IsDeckRelated g x y) : y 0 = x 0 := by
  obtain ⟨j, k, m, h⟩ := h
  have := congrArg (fun p : ℂ × ℂ => p.1.re) h
  simpa [realFourSpaceToComplexPair] using this

theorem exists_secondComplexCoord_eq_add_torusLattice {g : GluingData} {x y : RealFourSpace} (h : IsDeckRelated g x y) : ∃ j k : ℤ, secondComplexCoordinate y = secondComplexCoordinate x + g.torusLattice j k := by
  obtain ⟨j, k, m, h⟩ := h
  exact ⟨j, k, congrArg Prod.snd h⟩

theorem height_deckTranslation (K : BubblingData) (j k m : ℤ) (w : RealFourSpace) : BubblingData.height (K.deckTranslation j k m w) = BubblingData.height w := by
  simp [BubblingData.height, BubblingData.deckTranslation, complexPairToRealFourSpace]

theorem carriesFrameFunctionAtPoint_pullbackFrame {E E1 E2 : Frame} {f f1 f2 : RealFourSpace → ℝ} {Θ φ ψ : RealFourSpace → RealFourSpace} {y : RealFourSpace} {sg : ℝ}
    (hc : frameChangeDerivative (pullbackFrame E Θ) (pullbackFrame E Θ) φ y = frameChangeDerivative E1 E2 ψ (Θ y)) (h1 : f y = f1 (Θ y))
    (h2 : f (φ y) = f2 (ψ (Θ y))) (h : CarriesFrameFunctionAtPoint E1 E2 f1 f2 ψ sg (Θ y)) :
    CarriesFrameFunctionAtPoint (pullbackFrame E Θ) (pullbackFrame E Θ) f f φ sg y := by
  unfold CarriesFrameFunctionAtPoint at h ⊢; rw [hc, h1, h2]; exact h

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hk : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth) (hT : DepthMapProperties a)
include ok hS hk

theorem geometricChart_deckTranslation (s : ℝ) (j k m : ℤ) {y : RealFourSpace} (hy : y ∈ chartCuspComplement a.constantData.gluing) :
    a.pathGeometricChart s (a.constantData.deckTranslation j k m y) = a.constantData.deckTranslation j k m (a.pathGeometricChart s y) := by
  rw [(geometricChart_preserves_coord_and_orientation ok hS hk (s := s) hy).2.2.2 _ (isDeckRelated_deckTranslation a.constantData j k m y)]
  simp only [BubblingData.deckTranslation]; abel

theorem isOpen_chartCuspComplement : IsOpen (chartCuspComplement a.constantData.gluing) := (ok.depth_estimate a.stepFunctions a.constantData.kappa hk (kappa_le_one_div_ten_pow_six ok)).1

theorem deckTranslation_mem_chartCuspComplement (j k m : ℤ) {y : RealFourSpace} (hy : y ∈ chartCuspComplement a.constantData.gluing) : a.constantData.deckTranslation j k m y ∈ chartCuspComplement a.constantData.gluing :=
  (ok.relative_estimate.2.1 y hy _ (Or.inl (isDeckRelated_deckTranslation a.constantData j k m y))).1

include hT
theorem carriesFrameFunctionAt_deckTranslation (s : ℝ) (j k m : ℤ) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) :
    CarriesFrameFunctionAt (a.pulledBackFrame s) (a.pulledBackFrame s) (a.pulledBackLogVolumeRatio s) (a.pulledBackLogVolumeRatio s) (a.constantData.deckTranslation j k m) 1 x := by
  have htr : ContDiff ℝ ∞ (a.constantData.deckTranslation j k m) := contDiff_id.add contDiff_const
  refine ⟨Eventually.of_forall fun y => htr.contDiffAt, ?_⟩
  filter_upwards [(isOpen_domainAwayFromTube ok).mem_nhds hx] with y hy
  have hyZ := domainAwayFromTube_subset_chartCuspComplement ok hy
  have hUG : a.pathGeometricChart s y ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) := ((hT s).1 y hy).1
  obtain ⟨hUG', hCP⟩ := ok.geometricChartProperties.translate_mem_domain (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y))) j k m (a.pathGeometricChart s y) hUG
  have hc : (a.pathGeometricChart s ∘ a.constantData.deckTranslation j k m) =ᶠ[𝓝 y] (a.constantData.deckTranslation j k m ∘ a.pathGeometricChart s) := by
    filter_upwards [(isOpen_chartCuspComplement ok hS hk).mem_nhds hyZ] with y' hy'
    exact geometricChart_deckTranslation ok hS hk s j k m hy'
  have hpt := geometricChart_deckTranslation ok hS hk s j k m hyZ
  have hE' : (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s (a.constantData.deckTranslation j k m y))).IsInvertible := by
    rw [hpt]; exact (ok.geometricChartProperties.frame_isSmoothNear _ _ _ hUG').2.2
  have hchg := frameChangeDerivative_pullbackFrame (E := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (differentiableAt_geometricChart ok hS hk s hyZ) (differentiableAt_geometricChart ok hS hk s (deckTranslation_mem_chartCuspComplement ok hS hk j k m hyZ))
    (htr.differentiable (by simp) y) (htr.differentiable (by simp) _) hc (isInvertible_fderiv_geometricChart ok hS hk s hyZ)
    (isInvertible_fderiv_geometricChart ok hS hk s (deckTranslation_mem_chartCuspComplement ok hS hk j k m hyZ)) hE'
  rw [frameChangeDerivative_congr (E := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (E' := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (F := a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y))))
    (F' := a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y)))) rfl (by simp only [BubblingData.frameOfSchedule, height_deckTranslation])] at hchg
  have h1 : a.pulledBackLogVolumeRatio s y = a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y))) (a.pathGeometricChart s y) := rfl
  have h2 : a.pulledBackLogVolumeRatio s (a.constantData.deckTranslation j k m y) =
      a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y))) (a.constantData.deckTranslation j k m (a.pathGeometricChart s y)) := by
    show a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s (a.constantData.deckTranslation j k m y)))) (a.pathGeometricChart s (a.constantData.deckTranslation j k m y)) = _
    rw [hpt, height_deckTranslation]
  have : CarriesFrameFunctionAtPoint (pullbackFrame (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s)) (pullbackFrame (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s))
      (a.pulledBackLogVolumeRatio s) (a.pulledBackLogVolumeRatio s) (a.constantData.deckTranslation j k m) 1 y := carriesFrameFunctionAtPoint_pullbackFrame hchg h1 h2 hCP
  exact this

end
end MonopoleEquations.FoldChartDeckSymmetry
