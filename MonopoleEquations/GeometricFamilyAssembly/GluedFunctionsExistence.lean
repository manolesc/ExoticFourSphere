import MonopoleEquations.GeometricFamilyAssembly.CentralRegionChartLinking
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace CentralChartLinking
open BubbleGluing

theorem contDiff_det : ContDiff ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have : (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) = fun M => ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (EuclideanSpace.proj (σ i) ∘L
        ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) M := by
    funext M
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [this]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ContinuousLinearMap.contDiff _)

theorem det_ne_zero_of_isInvertible {M : RealFourSpace →L[ℝ] RealFourSpace} (h : M.IsInvertible) : M.det ≠ 0 := by
  obtain ⟨A, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

lemma contDiff_evenCoordsToComplex : ContDiff ℝ ∞ TubeModelGeometry.evenCoordsToComplex := by
  let L : RealFourSpace →L[ℝ] ℂ := (EuclideanSpace.proj 0).smulRight (1 : ℂ) + (EuclideanSpace.proj 2).smulRight Complex.I
  have : TubeModelGeometry.evenCoordsToComplex = L := by
    funext y; apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, L]
  rw [this]; exact L.contDiff

lemma contDiffOn_potentialFunction_of_isSmoothOn {u : RealFourSpace → ℝ} {U : Set RealFourSpace} (hS : (potentialFrame u).IsSmoothOn U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (potentialLogVolume u) U := by
  intro x hx
  have hn : U ∈ 𝓝 x := hS.isOpen.mem_nhds hx
  have hd : (potentialFrame u x).det ≠ 0 := det_ne_zero_of_isInvertible (hS.isInvertible x hx)
  have h1 : ContDiffAt ℝ ∞ (fun y => |(potentialFrame u y).det|⁻¹) x := by
    have h0 : ContDiffAt ℝ ∞ (fun y => (potentialFrame u y).det) x :=
      contDiff_det.contDiffAt.comp x (hS.contDiffOn.contDiffAt hn)
    have habs : ContDiffAt ℝ ∞ (fun t : ℝ => |t|⁻¹) ((potentialFrame u x).det) :=
      (contDiffAt_abs (n := ⊤) hd).inv (abs_ne_zero.2 hd)
    exact ContDiffAt.comp (g := fun t : ℝ => |t|⁻¹) (f := fun y => (potentialFrame u y).det) x habs h0
  have hlog : ContDiffAt ℝ ∞ Real.log (|(potentialFrame u x).det|⁻¹) :=
    Real.contDiffAt_log.2 (inv_ne_zero (abs_ne_zero.2 hd))
  have h2 : ContDiffAt ℝ ∞ (fun y => Real.log (|(potentialFrame u y).det|⁻¹)) x :=
    ContDiffAt.comp (g := Real.log) (f := fun y => |(potentialFrame u y).det|⁻¹) x hlog h1
  exact (h2.sub (hu.contDiffAt hn)).contDiffWithinAt

variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η)

lemma chartsLinkedOnOverlap_symm [Fact LinkedWithEqualValuesIsEquivalence] (hUM : ModelFrameRegionProperties c 𝔞.gluingData) {i j : BubbleGluing.ChartKind} (h : 𝔞.ChartsLinkedOnOverlap i j) : 𝔞.ChartsLinkedOnOverlap j i :=
  fun u hu v hv e => (((Fact.out : LinkedWithEqualValuesIsEquivalence) c C₁ C₀ C R η 𝔞 hUM i v hv).2 j u hu (h v hv u hu e.symm)).1

lemma chartsLinkedOnOverlap_of_modelFrameRegionProperties [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkedWithEqualValuesIsEquivalence] [Fact PieceChartsLinked] [Fact ExpChartLinked] [Fact FillingChartLinked] [Fact FrameCarryingLaws]
    [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.FillingChartIsometricToAdaptedChart] [Fact TubeModelGeometry.CutoffCoordinateBounds] (hUM : ModelFrameRegionProperties c 𝔞.gluingData) (i j : BubbleGluing.ChartKind) :
    𝔞.ChartsLinkedOnOverlap i j := by
  have hMK := (Fact.out : PieceChartsLinked) c C₁ C₀ C R η 𝔞 hUM
  have hA := (Fact.out : ExpChartLinked) c C₁ C₀ C R η 𝔞 hUM
  have hP := (Fact.out : FillingChartLinked) c C₁ C₀ C R η 𝔞 hUM
  have hC := centralRegionChartLinked c C₁ C₀ C R η 𝔞 hUM
  have sy := fun {i j : BubbleGluing.ChartKind} (h : 𝔞.ChartsLinkedOnOverlap i j) => chartsLinkedOnOverlap_symm 𝔞 hUM h
  cases i <;> cases j <;>
    first
    | exact hMK _ _ (.inl rfl) (.inl rfl)
    | exact hMK _ _ (.inl rfl) (.inr (.inl rfl))
    | exact hMK _ _ (.inl rfl) (.inr (.inr rfl))
    | exact hMK _ _ (.inr (.inl rfl)) (.inl rfl)
    | exact hMK _ _ (.inr (.inl rfl)) (.inr (.inl rfl))
    | exact hMK _ _ (.inr (.inl rfl)) (.inr (.inr rfl))
    | exact hMK _ _ (.inr (.inr rfl)) (.inl rfl)
    | exact hMK _ _ (.inr (.inr rfl)) (.inr (.inl rfl))
    | exact hMK _ _ (.inr (.inr rfl)) (.inr (.inr rfl))
    | exact hA.1 | exact hA.2.1 | exact hA.2.2.1 | exact hA.2.2.2
    | exact hP.1 | exact hP.2.1 | exact hP.2.2.1 | exact hP.2.2.2.1 | exact hP.2.2.2.2
    | exact hC _
    | exact sy hA.2.1 | exact sy hA.2.2.1 | exact sy hA.2.2.2
    | exact sy hP.2.1 | exact sy hP.2.2.1 | exact sy hP.2.2.2.1 | exact sy hP.2.2.2.2
    | exact sy (hC _)

lemma chartDomain_middle_subset_preimage_regular [Fact ParameterBoundsHold] : 𝔞.chartDomain .centralPiece ⊆ realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c 𝔞.gluingData.depth) := by
  intro x hx
  obtain ⟨hMt, ⟨h13, h23⟩, -⟩ := hx
  have hL : 0 ≤ 𝔞.gluingData.depth := by have := ((Fact.out : ParameterBoundsHold) 𝔞.gluingData 𝔞.isAdmissible).depth_ge; linarith
  exact 𝔞.gluedFrameData.mem_potentialDomain_of_isShallow _ hMt ⟨by linarith, by linarith⟩

lemma contDiff_cutoff_and_radialCutoff [Fact TubeModelGeometry.CutoffCoordinateBounds] : ContDiff ℝ ∞ TubeModelGeometry.outerCutoff ∧ ContDiff ℝ ∞ TubeModelGeometry.innerCutoff := by
  obtain ⟨K, hr, hz, -⟩ := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds).1
  exact ⟨hz.1, hr.1⟩

lemma contDiffOn_uncurry_chartFunction [Fact ParameterBoundsHold] (hK : ContDiffOn ℝ ∞ (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair) (realFourSpaceToComplexPair ⁻¹' 𝔞.gluingData.endDomain)) (i : BubbleGluing.ChartKind) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝔞.chartPotential z.1 i z.2) (univ ×ˢ 𝔞.chartDomain i) := by
  have hpot := contDiffOn_potentialFunction_of_isSmoothOn 𝔞.gluedFrameData.cellPotential_compatible.1 hK
  cases i with
  | centralPiece =>
    exact (𝔞.gluedFrameData.smoothOn_potentialDomain.2.mono (chartDomain_middle_subset_preimage_regular 𝔞)).comp contDiff_snd.contDiffOn (fun z hz => hz.2)
  | firstSidePiece => exact hpot.comp contDiff_snd.contDiffOn (fun z hz => hz.2)
  | secondSidePiece => exact hpot.comp contDiff_snd.contDiffOn (fun z hz => hz.2)
  | expChart => exact 𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.1
  | filling => exact (𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.2.1.comp contDiff_fst).contDiffOn
  | centralRegion => exact (𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.2.1.comp contDiff_fst).contDiffOn

lemma contDiffOn_uncurry_chartWeight (i : BubbleGluing.ChartKind) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝔞.chartLevel z.1 i z.2) (univ ×ˢ 𝔞.chartDomain i) := by
  cases i with
  | centralPiece => exact (𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.1.comp contDiff_fst).contDiffOn
  | firstSidePiece => exact (𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.1.comp contDiff_fst).contDiffOn
  | secondSidePiece => exact (𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.1.comp contDiff_fst).contDiffOn
  | expChart => exact 𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.1
  | filling => exact contDiffOn_const
  | centralRegion => exact contDiffOn_const

lemma contDiffOn_chartCutoff [Fact TubeModelGeometry.CutoffCoordinateBounds] (s : ℝ) (i : BubbleGluing.ChartKind) : ContDiffOn ℝ ∞ (𝔞.chartCutoff s i) (𝔞.chartDomain i) := by
  cases i with
  | centralPiece => exact contDiffOn_const
  | firstSidePiece => exact contDiffOn_const
  | secondSidePiece => exact contDiffOn_const
  | expChart => exact 𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.1 s
  | filling => exact (contDiff_cutoff_and_radialCutoff.1.comp contDiff_evenCoordsToComplex).contDiffOn
  | centralRegion => exact contDiffOn_const

lemma contDiffOn_chartRadialCutoff [Fact TubeModelGeometry.CutoffCoordinateBounds] (i : BubbleGluing.ChartKind) : ContDiffOn ℝ ∞ (AssemblyData.chartWeight i) (𝔞.chartDomain i) := by
  cases i with
  | centralPiece => exact contDiffOn_const
  | firstSidePiece => exact contDiffOn_const
  | secondSidePiece => exact contDiffOn_const
  | expChart => exact contDiffOn_const
  | filling => exact (contDiff_cutoff_and_radialCutoff.2.comp contDiff_evenCoordsToComplex).contDiffOn
  | centralRegion => exact contDiffOn_const

end CentralChartLinking

open BubbleGluing in
theorem gluedFunctionsExist [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkedWithEqualValuesIsEquivalence] [Fact PieceChartsLinked] [Fact ExpChartLinked] [Fact FillingChartLinked] [Fact FrameCarryingLaws]
    [Fact ExistsGluedFunction] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.FillingChartIsometricToAdaptedChart] [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact ParameterBoundsHold] : GluedFunctionsExist := by
  intro c C₁ C₀ C R η 𝔞 hUM hK F hF
  obtain ⟨hU, hπ, he⟩ := hF
  have hL := CentralChartLinking.chartsLinkedOnOverlap_of_modelFrameRegionProperties 𝔞 hUM
  have hfun : ∀ g : ChartKind → RealFourSpace → ℝ, (∀ i u j v, 𝔞.LinkedWithEqualValues i u j v → g i u = g j v) → F.AgreesOnOverlaps g := by
    intro g hg i j u hu v hv h
    rw [hU] at hu hv; rw [hπ] at h
    exact hg i u j v (hL i j u hu v hv h)
  refine ⟨?_, ?_⟩
  · intro i j u hu v hv h
    refine ⟨hu, hv, ?_⟩
    rw [hU] at hu hv; rw [hπ] at h ⊢; rw [he]
    exact (hL i j u hu v hv h).1
  obtain ⟨f, hf1, -, hf3⟩ := (‹Fact ExistsGluedFunction›).out F (fun s => 𝔞.chartPotential s) (fun s => hfun _ fun i u j v h => (h.2.2 s).1)
  obtain ⟨τ, hτ1, -, hτ3⟩ := (‹Fact ExistsGluedFunction›).out F (fun s => 𝔞.chartLevel s) (fun s => hfun _ fun i u j v h => (h.2.2 s).2.1)
  obtain ⟨ζ, hζ1, hζ2, -⟩ := (‹Fact ExistsGluedFunction›).out F (fun s => 𝔞.chartCutoff s) (fun s => hfun _ fun i u j v h => (h.2.2 s).2.2)
  obtain ⟨ρ, hρ1, hρ2, -⟩ := (‹Fact ExistsGluedFunction›).out F (fun _ => AssemblyData.chartWeight) (fun _ => hfun _ fun i u j v h => h.2.1)
  refine ⟨f, τ, ζ, ρ 0, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i u hu
    have hu' : u ∈ F.domain i := hU ▸ hu
    have e : F.«parametrization» i u = 𝔞.chartMap i u := by rw [hπ]
    refine ⟨by rw [← e]; exact hρ1 0 i u hu', fun s => ⟨?_, ?_, ?_⟩⟩
    · rw [← e]; exact hf1 s i u hu'
    · rw [← e]; exact hτ1 s i u hu'
    · rw [← e]; exact hζ1 s i u hu'
  · exact hf3 (fun i => by rw [hU]; exact CentralChartLinking.contDiffOn_uncurry_chartFunction 𝔞 hK i)
  · exact hτ3 (fun i => by rw [hU]; exact CentralChartLinking.contDiffOn_uncurry_chartWeight 𝔞 i)
  · intro s; exact hζ2 s (fun i => by rw [hU]; exact CentralChartLinking.contDiffOn_chartCutoff 𝔞 s i)
  · exact hρ2 0 (fun i => by rw [hU]; exact CentralChartLinking.contDiffOn_chartRadialCutoff 𝔞 i)

open BubbleGluing in
instance instFactGluedFunctionsExist
    [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkedWithEqualValuesIsEquivalence] [Fact PieceChartsLinked] [Fact ExpChartLinked] [Fact FillingChartLinked] [Fact FrameCarryingLaws]
    [Fact ExistsGluedFunction] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.FillingChartIsometricToAdaptedChart] [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact ParameterBoundsHold] : Fact GluedFunctionsExist :=
  ⟨gluedFunctionsExist⟩

end MonopoleEquations
