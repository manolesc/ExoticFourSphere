import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.ExponentialDecay.IteratedFDerivBoundedOn
import MonopoleEquations.ExponentialDecay.PotentialSpinorFieldDerivatives
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.PotentialSpinorCoordinates
open PlanarFieldEquations

theorem norm_orthogonalSum_le {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (u : OrthogonalSum W W') : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 u
  nlinarith [norm_nonneg u, norm_nonneg u.fst, norm_nonneg u.snd]

theorem norm_mkPotentialSpinor_le (x y : GaugeAlgebra) (v : MatterSpace) : ‖mkPotentialSpinor x y v‖ ≤ ‖x‖ + ‖y‖ + ‖v‖ := by
  refine (norm_orthogonalSum_le _).trans ?_
  have := norm_orthogonalSum_le (W := GaugeAlgebra) (W' := GaugeAlgebra) (WithLp.toLp 2 (x, y))
  simp only [mkPotentialSpinor_snd] at *
  have e1 : (mkPotentialSpinor x y v).fst = WithLp.toLp 2 (x, y) := rfl
  have e2 : ‖(WithLp.toLp 2 (x, y) : OrthogonalSum GaugeAlgebra GaugeAlgebra).fst‖ = ‖x‖ := rfl
  have e3 : ‖(WithLp.toLp 2 (x, y) : OrthogonalSum GaugeAlgebra GaugeAlgebra).snd‖ = ‖y‖ := rfl
  rw [e1]; linarith

theorem radialIntegral_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {z₀ z : ℂ} {r : ℝ} {F F' : ℂ → A}
    (h : ∀ x ∈ ball z₀ r, F x = F' x) (hz : z ∈ ball z₀ r) : radialIntegral z₀ F z = radialIntegral z₀ F' z := by
  unfold radialIntegral
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [h]
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have : z₀ + s • (z - z₀) - z₀ = s • (z - z₀) := by abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  calc s * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ := by gcongr; exact hs.2
    _ < r := by rw [one_mul]; exact hz

theorem curvatureComponent_congr {a a' b b' : ℂ → GaugeAlgebra} {x : ℂ} (ha : a =ᶠ[𝓝 x] a') (hb : b =ᶠ[𝓝 x] b') :
    curvatureComponent a b x = curvatureComponent a' b' x := by
  simp only [curvatureComponent, derivAlongReal, derivAlongImag, ha.fderiv_eq, hb.fderiv_eq, ha.eq_of_nhds, hb.eq_of_nhds]

def connectionComponent (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace

theorem contDiffOn_potentialRe_potentialIm {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (potentialRe m c) U ∧ ContDiffOn ℝ ∞ (potentialIm m c) U := by
  have he : ContDiffOn ℝ ∞ (fun z => Real.exp (m.logConformalFactor z)) U := Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor
  exact ⟨he.smul ((connectionComponent 0).contDiff.comp_contDiffOn hc), he.smul ((connectionComponent 2).contDiff.comp_contDiffOn hc)⟩

def unpackComponents : GaugeAlgebra × GaugeAlgebra × PotentialSpinorSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace :=
  (ContinuousLinearMap.fst ℝ GaugeAlgebra (GaugeAlgebra × PotentialSpinorSpace)).prod
    ((ContinuousLinearMap.fst ℝ GaugeAlgebra PotentialSpinorSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × PotentialSpinorSpace)).prod
      ((projFirstPotential ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra PotentialSpinorSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × PotentialSpinorSpace)).prod
        ((projSecondPotential ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra PotentialSpinorSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × PotentialSpinorSpace)).prod
          (projSpinor ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra PotentialSpinorSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × PotentialSpinorSpace)))))

@[simp] theorem unpackComponents_apply (x y : GaugeAlgebra) (u : PotentialSpinorSpace) : unpackComponents (x, y, u) = (x, y, u.fst.fst, u.fst.snd, u.snd) := rfl

theorem contDiffOn_fderiv_apply {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_metricCoefficients {m : WarpedMetric} {U : Set ℂ} (hU : IsOpen U) (hm : m.IsSmoothPositiveOn U) : ContDiffOn ℝ ∞ (metricCoefficients m) U := by
  have hP : ContDiffOn ℝ ∞ (logFirstFiberWarp m) U := hm.contDiffOn_firstFiberWarp.log fun z hz => (hm.fiberWarps_pos z hz).1.ne'
  have hQ : ContDiffOn ℝ ∞ (logSecondFiberWarp m) U := hm.contDiffOn_secondFiberWarp.log fun z hz => (hm.fiberWarps_pos z hz).2.ne'
  exact (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).prodMk ((contDiffOn_fderiv_apply hU hm.contDiffOn_logConformalFactor 1).prodMk ((contDiffOn_fderiv_apply hU hm.contDiffOn_logConformalFactor _).prodMk
    ((contDiffOn_fderiv_apply hU hP 1).prodMk ((contDiffOn_fderiv_apply hU hP _).prodMk ((contDiffOn_fderiv_apply hU hQ 1).prodMk (contDiffOn_fderiv_apply hU hQ _))))))

theorem contDiff_boundedPolynomialMap_eval (hA : FrameChangeActionProperties) : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end MonopoleEquations.PotentialSpinorCoordinates

namespace MonopoleEquations
open PlanarFieldEquations PotentialSpinorCoordinates

theorem localHigherOrderBoundsInGauge_of_radialGaugeBootstrap [Fact RadialGaugeBootstrap] [Fact ExistsRadialGauge] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] :
    LocalHigherOrderBoundsInGauge := by
  intro t₀ t' _ _ j ρ ρ' K M hρ hρρ'
  have hev := contDiff_boundedPolynomialMap_eval (Fact.out : FrameChangeActionProperties)
  have hE : FieldEquationsCoordFormulas := Fact.out
  obtain ⟨CG, hCG⟩ := exists_iteratedFDerivBoundedOn_comp (lowerOrderCurvatureTerm (doubletCouplings t₀ t')) (contDiff_lowerOrderCurvatureTerm hev _) j K (3 * M)
  obtain ⟨CH, hCH⟩ := exists_iteratedFDerivBoundedOn_comp (lowerOrderSystemTerm (doubletCouplings t₀ t')) (contDiff_lowerOrderSystemTerm hev _) j K (3 * M)
  obtain ⟨C, hC⟩ := (Fact.out : RadialGaugeBootstrap) j ρ ρ' (max CG CH) (3 * M) (max ‖firstCouplingBilinear‖ ‖secondCouplingBilinear‖) hρ hρρ'
  refine ⟨‖unpackComponents‖ * max C (max C C), ?_⟩
  intro m z₀ c e hm hc he heqv hek hmk hsol
  have hU : IsOpen (ball z₀ ρ') := isOpen_ball
  have hρ' : 0 < ρ' := by linarith
  obtain ⟨hAt, hAh⟩ := contDiffOn_potentialRe_potentialIm hm hc
  obtain ⟨g, hg, -, hrad⟩ := (Fact.out : ExistsRadialGauge) z₀ ρ' (potentialRe m c) (potentialIm m c) hρ' hAt hAh
  obtain ⟨hc', -, -, hgz⟩ := (Fact.out : GaugeActionCoordFormulas) m (ball z₀ ρ') hm g hg c hc
  refine ⟨g, hg, ?_⟩
  set c' := planarGaugeAction m g c with hc'def
  have hdc : ∀ z ∈ ball z₀ ρ', DifferentiableAt ℝ c' z := fun z hz =>
    (hc'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hpt : ∀ z ∈ ball z₀ ρ', potentialRe m c' z = gaugeTransformComponent g (potentialRe m c) 1 z ∧
      potentialIm m c' z = gaugeTransformComponent g (potentialIm m c) Complex.I z ∧ ‖potentialSpinorField c' z‖ ≤ 3 * M ∧ perturbedEquations (doubletCouplings t₀ t') m e c' z = 0 := by
    intro z hz
    obtain ⟨eAt, eAh, ea1, ea3, eph, -, -, -, -, -, -, eE, -⟩ := hgz z hz
    have hu := hg.mem_unitary z hz
    refine ⟨eAt, eAh, ?_, ?_⟩
    · refine (norm_mkPotentialSpinor_le _ _ _).trans ?_
      rw [ea1, ea3, eph, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hu, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hu, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hu]
      obtain ⟨-, h1, h2, h3⟩ := hsol z hz
      linarith
    · rw [eE e _ (heqv z hz), (hsol z hz).1, map_zero]
  have hZs : ContDiffOn ℝ ∞ (coefficientField m e) (ball z₀ ρ') := (contDiffOn_metricCoefficients hU hm).prodMk he
  have hZk : IteratedFDerivBoundedOn j K (coefficientField m e) (ball z₀ ρ') := by
    have := iteratedFDerivBoundedOn_prodMk (f := metricCoefficients m) (g := e) hU ?_ he hmk hek
    · rwa [max_self] at this
    · exact hZs.fst
  obtain ⟨hGk, hGs⟩ := hCG (ball z₀ ρ') (coefficientField m e) hU hZs hZk
  obtain ⟨hHk, hHs⟩ := hCH (ball z₀ ρ') (coefficientField m e) hU hZs hZk
  have hfs : ContDiffOn ℝ ∞ (potentialSpinorField c') (ball z₀ ρ') := fiberPotentialMatterCLM.contDiff.comp_contDiffOn hc'
  have hcurv : ∀ x ∈ ball z₀ ρ', curvatureComponent (gaugeTransformComponent g (potentialRe m c) 1) (gaugeTransformComponent g (potentialIm m c) Complex.I) x =
      lowerOrderCurvatureTerm (doubletCouplings t₀ t') (coefficientField m e x, potentialSpinorField c' x) := by
    intro x hx
    have hn : ball z₀ ρ' ∈ 𝓝 x := hU.mem_nhds hx
    rw [curvatureComponent_congr (a' := potentialRe m c') (b' := potentialIm m c')
      (Filter.eventually_of_mem hn fun y hy => (hpt y hy).1.symm)
      (Filter.eventually_of_mem hn fun y hy => (hpt y hy).2.1.symm)]
    exact curvatureReIm_eq_lowerOrderCurvatureTerm hE hm _ hx (hdc x hx) (hpt x hx).2.2.2
  have hC1 := hC PotentialSpinorSpace complexStructure isOrthogonalComplexStructure_complexStructure GaugeAlgebra firstCouplingBilinear secondCouplingBilinear (fun p => lowerOrderCurvatureTerm (doubletCouplings t₀ t') (coefficientField m e p.1, p.2))
    (fun p => lowerOrderSystemTerm (doubletCouplings t₀ t') (coefficientField m e p.1, p.2)) z₀ (potentialSpinorField c') (potentialRe m c') (potentialIm m c')
  have hC2 := hC1 (le_max_left _ _) (le_max_right _ _) hfs hGs hHs (iteratedFDerivBoundedOn_mono hGk subset_rfl (le_max_left _ _))
    (iteratedFDerivBoundedOn_mono hHk subset_rfl (le_max_right _ _))
  have hfin : ∀ z ∈ ball z₀ ρ', ‖potentialSpinorField c' z‖ ≤ 3 * M ∧
      potentialRe m c' z = -(z - z₀).im • radialIntegral z₀ (fun x => lowerOrderCurvatureTerm (doubletCouplings t₀ t') (coefficientField m e x, potentialSpinorField c' x)) z ∧
      potentialIm m c' z = (z - z₀).re • radialIntegral z₀ (fun x => lowerOrderCurvatureTerm (doubletCouplings t₀ t') (coefficientField m e x, potentialSpinorField c' x)) z ∧
      dbar complexStructure (potentialSpinorField c') z = firstCouplingBilinear (potentialRe m c' z) (potentialSpinorField c' z) + secondCouplingBilinear (potentialIm m c' z) (potentialSpinorField c' z) +
        lowerOrderSystemTerm (doubletCouplings t₀ t') (coefficientField m e z, potentialSpinorField c' z) := by
    intro z hz
    refine ⟨(hpt z hz).2.2.1, ?_, ?_, dbar_potentialSpinorField_eq hE hm _ hz (hdc z hz) (hpt z hz).2.2.2⟩
    · rw [(hpt z hz).1, (hrad z hz).1, radialIntegral_congr hcurv hz]
    · rw [(hpt z hz).2.1, (hrad z hz).2, radialIntegral_congr hcurv hz]
  obtain ⟨hf, ha, hb⟩ := hC2 hfin
  obtain ⟨hAt', hAh'⟩ := contDiffOn_potentialRe_potentialIm hm hc'
  have hsub : ball z₀ ρ ⊆ ball z₀ ρ' := ball_subset_ball hρρ'.le
  have h3 := iteratedFDerivBoundedOn_prodMk isOpen_ball (hAt'.mono hsub) ((hAh'.mono hsub).prodMk (hfs.mono hsub)) ha
    (iteratedFDerivBoundedOn_prodMk isOpen_ball (hAh'.mono hsub) (hfs.mono hsub) hb hf)
  have h4 := iteratedFDerivBoundedOn_continuousLinearMap_comp isOpen_ball unpackComponents ((hAt'.mono hsub).prodMk ((hAh'.mono hsub).prodMk (hfs.mono hsub))) h3
  simp only [unpackComponents_apply, potentialSpinorField, mkPotentialSpinor_fst_fst, mkPotentialSpinor_fst_snd, mkPotentialSpinor_snd] at h4
  exact h4

instance instFactLocalHigherOrderBoundsInGauge
    [Fact RadialGaugeBootstrap] [Fact ExistsRadialGauge] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] : Fact LocalHigherOrderBoundsInGauge :=
  ⟨localHigherOrderBoundsInGauge_of_radialGaugeBootstrap⟩

end MonopoleEquations
