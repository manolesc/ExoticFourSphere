import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.RadialAndCylinderGauges.BranchedCoverMetricSolution
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraQuadraticTerms
import MonopoleEquations.ThinTubeGluing.RadialCutoffDerivativeBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BranchedCoverPerturbedEquations
namespace CutoffModelSolution

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ, quaternionMk]

theorem rotationLift_zero (g : GaugeAmbientAlgebra 2 2) : rotationLift 0 g = ((1 : ℍ), (1 : ℍ), g) := by simp [rotationLift, quaternionExpJ_zero]

theorem equationSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (y : EquationSpace) : equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').2.1 y

theorem fieldSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : FieldSpace) : fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v

theorem bifundamentalDoubletFirstRep_positiveAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (k * k') w = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' w) := by
  have h := congrArg Prod.snd (congrArg WithLp.ofLp (fieldSymmetryAction_mul hk hk' (WithLp.toLp 2 (0, w) : FieldSpace)))
  simpa [fieldSymmetryAction_snd] using h

theorem equationSymmetryAction_one [Fact FrameChangeActionProperties] (y : EquationSpace) : equationSymmetryAction 1 y = y := (Fact.out : FrameChangeActionProperties).2.2.1 y

theorem rotationLift_add [Fact FrameChangeActionProperties] (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.1 α β h h'

theorem rotationLift_zero_one : rotationLift 0 1 = 1 := by rw [rotationLift_zero]; rfl

theorem star_rotationLift [Fact FrameChangeActionProperties] (α : ℝ) : star (rotationLift α 1) = rotationLift (-α) 1 := by
  have hu := rotationLift_mem_unitary α (one_mem (unitary (GaugeAmbientAlgebra 2 2)))
  have h1 : rotationLift α 1 * rotationLift (-α) 1 = 1 := by
    rw [← rotationLift_add, add_neg_cancel, mul_one, rotationLift_zero_one]
  calc star (rotationLift α 1) = star (rotationLift α 1) * (rotationLift α 1 * rotationLift (-α) 1) := by rw [h1, mul_one]
    _ = rotationLift (-α) 1 := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

theorem equationSymmetryAction_injective [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {a b : EquationSpace} (h : equationSymmetryAction k a = equationSymmetryAction k b) :
    a = b := by
  have := norm_equationSymmetryAction_of_mem_unitary hk (a - b)
  rw [map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)

theorem boundedPolynomialMap_conjugate_zero (k : SpinGaugeMonoid 2 2) : (0 : BoundedPolynomialMap).conjugate k = 0 := by
  funext d; ext m; simp [BoundedPolynomialMap.conjugate]

theorem threeHalvesPow_eq_exp_log {u : ℂ} (hu : u ≠ 0) : threeHalvesPow u = Complex.exp (3 / 2 * Complex.log u) := by
  rw [threeHalvesPow, Complex.cpow_def_of_ne_zero hu, mul_comm]

theorem fieldEquations_toBranchedFrame_eq [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties]
    {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane)
    (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) {u : ℂ} (hu : u ≠ 0) :
    fieldEquations firstRepCouplings branchedCoverMetric (toBranchedFrame y c) u = equationSymmetryAction (branchedFrameChange y u) (fieldEquations firstRepCouplings (warpedMetric 0) c (threeHalvesPow u)) := by
  change fieldEquations (doubletCouplings 1 3) branchedCoverMetric (toBranchedFrame y c) u = equationSymmetryAction (branchedFrameChange y u) (fieldEquations (doubletCouplings 1 3) (warpedMetric 0) c (threeHalvesPow u))
  set w := 3 / 2 * Complex.log u with hw
  obtain ⟨-, hg, hT⟩ := (Fact.out : TorusGaugeCylinderProperties) y
  obtain ⟨-, -, -, hTT⟩ := hT c hc heq
  obtain ⟨hsm, htoCU, -⟩ := hTT (mem_allTypes_of_mem_positiveClassTypes hy)
  have he0 : ∀ z : ℂ, ((fun _ : ℂ => (0 : BoundedPolynomialMap)) z).IsEquivariant := fun z g _ => boundedPolynomialMap_conjugate_zero _
  have hsym0 : ∀ z : ℂ, (fun _ : ℂ => (0 : BoundedPolynomialMap)) z = ((fun _ : ℂ => (0 : BoundedPolynomialMap)) (-z)).conjugate (rotationLift (-Real.pi) 1) :=
    fun z => (boundedPolynomialMap_conjugate_zero _).symm
  have hC := (Fact.out : EquationsChartCompatibility) 1 3 (fun _ => 0) (toBranchedFrame y c) (toBranchedFrame y c) hsm hsm he0
  have h1 := (hC.2.2 hsym0 w).1
  have hC' := (Fact.out : EquationsChartCompatibility) 1 3 (fun _ => 0) c c hc hc he0
  have h3 := (hC'.2.1 0 ⟨le_rfl, zero_le_one⟩ w).1
  have hz0 : ∀ (t : GaugeFactor 2 2 → ℝ) (m : PlanarFieldEquations.WarpedMetric) (e : ℂ → BoundedPolynomialMap) (cc : ℂ → FieldSpace) (z : ℂ), e z = 0 →
      perturbedEquations t m e cc z = fieldEquations t m cc z := fun t m e cc z h => perturbedEquations_eq_fieldEquations_of_eq_zero h
  rw [hz0 _ _ _ _ _ (boundedPolynomialMap_conjugate_zero _), hz0 _ _ _ _ _ (show polynomialToBranchedFrame (fun _ => (0 : BoundedPolynomialMap)) (expTwoThirds w) = 0 from
    boundedPolynomialMap_conjugate_zero _), htoCU, expTwoThirds_three_halves_mul_log hu] at h1
  rw [hz0 _ _ _ _ _ (boundedPolynomialMap_conjugate_zero _), hz0 _ _ _ _ _ rfl, ← threeHalvesPow_eq_exp_log hu] at h3
  obtain ⟨-, -, -, hz⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ cylinderMetric_zero_isSmoothPositiveOn_univ (torusExpIm (-y)) ((Fact.out : TorusGaugeCylinderProperties) (-y)).2.1 (PlanarFieldEquations.toCylinderFrame c)
    (contDiff_toCylinderFrame_of_contDiffOn hc).contDiffOn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hE, -⟩ := hz w (Set.mem_univ _)
  have h2 := hE (fun _ => 0) (doubletCouplings 1 3) (he0 w)
  rw [hz0 _ _ _ _ _ rfl, hz0 _ _ _ _ _ rfl] at h2
  rw [h2, h3] at h1
  have hwim : w.im = 3 / 2 * Complex.arg u := by
    rw [hw, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.log_im]
  have hu1 : ∀ α : ℝ, rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) := fun α => rotationLift_mem_unitary α (one_mem _)
  have hT1 : ((1 : ℍ), (1 : ℍ), torusExpIm (-y) w) ∈ unitary (SpinGaugeMonoid 2 2) := by
    rw [← rotationLift_zero]; exact rotationLift_mem_unitary 0 (torusExp_mem_unitary _ _)
  have key : branchedFrameChange y u = star (rotationLift (2 / 3 * w.im) 1) * (((1 : ℍ), (1 : ℍ), torusExpIm (-y) w) * rotationLift w.im 1) := by
    rw [star_rotationLift, ← rotationLift_zero, ← rotationLift_add, ← rotationLift_add, branchedFrameChange, hwim, mul_one, one_mul]
    congr 1
    · ring
    · simp only [torusExpIm, torusExp, hwim]
      congr 1
      · funext i; fin_cases i <;> simp <;> ring_nf
      · funext i; fin_cases i <;> simp <;> ring_nf
  rw [key, equationSymmetryAction_mul (Unitary.star_mem (hu1 _)) (mul_mem hT1 (hu1 _)), equationSymmetryAction_mul hT1 (hu1 _), h1,
    ← equationSymmetryAction_mul (Unitary.star_mem (hu1 _)) (hu1 _), Unitary.star_mul_self_of_mem (hu1 _), equationSymmetryAction_one]

theorem fieldEquations_congr_of_eventuallyEq [Fact SeedReferenceProperties] {m : PlanarFieldEquations.WarpedMetric} {c c' : ℂ → FieldSpace} {z : ℂ} (h : c =ᶠ[𝓝 z] c')
    (t : GaugeFactor 2 2 → ℝ) : fieldEquations t m c z = fieldEquations t m c' z :=
  (((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 m m c c' z (h.mono fun x hx => ⟨rfl, rfl, rfl, hx⟩)).1 t).1

def equationProjection : DeformationTarget →L[ℝ] EquationSpace := orthogonalSumProd ((orthogonalSumSnd GaugeAlgebra (SelfDualTensor GaugeAlgebra)) ∘L (orthogonalSumFst (OrthogonalSum GaugeAlgebra (SelfDualTensor GaugeAlgebra)) MatterSpace)) (orthogonalSumSnd (OrthogonalSum GaugeAlgebra (SelfDualTensor GaugeAlgebra)) MatterSpace)
def realDirectionSymbol : FieldSpace →L[ℝ] EquationSpace := equationProjection ∘L deformationSymbol 0
def imagDirectionSymbol : FieldSpace →L[ℝ] EquationSpace := equationProjection ∘L deformationSymbol 2
def quadraticBilinear : FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace := FibreAlgebraLinearMaps.uncoupledBilinearMap bifundamentalDoubletFirstRep - FibreAlgebraLinearMaps.couplingToBilinearMap bifundamentalDoubletFirstRep firstRepCouplings

theorem quadraticBilinear_apply (u v : FieldSpace) : quadraticBilinear u v = bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u v := FibreAlgebraLinearMaps.uncoupledBilinearMap_sub_couplingToBilinearMap_apply bifundamentalDoubletFirstRep firstRepCouplings u v

def tipCutoff (z : ℂ) : ℝ := Real.smoothTransition (‖z‖ ^ 2 - 3)
def tipCutoffDeviation (c' : ℂ → FieldSpace) (z : ℂ) : FieldSpace := tipCutoff z • (c' z - hyperbolicProductSeed z)
def cutoffConfiguration (ρ : ℝ) (c' : ℂ → FieldSpace) (z : ℂ) : FieldSpace := hyperbolicProductSeed z + radialCutoff ρ z • (c' z - hyperbolicProductSeed z)
def cutoffError (ρ : ℝ) (d : ℂ → FieldSpace) (z : ℂ) : EquationSpace :=
  fderiv ℝ (radialCutoff ρ) z 1 • realDirectionSymbol (d z) + fderiv ℝ (radialCutoff ρ) z Complex.I • imagDirectionSymbol (d z) + (radialCutoff ρ z ^ 2 - radialCutoff ρ z) • quadraticBilinear (d z) (d z)

theorem contDiff_tipCutoff : ContDiff ℝ ∞ tipCutoff := contDiff_smoothTransition.comp (contDiff_complex_norm_sq.sub contDiff_const)

theorem tipCutoff_eq_one_of_two_le_norm {z : ℂ} (h : 2 ≤ ‖z‖) : tipCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

theorem tipCutoff_eventuallyEq_one {z : ℂ} (h : 2 < ‖z‖) : tipCutoff =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with x hx
  exact tipCutoff_eq_one_of_two_le_norm (le_of_lt hx)

theorem tipCutoffDeviation_eventuallyEq_sub_seed {c' : ℂ → FieldSpace} {z : ℂ} (h : 2 < ‖z‖) : tipCutoffDeviation c' =ᶠ[𝓝 z] fun x => c' x - hyperbolicProductSeed x := by
  filter_upwards [tipCutoff_eventuallyEq_one h] with x hx
  simp [tipCutoffDeviation, hx]

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

theorem contDiff_tipCutoffDeviation [Fact SeedReferenceProperties] {c' : ℂ → FieldSpace} (hc' : ContDiffOn ℝ ∞ c' puncturedPlane) : ContDiff ℝ ∞ (tipCutoffDeviation c') := by
  have hS : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  have hon : ContDiffOn ℝ ∞ (tipCutoffDeviation c') puncturedPlane := contDiff_tipCutoff.contDiffOn.smul (hc'.sub hS.contDiffOn)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have : tipCutoffDeviation c' =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(0 : ℂ)‖ < 1 by simp)] with x hx
      have : tipCutoff x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])
      simp [tipCutoffDeviation, this]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hon.contDiffAt (isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane_of_ne_zero hz))

theorem cutoffConfiguration_eventuallyEq {ρ : ℝ} {c' : ℂ → FieldSpace} {z : ℂ} (h : 2 < ‖z‖) :
    cutoffConfiguration ρ c' =ᶠ[𝓝 z] fun x => hyperbolicProductSeed x + radialCutoff ρ x • tipCutoffDeviation c' x := by
  filter_upwards [tipCutoffDeviation_eventuallyEq_sub_seed (c' := c') h] with x hx
  simp [cutoffConfiguration, hx]

theorem fieldEquations_cutoffConfiguration_eq_cutoffError [Fact DeformationOperatorCalculus] [Fact WarpedFrameFormulas] [Fact ExactTubeSeedProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {c' : ℂ → FieldSpace}
    (hc' : ContDiffOn ℝ ∞ c' puncturedPlane) (ρ : ℝ) {ζ : ℂ} (hζ : 2 < ‖ζ‖) (hsol : fieldEquations firstRepCouplings (warpedMetric 0) c' ζ = 0) :
    fieldEquations firstRepCouplings (warpedMetric 0) (cutoffConfiguration ρ c') ζ = cutoffError ρ (tipCutoffDeviation c') ζ := by
  have hMZ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  set U' : Set ℂ := {z | 1 < ‖z‖} with hU'
  have hU'o : IsOpen U' := isOpen_lt continuous_const continuous_norm
  have hsub : U' ⊆ puncturedPlane := fun z hz => mem_puncturedPlane_of_ne_zero (by
    intro h; rw [Set.mem_setOf_eq, h, norm_zero] at hz; linarith)
  have hm : (warpedMetric 0).IsSmoothPositiveOn U' := ⟨hU'o, hMZ.1.contDiffOn_logConformalFactor.mono hsub, hMZ.1.contDiffOn_firstFiberWarp.mono hsub, hMZ.1.contDiffOn_secondFiberWarp.mono hsub,
    fun z hz => hMZ.1.fiberWarps_pos z (hsub hz)⟩
  obtain ⟨hwf, hpl, hpz, hWx⟩ := (Fact.out : WarpedFrameFormulas) (warpedMetric 0) U' hm
  set U := planeComplexCoord ⁻¹' U' with hU
  have hpz0 : planeComplexCoord (complexEmbedding ζ) = ζ := hpl ζ
  have hx : complexEmbedding ζ ∈ U := by show 1 < ‖planeComplexCoord (complexEmbedding ζ)‖; rw [hpz0]; linarith
  have hS : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  have hdd := contDiff_tipCutoffDeviation hc'
  set c : RealFourSpace → FieldSpace := fun x => hyperbolicProductSeed (planeComplexCoord x) with hc
  set v : RealFourSpace → FieldSpace := fun x => tipCutoffDeviation c' (planeComplexCoord x) with hv
  set χ : RealFourSpace → ℝ := fun x => radialCutoff ρ (planeComplexCoord x) with hχ
  obtain ⟨-, hop⟩ := (Fact.out : DeformationOperatorCalculus)
  obtain ⟨-, -, -, hvv, -⟩ := hop (warpedMetric 0).orthonormalFrame U (fun _ _ => 0) c hwf contDiffOn_const
    (hS.comp hpz).contDiffOn (fun x _ g _ w => by simp)
  have hvsm : ContDiffOn ℝ ∞ v U := (hdd.comp hpz).contDiffOn
  have hχsm : ContDiffOn ℝ ∞ χ U := ((contDiff_radialCutoff ρ).comp hpz).contDiffOn
  obtain ⟨-, hlinexp, -, hT⟩ := (hvv v hvsm).2.2.2 (complexEmbedding ζ) hx
  set v' : RealFourSpace → FieldSpace := fun y => χ y • v y with hv'
  have hv'sm : ContDiffOn ℝ ∞ v' U := hχsm.smul hvsm
  obtain ⟨-, hlinexp', -, -⟩ := (hvv v' hv'sm).2.2.2 (complexEmbedding ζ) hx
  have hT0 : deformationOperator (warpedMetric 0).orthonormalFrame (fun _ _ => 0) c (0 : RealFourSpace → FieldSpace) (complexEmbedding ζ) = 0 := by
    obtain ⟨-, -, -, hT'⟩ := (hvv 0 contDiffOn_const).2.2.2 (complexEmbedding ζ) hx
    have h := hT' (fun _ => 1) 0 contDiffOn_const contDiffOn_const
    have hf : (fun y => (fun _ => (1 : ℝ)) y • (0 : RealFourSpace → FieldSpace) y + (0 : RealFourSpace → FieldSpace) y) = 0 := by
      funext y; simp
    rw [hf] at h
    simp only [Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero, one_smul, add_zero] at h
    exact add_eq_left.mp h.symm
  have hT1 := hT χ 0 hχsm contDiffOn_const
  have hfun : (fun y => χ y • v y + (0 : RealFourSpace → FieldSpace) y) = v' := by funext y; simp [hv']
  rw [hfun, hT0, add_zero] at hT1
  have hlin : ∀ w, periodicLinearizedEquations (warpedMetric 0).orthonormalFrame 0 c w (complexEmbedding ζ) = equationProjection (deformationOperator (warpedMetric 0).orthonormalFrame (fun _ _ => 0) c w (complexEmbedding ζ)) := by
    intro w; rfl
  obtain ⟨-, -, hd, -, -⟩ := hWx (complexEmbedding ζ) hx
  have hbd : DifferentiableAt ℝ (radialCutoff ρ) (planeComplexCoord (complexEmbedding ζ)) := (contDiff_radialCutoff ρ).differentiable (by simp) _
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hd ℝ (radialCutoff ρ) hbd
  have hσ : (warpedMetric 0).logConformalFactor ζ = 0 := ((hMZ.2.2.2.2 ζ).1 (by linarith)).1
  have hS0 : periodicFieldEquations (warpedMetric 0).orthonormalFrame c (complexEmbedding ζ) = 0 := by
    have := ((Fact.out : ExactTubeSeedProperties) (complexEmbedding ζ) (by rw [hpz0]; linarith)).2.2
    rw [hpz0] at this; exact this
  have hcv : periodicFieldEquations (warpedMetric 0).orthonormalFrame (c + v) (complexEmbedding ζ) = 0 := by
    have e1 : periodicFieldEquations (warpedMetric 0).orthonormalFrame (c + v) (complexEmbedding ζ) = fieldEquations firstRepCouplings (warpedMetric 0) (fun z => hyperbolicProductSeed z + tipCutoffDeviation c' z) ζ := rfl
    rw [e1, fieldEquations_congr_of_eventuallyEq (c' := c')]
    · exact hsol
    · filter_upwards [tipCutoffDeviation_eventuallyEq_sub_seed (c' := c') hζ] with x hx
      simp [hx]
  have hcv' : fieldEquations firstRepCouplings (warpedMetric 0) (cutoffConfiguration ρ c') ζ = periodicFieldEquations (warpedMetric 0).orthonormalFrame (c + v') (complexEmbedding ζ) := by
    rw [fieldEquations_congr_of_eventuallyEq (cutoffConfiguration_eventuallyEq hζ)]; rfl
  rw [hcv', hlinexp', hS0, zero_add]
  rw [hS0, zero_add, hcv] at hlinexp
  rw [hlin, hT1, map_add, map_smul, ← hlin, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
  simp only [hpz0, hσ, neg_zero, Real.exp_zero, one_smul, zero_smul, add_zero, map_add, map_smul,
    map_zero, v', v, χ, c] at hlinexp ⊢
  simp only [← quadraticBilinear_apply] at hlinexp ⊢
  have hl : periodicLinearizedEquations (warpedMetric 0).orthonormalFrame 0 (fun x => hyperbolicProductSeed (planeComplexCoord x)) (fun x => tipCutoffDeviation c' (planeComplexCoord x)) (complexEmbedding ζ) =
      -(quadraticBilinear (tipCutoffDeviation c' ζ) (tipCutoffDeviation c' ζ)) := by
    exact eq_neg_of_add_eq_zero_left hlinexp.symm
  rw [hl]
  simp only [cutoffError, derivAlongReal, derivAlongImag, realDirectionSymbol, imagDirectionSymbol, ContinuousLinearMap.coe_comp', Function.comp_apply, map_smul,
    ContinuousLinearMap.smul_apply, sub_smul, pow_two, mul_smul, smul_neg]
  abel

end CutoffModelSolution
end MonopoleEquations
