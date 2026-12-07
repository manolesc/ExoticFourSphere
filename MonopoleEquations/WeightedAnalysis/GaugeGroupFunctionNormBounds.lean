import MonopoleEquations.WeightedAnalysis.FibreMultiplicationNormBounds
import MonopoleEquations.WeightedAnalysis.ConnectionWeightDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fderiv_apply_self_eq_re_smul_add_im_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (z : ℂ) :
    fderiv ℝ f z z = z.re • fderiv ℝ f z 1 + z.im • fderiv ℝ f z Complex.I := by
  have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have h := (fderiv ℝ f z).map_add (z.re • (1 : ℂ)) (z.im • Complex.I)
  rw [← this] at h
  rw [h, map_smul, map_smul]

theorem isRapidlyDecaying_of_mem_rapidEquivariantSubmodule {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) :
    IsRapidlyDecaying u.1 := u.2.1

theorem differentiableAt_of_mem_rapidEquivariantSubmodule {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ u.1 z :=
  (((isRapidlyDecaying_of_mem_rapidEquivariantSubmodule u 0).contDiffOn).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem weightedDerivNorm_zero_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℂ → W) (z : ℂ) :
    weightedNormIntegrand 0 0 f z = ‖f z‖ ^ 2 / lengthScale z ^ 2 := by
  simp [weightedNormIntegrand, scaledJetNormSq]

variable (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem exists_norm_gaugeGroupFunction_le [Fact FibreAlgebraGaugeGroupProperties] : ∃ K, 0 ≤ K ∧ ∀ g ∈ 𝒮.gaugeGroup, ∀ z ∈ originComplement, ‖fibreAlgebraFunction g z‖ ≤ K := by
  have hK := ((Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid mulCLM mulBilinear_apply).2.2.2.2.1
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun g hg z hz => ?_⟩
  obtain ⟨_, hu⟩ := (h𝒮.mem_gaugeGroup_iff g).1 hg
  obtain ⟨h1, h2⟩ := hu z hz
  rw [h2]
  exact (hC _ ⟨_, h1, rfl⟩).trans (le_max_left _ _)

theorem scalarPart_eq_one_of_mem_gaugeGroup {g : D.FibreAlgebraSectionSpace} (hg : g ∈ 𝒮.gaugeGroup) : scalarPart g = 1 := ((h𝒮.mem_gaugeGroup_iff g).1 hg).1

theorem exists_norm_fibreValue_le [Fact FibreAlgebraGaugeGroupProperties] [Fact TipParallelSectionProperties] : ∃ K, 0 ≤ K ∧ ∀ g ∈ 𝒮.gaugeGroup, ‖limitValue g‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaugeGroupFunction_le D hD 𝒮 h𝒮
  refine ⟨K + ‖fibreOne‖, by positivity, fun g hg => ?_⟩
  have hT := (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).2.2.2.1
  have hle : ‖scalarPart g • fibreOne + limitValue g‖ ≤ K := by
    refine le_of_tendsto hT.norm (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => hK g hg _ ?_)
    show (r : ℂ) ≠ 0
    exact_mod_cast hr.ne'
  rw [scalarPart_eq_one_of_mem_gaugeGroup D hD 𝒮 h𝒮 hg, one_smul] at hle
  have : limitValue g = (fibreOne + limitValue g) - fibreOne := by abel
  rw [this]
  exact (norm_sub_le _ _).trans (by linarith)

theorem exists_norm_limitPart_le [Fact FibreAlgebraGaugeGroupProperties] [Fact TipParallelSectionProperties] : ∃ K, 0 ≤ K ∧ ∀ g ∈ 𝒮.gaugeGroup, ‖g.1‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fibreValue_le D hD 𝒮 h𝒮
  refine ⟨1 + K, by positivity, fun g hg => ?_⟩
  refine (norm_le_norm_fst_add_norm_snd _).trans ?_
  have h1 : g.1.fst = 1 := scalarPart_eq_one_of_mem_gaugeGroup D hD 𝒮 h𝒮 hg
  have h2 : ‖g.1.snd‖ = ‖limitValue g‖ := rfl
  rw [h1, h2, norm_one]
  linarith [hK g hg]

theorem exists_norm_connectionWeight_smul_section_le [Fact FibreAlgebraGaugeGroupProperties] [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties] :
    ∃ K, 0 ≤ K ∧ ∀ g ∈ 𝒮.gaugeGroup, ∀ z ∈ originComplement, ‖connectionWeight z • g.2.1 z‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaugeGroupFunction_le D hD 𝒮 h𝒮
  obtain ⟨K', hK'0, hK'⟩ := exists_norm_fibreValue_le D hD 𝒮 h𝒮
  obtain ⟨Cp, hCp⟩ := ((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.1
  have hCp0 : 0 ≤ |Cp| := abs_nonneg _
  refine ⟨K + ‖fibreOne‖ + |Cp| * K', by positivity, fun g hg z hz => ?_⟩
  have e : connectionWeight z • g.2.1 z = fibreAlgebraFunction g z - scalarPart g • fibreOne - diskCutoff z • D.fibreAlgebraAngularTransport (limitValue g) z := by
    simp only [fibreAlgebraFunction]; abel
  rw [e, scalarPart_eq_one_of_mem_gaugeGroup D hD 𝒮 h𝒮 hg, one_smul]
  have hc := (Fact.out : ScaleFunctionsProperties).2.1 z
  have h3 : ‖diskCutoff z • D.fibreAlgebraAngularTransport (limitValue g) z‖ ≤ |Cp| * K' := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    have := (hCp (limitValue g) z).1
    calc diskCutoff z * ‖D.fibreAlgebraAngularTransport (limitValue g) z‖ ≤ 1 * (|Cp| * ‖limitValue g‖) := by
          gcongr
          · exact hc.2.1
          · exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      _ ≤ |Cp| * K' := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hK' g hg) hCp0
  have := norm_sub_le (fibreAlgebraFunction g z - fibreOne) (diskCutoff z • D.fibreAlgebraAngularTransport (limitValue g) z)
  have := norm_sub_le (fibreAlgebraFunction g z) fibreOne
  linarith [hK g hg z hz]

theorem exists_norm_covariantDeriv_le_gaugeAct [Fact FibreAlgebraGaugeGroupProperties] [Fact PlanarGaugeEquivariance] : ∃ C, 0 ≤ C ∧ ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, ∀ z ∈ originComplement,
    ‖(𝒮.covariantDeriv t g).1 z‖ ≤ C * (‖u.1 z‖ + ‖(𝒮.gaugeAct t g u).1 z‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaugeGroupFunction_le D hD 𝒮 h𝒮
  obtain ⟨Cr, hCr0, hCr⟩ := exists_norm_rightMulField_le D.sqrtTwiceCoupling
  obtain ⟨Cl, hCl0, hCl⟩ := exists_norm_leftMulField_le D.sqrtTwiceCoupling
  refine ⟨Cr * K + Cl * K + 1, by positivity, fun t g hg u z hz => ?_⟩
  have he := ((Fact.out : PlanarGaugeEquivariance) D hD 𝒮 h𝒮).2.2.2.2 t g hg u
  rw [he]
  have e2 : (𝒮.configRightMul g u - 𝒮.configLeftMul (𝒮.gaugeAct t g u) g).1 z = (𝒮.configRightMul g u).1 z - (𝒮.configLeftMul (𝒮.gaugeAct t g u) g).1 z := rfl
  rw [e2, h𝒮.rightMul_apply g u z hz, h𝒮.leftMul_apply _ g z hz]
  refine (norm_sub_le _ _).trans ?_
  have a1 := hCr (fibreAlgebraFunction g z) (u.1 z)
  have a2 := hCl (fibreAlgebraFunction g z) ((𝒮.gaugeAct t g u).1 z) (scalarPart g)
  simp only [scalarPart_eq_one_of_mem_gaugeGroup D hD 𝒮 h𝒮 hg, abs_one, one_mul] at a2 ⊢
  have k := hK g hg z hz
  have n1 := norm_nonneg (u.1 z)
  have n2 := norm_nonneg ((𝒮.gaugeAct t g u).1 z)
  have b1 : Cr * (‖fibreAlgebraFunction g z‖ * ‖u.1 z‖) ≤ Cr * K * ‖u.1 z‖ := by
    calc Cr * (‖fibreAlgebraFunction g z‖ * ‖u.1 z‖) ≤ Cr * (K * ‖u.1 z‖) := by gcongr
      _ = _ := by ring
  have b2 : Cl * (‖fibreAlgebraFunction g z‖ * ‖(𝒮.gaugeAct t g u).1 z‖) ≤ Cl * K * ‖(𝒮.gaugeAct t g u).1 z‖ := by
    calc Cl * (‖fibreAlgebraFunction g z‖ * ‖(𝒮.gaugeAct t g u).1 z‖) ≤ Cl * (K * ‖(𝒮.gaugeAct t g u).1 z‖) := by gcongr
      _ = _ := by ring
  nlinarith [mul_nonneg hCr0 hK0, mul_nonneg hCl0 hK0]

end MonopoleEquations.GaugeGroupL2Bounds
