import MonopoleEquations.APrioriEstimates.ConformallyRescaledSolution
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ConformalDegreeInvariance

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def interpolatedConformalFactor (S : ConformalStructureData B) (s : ℝ) : X → ℝ := fun p => Real.exp (s * S.conformalFactor p / 2)

def interpolatedStructureData (S : ConformalStructureData B) (Mp : ℝ → CompatibleMetric B) (s : ℝ) : ConformalStructureData B := ⟨Mp s, fun p => (1 - s) * S.conformalFactor p, S.cutoff, S.depth⟩

theorem contMDiff_interpolatedConformalFactor {S : ConformalStructureData B} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor) (s : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (interpolatedConformalFactor S s) :=
  (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (s * t / 2))).comp_contMDiff hf

theorem contMDiff_interpolatedStructureData_conformalFactor {S : ConformalStructureData B} (Mp : ℝ → CompatibleMetric B) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor) (s : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (interpolatedStructureData S Mp s).conformalFactor :=
  (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (1 - s) * t)).comp_contMDiff hf

theorem interpolatedConformalFactor_mul_neg (S : ConformalStructureData B) (s : ℝ) (p : X) : interpolatedConformalFactor S s p * interpolatedConformalFactor S (-s) p = 1 := by
  simp only [interpolatedConformalFactor]
  rw [← Real.exp_add]
  ring_nf
  exact Real.exp_zero

variable [Fact VariableCouplingIdentities] [Fact ExistsConformalCompatibleMetric] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (n : RepresentationSpace → RankTwoGaugeAlgebra) {S : ConformalStructureData B}
  {Mp : ℝ → CompatibleMetric B} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor)
  (hMpe : ∀ τ a, (Mp τ).frame a = (S.metric.frame a).conformalRescale (𝒜.localize (interpolatedConformalFactor S τ) a))
include hf hMpe

theorem isPerturbedSolution_interpolatedStructureData_smul (s : ℝ) {c : Configuration 𝒜 2 2 RepresentationSpace} (h : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 0 fun _ => 1) c) :
    (Mp s).IsPerturbedSolution firstRepCouplings 0 ((interpolatedStructureData S Mp s).pinnedPerturbation n 0 fun _ => 1) (smulByFunction (interpolatedConformalFactor S s) c) :=
  isPerturbedSolution_smulByFunction (S₁ := S) (S₂ := interpolatedStructureData S Mp s) n (contMDiff_interpolatedConformalFactor hf s) (fun _ => Real.exp_pos _) (hMpe s) hf
    (contMDiff_interpolatedStructureData_conformalFactor Mp hf s) (fun p => by simp only [interpolatedStructureData, interpolatedConformalFactor]; rw [← Real.exp_add]; congr 1; ring) h

theorem isPerturbedSolution_smul_of_interpolatedStructureData {s : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace} (h : (Mp s).IsPerturbedSolution firstRepCouplings 0 ((interpolatedStructureData S Mp s).pinnedPerturbation n 0 fun _ => 1) c) :
    S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 0 fun _ => 1) (smulByFunction (interpolatedConformalFactor S (-s)) c) := by
  refine isPerturbedSolution_smulByFunction (S₁ := interpolatedStructureData S Mp s) (S₂ := S) n (contMDiff_interpolatedConformalFactor hf (-s)) (fun _ => Real.exp_pos _)
    (fun a => ?_) (contMDiff_interpolatedStructureData_conformalFactor Mp hf s) hf
    (fun p => by simp only [interpolatedStructureData, interpolatedConformalFactor]; rw [← Real.exp_add]; congr 1; ring) h
  show S.metric.frame a = ((Mp s).frame a).conformalRescale _
  rw [hMpe]
  funext y
  simp only [Frame.conformalRescale, FiniteAtlas.localize, Function.comp_apply, smul_smul]
  rw [mul_comm, interpolatedConformalFactor_mul_neg, one_smul]

theorem isCompactModuliFamily_interpolatedStructureData (hcpt : S.metric.IsCompactModuli firstRepCouplings (S.pinnedPerturbation n 0 fun _ => 1) {c | S.metric.IsSmoothConfiguration c}) :
    IsCompactModuliFamily (fun s => (interpolatedStructureData S Mp s).metric) (fun _ => firstRepCouplings) (fun s => (interpolatedStructureData S Mp s).pinnedPerturbation n 0 fun _ => 1)
      {z | (interpolatedStructureData S Mp z.1).metric.IsSmoothConfiguration z.2} (Icc 0 1) := by
  have hinv : ∀ s (c : Configuration 𝒜 2 2 RepresentationSpace), smulByFunction (interpolatedConformalFactor S s) (smulByFunction (interpolatedConformalFactor S (-s)) c) = c :=
    fun s c => smulByFunction_smulByFunction_of_mul_eq_one (interpolatedConformalFactor_mul_neg S s) c
  refine ⟨fun z _ _ hz => ?_, fun z hz => ?_⟩
  · have h0 := isPerturbedSolution_smul_of_interpolatedStructureData n hf hMpe hz
    have hirr := hcpt.isIrreducible_of_isPerturbedSolution (0, smulByFunction (interpolatedConformalFactor S (-z.1)) z.2) ⟨mem_univ _, h0.1⟩ rfl h0
    have := isIrreducible_smulByFunction (M₁ := S.metric) (M₂ := Mp z.1) (u := interpolatedConformalFactor S z.1) (c := smulByFunction (interpolatedConformalFactor S (-z.1)) z.2)
      (fun _ => Real.exp_pos _) (hMpe z.1) hirr
    rw [hinv] at this
    exact this
  · set w : ℕ → ℝ × Configuration 𝒜 2 2 RepresentationSpace := fun k => (0, smulByFunction (interpolatedConformalFactor S (-(z k).1)) (z k).2) with hw
    have hw' : ∀ k, w k ∈ univ ×ˢ {c | S.metric.IsSmoothConfiguration c} ∧ (w k).1 ∈ ({0} : Set ℝ) ∧
        S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 0 fun _ => 1) (w k).2 := fun k => by
      have h0 := isPerturbedSolution_smul_of_interpolatedStructureData n hf hMpe (hz k).2.2
      exact ⟨⟨mem_univ _, h0.1⟩, rfl, h0⟩
    obtain ⟨φ, g, z₀, hφ, hg, hz₀O, -, hz₀sol, -, hconv⟩ := hcpt.exists_subseq_gauge_tendsto w hw'
    obtain ⟨s₀, hs₀, ψ, hψ, hlim⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun k => (z (φ k)).1) (fun k => (hz (φ k)).2.1)
    have h1 := isPerturbedSolution_interpolatedStructureData_smul n hf hMpe s₀ hz₀sol
    refine ⟨φ ∘ ψ, fun k => g (ψ k), (s₀, smulByFunction (interpolatedConformalFactor S s₀) z₀.2), hφ.comp hψ, fun k => hg (ψ k), h1.1,
      hs₀, h1, hlim, fun a => ?_⟩
    have hgz : ∀ m h, (Mp (z m).1).applyGauge h (z m).2 = smulByFunction (interpolatedConformalFactor S (z m).1) (S.metric.applyGauge h (w m).2) :=
      fun m h => by
        conv_lhs => rw [← hinv (z m).1 (z m).2]
        exact gaugeTransform_smulByFunction (hMpe _) h _
    have hadm := (@Fact.out AtlasPropertiesHold _) 𝒜
    have hfa : ContDiffOn ℝ ∞ (fun y : ℝ × RealFourSpace => 𝒜.localize S.conformalFactor a y.2) (univ ×ˢ 𝒜.chartTarget a) :=
      (hadm.isSmooth_localize hf a).comp contDiff_snd.contDiffOn fun y hy => hy.2
    have hF : ContDiffOn ℝ ∞ (fun y : ℝ × RealFourSpace => 𝒜.localize (interpolatedConformalFactor S y.1) a y.2) (univ ×ˢ 𝒜.chartTarget a) :=
      ((contDiff_fst.contDiffOn.mul hfa).div_const 2).exp
    have hpath : TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => 𝒜.localize (interpolatedConformalFactor S (z (φ (ψ k))).1) a) (𝒜.localize (interpolatedConformalFactor S s₀) a) :=
      ThickeningSmoothConvergence.tendstoSmoothLocally_comp_tendsto (hadm.isOpen_chartTarget a) (F := fun τ => 𝒜.localize (interpolatedConformalFactor S τ) a) hF hlim
    constructor
    · refine ThickeningSmoothConvergence.tendstoSmoothLocally_congr (tendstoSmoothLocally_smul hpath (tendstoSmoothLocally_comp_strictMono (hconv a).1 hψ))
        (.of_forall fun k y _ => ?_) (fun y _ => rfl)
      show ((Mp (z (φ (ψ k))).1).applyGauge (g (ψ k)) (z (φ (ψ k))).2).potential a y = _
      rw [hgz]
      rfl
    · refine ThickeningSmoothConvergence.tendstoSmoothLocally_congr (tendstoSmoothLocally_smul hpath (tendstoSmoothLocally_comp_strictMono (hconv a).2 hψ))
        (.of_forall fun k y _ => ?_) (fun y _ => rfl)
      show ((Mp (z (φ (ψ k))).1).applyGauge (g (ψ k)) (z (φ (ψ k))).2).matterField a y = _
      rw [hgz]
      rfl
end

end ConformalDegreeInvariance
end MonopoleEquations
