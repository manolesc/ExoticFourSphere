import MonopoleEquations.APrioriEstimates.UniformContDiffBoundFrameCoefficients
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.UniformDerivativeBounds

theorem contDiff_normCutoff (K₀ : ℝ) : ContDiff ℝ ∞ (normCutoff (V := RepresentationSpace) K₀) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem hasCompactSupport_normCutoff (K₀ : ℝ) : HasCompactSupport (normCutoff (V := RepresentationSpace) K₀) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : RepresentationSpace) √(K₀ ^ 2 + 1)) fun v hv => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hv
  have h1 : √(K₀ ^ 2 + 1) ^ 2 = K₀ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have h2 : √(K₀ ^ 2 + 1) ^ 2 < ‖v‖ ^ 2 := by
    have := Real.sqrt_nonneg (K₀ ^ 2 + 1)
    nlinarith
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem normCutoff_eq_one_of_norm_le {K₀ : ℝ} {v : RepresentationSpace} (h : ‖v‖ ≤ K₀) : normCutoff K₀ v = 1 := by
  have : ‖v‖ ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem normCutoff_groupAction {K₀ : ℝ} {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    normCutoff K₀ (bifundamentalDoubletFirstRep.groupAction g v) = normCutoff K₀ v := by
  simp only [normCutoff, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction hg]

theorem scaledMomentMap_self_eq_couplingScale (a : Fin 3) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v a = InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a v v) := by
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]

theorem contDiff_scaledMomentMap_self (a : Fin 3) : ContDiff ℝ ∞ (fun v : RepresentationSpace => bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v a) := by
  have e : (fun v : RepresentationSpace => bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v a) = fun v => InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a v v) :=
    funext fun v => scaledMomentMap_self_eq_couplingScale a v
  rw [e]
  exact (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings).contDiff.comp ((bifundamentalDoubletFirstRep.polarizedMomentMap a).contDiff.clm_apply contDiff_id)

theorem scaledMomentMap_act_eq_ad_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (a : Fin 3) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (bifundamentalDoubletFirstRep.groupAction g v) (bifundamentalDoubletFirstRep.groupAction g v) a = InfinitesimalGaugeAlgebra.adjointAction g (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v a) := by
  rw [scaledMomentMap_self_eq_couplingScale, scaledMomentMap_self_eq_couplingScale, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.polarizedMomentMap_groupAction hg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

section
variable {ι F W W' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [Fact UniformContDiffBoundClosure]

theorem uniformContDiffBound_bilinear_of_hasCompactSupport {W'' : Type} [NormedAddCommGroup W''] [NormedSpace ℝ W''] {l : Filter ι}
    {U : ι → Set RealFourSpace} {k : ℕ} {α : ι → RealFourSpace → W} (hα : UniformContDiffBound l U k α) (h : F → W') (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (B : W →L[ℝ] W' →L[ℝ] W'') :
    UniformContDiffBound l (fun n => U n ×ˢ (univ : Set F)) k (fun n z => B (α n z.1) (h z.2)) := by
  have hV : ∀ᶠ n in l, IsOpen (U n ×ˢ (univ : Set F)) := by
    filter_upwards [isOpen_of_uniformContDiffBound hα] with n hn using hn.prod isOpen_univ
  have h1 : UniformContDiffBound l (fun n => U n ×ˢ (univ : Set F)) k (fun n z => α n (ContinuousLinearMap.fst ℝ RealFourSpace F z)) :=
    uniformContDiffBound_comp_continuousLinearMap _ hα (by filter_upwards [hV] with n hn using ⟨hn, fun z hz => hz.1⟩)
  have h2 : UniformContDiffBound l (fun n => U n ×ˢ (univ : Set F)) k
      (fun _ z => h (ContinuousLinearMap.snd ℝ RealFourSpace F z)) :=
    uniformContDiffBound_comp_continuousLinearMap (O := fun _ => univ) _ (uniformContDiffBound_const_of_hasCompactSupport k h hh hc)
      (by filter_upwards [hV] with n hn using ⟨hn, fun z _ => mem_univ _⟩)
  exact uniformContDiffBound_bilinear B h1 h2

end
end MonopoleEquations.UniformDerivativeBounds
