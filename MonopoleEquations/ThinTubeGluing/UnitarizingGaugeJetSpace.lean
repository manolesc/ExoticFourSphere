import MonopoleEquations.ThinTubeGluing.UnitaryGaugeDefect
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval FrameJetLinearization

abbrev OneJetSpace : Type := RealFourSpace × FieldSpace × (RealFourSpace →L[ℝ] FieldSpace)

theorem quaternion_star_smul (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨quaternion_star_smul⟩

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff

theorem exists_iteratedFDerivNormLe_of_isCompact {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : RealFourSpace → W} (hF : ContDiff ℝ ∞ F)
    {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, IteratedFDerivNormLe F x k C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x =>
    ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i F x‖)
    (continuous_finset_sum _ (fun i _ => (hF.continuous_iteratedFDeriv (natCast_le_infty i)).norm)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx i hi => ?_⟩
  have h1 := hC x hx
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖iteratedFDeriv ℝ i F x‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i F x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i F x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  exact h2.trans ((le_abs_self _).trans (h1.trans (le_max_left _ _)))

theorem contDiff_fderiv {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2

def projBasePoint : OneJetSpace →L[ℝ] RealFourSpace := ContinuousLinearMap.fst ℝ RealFourSpace (FieldSpace × (RealFourSpace →L[ℝ] FieldSpace))
def jetValueProj : OneJetSpace →L[ℝ] FieldSpace := (ContinuousLinearMap.fst ℝ FieldSpace (RealFourSpace →L[ℝ] FieldSpace)).comp
  (ContinuousLinearMap.snd ℝ RealFourSpace (FieldSpace × (RealFourSpace →L[ℝ] FieldSpace)))
def jetDerivProj : OneJetSpace →L[ℝ] (RealFourSpace →L[ℝ] FieldSpace) := (ContinuousLinearMap.snd ℝ FieldSpace (RealFourSpace →L[ℝ] FieldSpace)).comp
  (ContinuousLinearMap.snd ℝ RealFourSpace (FieldSpace × (RealFourSpace →L[ℝ] FieldSpace)))

theorem snd_eq_orthogonalSumSnd (v : FieldSpace) : v.snd = orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace v := rfl
theorem fst_eq_orthogonalSumFst (v : FieldSpace) : v.fst = orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace v := rfl

def gaugeTransformedFieldOfJet (R : ℝ) (y : Fin 4 → ℝ) (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) (q : OneJetSpace) : FieldSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i => InfinitesimalGaugeAlgebra.adjointAction (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)) (q.2.1.fst i) -
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (unitarizingGroupMap R y Ze) (q.1, q.2.1.snd) (branchedCoverMetric.orthonormalFrame.basisVector i q.1, (q.2.2 (branchedCoverMetric.orthonormalFrame.basisVector i q.1)).snd) *
      star (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)))), bifundamentalDoubletFirstRep.groupAction (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)) q.2.1.snd)

def jetDomain (R δ₂ : ℝ) (y : Fin 4 → ℝ) : Set OneJetSpace := {q | (q.1, q.2.1.snd) ∈ unitarizingDomain R δ₂ y}

theorem contDiff_basePoint_matterPart : ContDiff ℝ ∞ (fun q : OneJetSpace => (q.1, q.2.1.snd)) :=
  contDiff_fst.prodMk ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp (contDiff_fst.comp contDiff_snd))

section
variable [Fact CoverCoordinateDeckProperties] {R δ₁ δ₂ : ℝ} {y : Fin 4 → ℝ} {Ze : RealFourSpace × MatterSpace → GaugeAlgebra}

theorem isOpen_jetDomain (hR : 3 ≤ R) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}) : IsOpen (jetDomain R δ₂ y) :=
  (isOpen_unitarizingDomain hR hsd).preimage contDiff_basePoint_matterPart.continuous

theorem contDiffOn_gaugeTransformedFieldOfJet [Fact NormalizedOneAddIsGaugeChart] (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) : ContDiffOn ℝ ∞ (gaugeTransformedFieldOfJet R y Ze) (jetDomain R δ₂ y) := by
  have hP := contDiffOn_unitarizingGroupMap hR hδ hsd hZe
  have hDP := contDiffOn_fderiv_of_isOpen hP (isOpen_unitarizingDomain hR hsd)
  have hmaps : MapsTo (fun q : OneJetSpace => (q.1, q.2.1.snd)) (jetDomain R δ₂ y) (unitarizingDomain R δ₂ y) := fun q hq => hq
  have h1 : ContDiffOn ℝ ∞ (fun q : OneJetSpace => unitarizingGroupMap R y Ze (q.1, q.2.1.snd)) (jetDomain R δ₂ y) :=
    hP.comp contDiff_basePoint_matterPart.contDiffOn hmaps
  have h2 : ContDiffOn ℝ ∞ (fun q : OneJetSpace => fderiv ℝ (unitarizingGroupMap R y Ze) (q.1, q.2.1.snd)) (jetDomain R δ₂ y) :=
    hDP.comp contDiff_basePoint_matterPart.contDiffOn hmaps
  have hwf : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 branchedCoverMetric_orthonormalFrame_isSmoothOn.contDiffOn
  have hv : ∀ i, ContDiff ℝ ∞ (fun q : OneJetSpace => branchedCoverMetric.orthonormalFrame.basisVector i q.1) := fun i =>
    (hwf.comp contDiff_fst).clm_apply contDiff_const
  have hsnd : ContDiff ℝ ∞ (fun q : OneJetSpace => q.2.1.snd) :=
    (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hA : ContDiffOn ℝ ∞ (fun q : OneJetSpace => bifundamentalDoubletFirstRep.groupAction (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)) q.2.1.snd) (jetDomain R δ₂ y) :=
    (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn h1).clm_apply hsnd.contDiffOn
  have hT : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun q : OneJetSpace => InfinitesimalGaugeAlgebra.adjointAction (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)) (q.2.1.fst i) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (unitarizingGroupMap R y Ze) (q.1, q.2.1.snd) (branchedCoverMetric.orthonormalFrame.basisVector i q.1, (q.2.2 (branchedCoverMetric.orthonormalFrame.basisVector i q.1)).snd) *
        star (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)))) (jetDomain R δ₂ y) := by
    intro i
    refine ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn h1).clm_apply ?_).sub (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn ?_)
    · exact ((PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i).contDiff.comp
        ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp jetValueProj.contDiff)).contDiffOn
    · refine (h2.clm_apply ?_).mul (contDiff_star.comp_contDiffOn h1)
      exact ((hv i).prodMk ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp
        (jetDerivProj.contDiff.clm_apply (hv i)))).contDiffOn
  have hPi : ContDiffOn ℝ ∞ (fun q : OneJetSpace => (WithLp.toLp 2 (fun i => InfinitesimalGaugeAlgebra.adjointAction (unitarizingGroupMap R y Ze (q.1, q.2.1.snd))
      (q.2.1.fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (unitarizingGroupMap R y Ze) (q.1, q.2.1.snd)
        (branchedCoverMetric.orthonormalFrame.basisVector i q.1, (q.2.2 (branchedCoverMetric.orthonormalFrame.basisVector i q.1)).snd) * star (unitarizingGroupMap R y Ze (q.1, q.2.1.snd)))) : CotangentTensor GaugeAlgebra))
      (jetDomain R δ₂ y) :=
    PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.2 hT)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn (hPi.prodMk hA)

theorem fieldGaugeTransform_eq_gaugeTransformedFieldOfJet [Fact NormalizedOneAddIsGaugeChart] (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) {c : RealFourSpace → FieldSpace} {x : RealFourSpace}
    (hc : DifferentiableAt ℝ c x) (hx : (x, (c x).snd) ∈ unitarizingDomain R δ₂ y) :
    fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun z => unitarizingGroupMap R y Ze (z, (c z).snd)) c x = gaugeTransformedFieldOfJet R y Ze (x, c x, fderiv ℝ c x) := by
  have hP : DifferentiableAt ℝ (unitarizingGroupMap R y Ze) (x, (c x).snd) := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_unitarizingGroupMap hR hδ hsd hZe) (isOpen_unitarizingDomain hR hsd) hx
  have hs0 := (hasFDerivAt_id x).prodMk ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).hasFDerivAt.comp x hc.hasFDerivAt)
  have hs : HasFDerivAt (fun z => (z, (c z).snd))
      ((ContinuousLinearMap.id ℝ RealFourSpace).prod ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).comp (fderiv ℝ c x))) x := hs0
  have h3 : HasFDerivAt (unitarizingGroupMap R y Ze ∘ fun z => (z, (c z).snd)) ((fderiv ℝ (unitarizingGroupMap R y Ze) (x, (c x).snd)).comp
        ((ContinuousLinearMap.id ℝ RealFourSpace).prod ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).comp (fderiv ℝ c x)))) x :=
    HasFDerivAt.comp x hP.hasFDerivAt hs
  have hd : fderiv ℝ (fun z => unitarizingGroupMap R y Ze (z, (c z).snd)) x =
      (fderiv ℝ (unitarizingGroupMap R y Ze) (x, (c x).snd)).comp
        ((ContinuousLinearMap.id ℝ RealFourSpace).prod ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).comp (fderiv ℝ c x))) :=
    h3.fderiv
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, potentialPart, hd]
  rfl

theorem gaugeTransformedFieldOfJet_eq_self [Fact NormalizedOneAddIsGaugeChart] (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) {z : RealFourSpace → FieldSpace} (hz : Differentiable ℝ z)
    (hz0 : ∀ x, unitarizingGroupMap R y Ze (x, (z x).snd) = 1) (hzD : ∀ x, (x, (z x).snd) ∈ unitarizingDomain R δ₂ y) (x : RealFourSpace) :
    gaugeTransformedFieldOfJet R y Ze (x, z x, fderiv ℝ z x) = z x := by
  rw [← fieldGaugeTransform_eq_gaugeTransformedFieldOfJet hR hδ hsd hZe (hz x) (hzD x)]
  have : (fun w => unitarizingGroupMap R y Ze (w, (z w).snd)) = fun _ => 1 := funext hz0
  rw [this, fieldGaugeTransform_one]

def jetValueInclusion : FieldSpace →L[ℝ] OneJetSpace := ContinuousLinearMap.inr ℝ RealFourSpace _ ∘L ContinuousLinearMap.inl ℝ FieldSpace (RealFourSpace →L[ℝ] FieldSpace)
def jetDerivInclusion : (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] OneJetSpace := ContinuousLinearMap.inr ℝ RealFourSpace _ ∘L ContinuousLinearMap.inr ℝ FieldSpace (RealFourSpace →L[ℝ] FieldSpace)

set_option maxHeartbeats 1600000 in
theorem exists_iteratedFDerivNormLe_fieldGaugeTransform_sub [Fact NormalizedOneAddIsGaugeChart] (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) {z : RealFourSpace → FieldSpace} (hz : ContDiff ℝ ∞ z)
    (hz0 : ∀ x, unitarizingGroupMap R y Ze (x, (z x).snd) = 1) (hzD : ∀ x, (x, (z x).snd) ∈ unitarizingDomain R δ₂ y)
    (k : ℕ) (J θ' : ℝ) (hθ' : 0 < θ') :
    ∃ θ > 0, ∀ (c : RealFourSpace → FieldSpace) (U : Set RealFourSpace), IsOpen U → ContDiffOn ℝ ∞ c U →
      (∀ x ∈ U, (x, (c x).snd) ∈ unitarizingDomain R δ₂ y) → ∀ x ∈ U, x ∈ box 4 J → IteratedFDerivNormLe (fun w => c w - z w) x (k + 1) θ →
      IteratedFDerivNormLe (fun w => fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun w => unitarizingGroupMap R y Ze (w, (c w).snd)) c w - z w) x k θ' := by
  obtain ⟨f0, hf0d⟩ : ∃ f0 : RealFourSpace → OneJetSpace, f0 = fun x => (x, z x, fderiv ℝ z x) := ⟨_, rfl⟩
  have hf0 : ContDiff ℝ ∞ f0 := by rw [hf0d]; exact contDiff_id.prodMk (hz.prodMk (contDiff_fderiv hz))
  have hKc : IsCompact (f0 '' box 4 J) := (isCompact_box 4 J).image hf0.continuous
  have hKO : f0 '' box 4 J ⊆ jetDomain R δ₂ y := by rintro _ ⟨x, -, rfl⟩; rw [hf0d]; exact hzD x
  obtain ⟨B0, hB0, hB⟩ := exists_iteratedFDerivNormLe_of_isCompact hf0 (isCompact_box 4 J) k
  obtain ⟨θ1, hθ1, hcs⟩ := exists_pos_iteratedFDerivNormLe_comp_sub (E := RealFourSpace) (W := OneJetSpace) k FieldSpace (gaugeTransformedFieldOfJet R y Ze) (jetDomain R δ₂ y) (f0 '' box 4 J)
    (isOpen_jetDomain hR hsd) hKc hKO (contDiffOn_gaugeTransformedFieldOfJet hR hδ hsd hZe) (B0 + 1) θ' hθ'
  set Cd := ‖jetValueInclusion‖ + ‖jetDerivInclusion‖ with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  refine ⟨min 1 θ1 / (Cd + 1), by positivity, ?_⟩
  intro c U hU hc hD x hxU hxb hJ
  have hn := hU.mem_nhds hxU
  obtain ⟨f, hfd⟩ : ∃ f : RealFourSpace → OneJetSpace, f = fun x => (x, c x, fderiv ℝ c x) := ⟨_, rfl⟩
  have hDc := contDiffOn_fderiv_of_isOpen hc hU
  have hf : ContDiffOn ℝ ∞ f U := by rw [hfd]; exact contDiffOn_id.prodMk (hc.prodMk hDc)
  have hθle : Cd * (min 1 θ1 / (Cd + 1)) ≤ min 1 θ1 := by
    rw [mul_div_assoc']; rw [div_le_iff₀ (by positivity)]
    nlinarith [min_le_left (1 : ℝ) θ1, lt_min (zero_lt_one) hθ1]
  have hdd : fderiv ℝ (fun w => c w - z w) =ᶠ[𝓝 x] fun w => fderiv ℝ c w - fderiv ℝ z w := by
    filter_upwards [hn] with w hw
    exact fderiv_fun_sub (differentiableAt_of_contDiffOn_of_isOpen hc hU hw) (hz.differentiable (by simp) w)
  have J2 := iteratedFDerivNormLe_continuousLinearMap_comp jetValueInclusion ((hc.sub hz.contDiffOn).contDiffAt hn) (hJ.mono (k' := k) (by omega) le_rfl)
  have J3 := iteratedFDerivNormLe_continuousLinearMap_comp jetDerivInclusion ((hDc.sub (contDiff_fderiv hz).contDiffOn).contDiffAt hn) (iteratedFDerivNormLe_congr hdd (iteratedFDerivNormLe_fderiv hJ))
  have c2 : ContDiffAt ℝ ∞ (fun w => jetValueInclusion (c w - z w)) x :=
    jetValueInclusion.contDiff.contDiffAt.comp x ((hc.sub hz.contDiffOn).contDiffAt hn)
  have c3 : ContDiffAt ℝ ∞ (fun w => jetDerivInclusion (fderiv ℝ c w - fderiv ℝ z w)) x :=
    jetDerivInclusion.contDiff.contDiffAt.comp x ((hDc.sub (contDiff_fderiv hz).contDiffOn).contDiffAt hn)
  have Jd0 := iteratedFDerivNormLe_add c2 c3 J2 J3
  have heq : (fun w => jetValueInclusion (c w - z w) + jetDerivInclusion (fderiv ℝ c w - fderiv ℝ z w)) = fun w => f w - f0 w := by
    funext w
    rw [hfd, hf0d]
    simp [jetValueInclusion, jetDerivInclusion]
  rw [heq] at Jd0
  have Jd : IteratedFDerivNormLe (fun w => f w - f0 w) x k (min 1 θ1) :=
    Jd0.mono le_rfl (le_of_eq_of_le (by rw [hCd]; ring) hθle)
  have Jf : IteratedFDerivNormLe f x k (B0 + 1) := by
    have h := iteratedFDerivNormLe_add (hf0.contDiffAt) ((hf.sub hf0.contDiffOn).contDiffAt hn) (hB x hxb)
      (Jd.mono le_rfl (min_le_left _ _))
    have e : (fun w => f0 w + (f w - f0 w)) = f := by funext w; exact add_sub_cancel (f0 w) (f w)
    rw [e] at h; exact h
  have Jf0 : IteratedFDerivNormLe f0 x k (B0 + 1) := (hB x hxb).mono le_rfl (by linarith)
  have H := hcs f f0 U x hU hxU hf hf0.contDiffOn (fun w hw => by rw [hfd]; exact hD w hw)
    (fun w _ => by rw [hf0d]; exact hzD w) ⟨x, hxb, rfl⟩
    Jf Jf0 (Jd.mono le_rfl (min_le_right _ _))
  refine iteratedFDerivNormLe_congr ?_ H
  filter_upwards [hn] with w hw
  rw [hfd, hf0d]
  dsimp only
  rw [fieldGaugeTransform_eq_gaugeTransformedFieldOfJet hR hδ hsd hZe (differentiableAt_of_contDiffOn_of_isOpen hc hU hw) (hD w hw), gaugeTransformedFieldOfJet_eq_self hR hδ hsd hZe (hz.differentiable (by simp)) hz0 hzD w]

end

end UnitarizingGaugeMap
end MonopoleEquations
