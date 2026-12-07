import MonopoleEquations.ThinTubeGluing.LinearizedDeformationDifferenceBounds
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FrameJetLinearization
open PlanarFieldEquations DeckPeriodicTubeSolutions

instance instContinuousSMulEquationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul
instance instContinuousSMulMatterSpace : ContinuousSMul ℝ MatterSpace := IsBoundedSMul.continuousSMul

def restrictLinToSnd : (RealFourSpace × MatterSpace →L[ℝ] EquationSpace) →L[ℝ] (MatterSpace →L[ℝ] EquationSpace) :=
  (ContinuousLinearMap.compL ℝ MatterSpace (RealFourSpace × MatterSpace) EquationSpace).flip (ContinuousLinearMap.inr ℝ RealFourSpace MatterSpace)

theorem fderiv_apply_eq_restrictLinToSnd {N : RealFourSpace → MatterSpace → EquationSpace} {U : Set RealFourSpace} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ)) {x : RealFourSpace} (hx : x ∈ U) (v : MatterSpace) :
    fderiv ℝ (N x) v = restrictLinToSnd (fderiv ℝ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v)) := by
  have hU' : IsOpen (U ×ˢ (univ : Set MatterSpace)) := hU.prod isOpen_univ
  have hd : DifferentiableAt ℝ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v) := differentiableAt_of_contDiffOn_of_isOpen hN hU' ⟨hx, trivial⟩
  have h := hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)
  have h' : HasFDerivAt (N x) (fderiv ℝ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v) ∘L
      ContinuousLinearMap.inr ℝ RealFourSpace MatterSpace) v := h
  rw [h'.fderiv]
  rfl

def uncurriedEquation (N : RealFourSpace → MatterSpace → EquationSpace) (p : RealFourSpace × MatterSpace) : EquationSpace := N p.1 p.2
def fiberFDeriv (N : RealFourSpace → MatterSpace → EquationSpace) (p : RealFourSpace × MatterSpace) : MatterSpace →L[ℝ] EquationSpace := restrictLinToSnd (fderiv ℝ (uncurriedEquation N) p)
def matterGraph (c : RealFourSpace → FieldSpace) (y : RealFourSpace) : RealFourSpace × MatterSpace := (y, (c y).snd)

theorem contDiffOn_fderiv_apply_field {N : RealFourSpace → MatterSpace → EquationSpace} {U : Set RealFourSpace} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ)) {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (N y) (c y).snd) U := by
  have hO : IsOpen (U ×ˢ (univ : Set MatterSpace)) := hU.prod isOpen_univ
  have hN' : ContDiffOn ℝ ∞ (uncurriedEquation N) (U ×ˢ univ) := hN
  have hGd : ContDiffOn ℝ ∞ (fiberFDeriv N) (U ×ˢ univ) := restrictLinToSnd.contDiff.comp_contDiffOn (contDiffOn_fderiv_of_isOpen hN' hO)
  have hcs' : ContDiffOn ℝ ∞ (fun y => (c y).snd) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hg : ContDiffOn ℝ ∞ (matterGraph c) U := contDiffOn_id.prodMk hcs'
  exact (hGd.comp hg (fun y hy => ⟨hy, trivial⟩)).congr (fun y hy => fderiv_apply_eq_restrictLinToSnd hU hN hy _)

theorem contDiff_fderiv_apply_field {N₀ : RealFourSpace → MatterSpace → EquationSpace} (hN₀ : ContDiff ℝ ∞ (fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2)) {z : RealFourSpace → FieldSpace}
    (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (fun y => fderiv ℝ (N₀ y) (z y).snd) := by
  have h := contDiffOn_fderiv_apply_field isOpen_univ hN₀.contDiffOn hz.contDiffOn
  exact contDiffOn_univ.1 h

theorem exists_iteratedFDerivNormLe_fderiv_apply_sub [Fact CoverCoordinateDeckProperties] (k : ℕ) (J η : ℝ) (hη : 0 < η) (N₀ : RealFourSpace → MatterSpace → EquationSpace) (z : RealFourSpace → FieldSpace)
    (hN₀ : ContDiff ℝ ∞ (fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2)) (hz : ContDiff ℝ ∞ z) :
    ∃ θ > 0, ∀ (ρ : ℝ) (N : RealFourSpace → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace), J < ρ →
    ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (tube ρ ×ˢ univ) → ContDiffOn ℝ ∞ c (tube ρ) →
    (∀ x ∈ box 4 J, ∀ v : MatterSpace, IteratedFDerivNormLe (fun p : RealFourSpace × MatterSpace => N p.1 p.2 - N₀ p.1 p.2) (x, v) (k + 1) θ) →
    (∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => c y - z y) x k θ) →
    ∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => fderiv ℝ (N y) (c y).snd - fderiv ℝ (N₀ y) (z y).snd) x k η := by
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hTT, hbox, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hN₀' : ContDiff ℝ ∞ (uncurriedEquation N₀) := hN₀
  have hGd0 : ContDiff ℝ ∞ (fiberFDeriv N₀) := restrictLinToSnd.contDiff.comp (contDiff_fderiv hN₀')
  have hzs : ContDiff ℝ ∞ (fun y => (z y).snd) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hz
  have hg0 : ContDiff ℝ ∞ (matterGraph z) := contDiff_id.prodMk hzs
  have hK : IsCompact (box 4 J) := (hbox 4 J).1
  have hK' : IsCompact (matterGraph z '' box 4 J) := hK.image hg0.continuous
  obtain ⟨B0, hB00, hB0⟩ := exists_iteratedFDerivNormLe_of_isCompact hg0 hK k
  obtain ⟨cst, hcst⟩ : ∃ cst, cst = ‖ContinuousLinearMap.inr ℝ RealFourSpace MatterSpace‖ * ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ := ⟨_, rfl⟩
  have hcst0 : 0 ≤ cst := by rw [hcst]; positivity
  obtain ⟨θ2, hθ2, hcs⟩ := exists_pos_iteratedFDerivNormLe_comp_sub (E := RealFourSpace) k (MatterSpace →L[ℝ] EquationSpace) (fiberFDeriv N₀) univ (matterGraph z '' box 4 J) isOpen_univ
    hK' (subset_univ _) hGd0.contDiffOn (B0 + cst) (η / 2) (by positivity)
  obtain ⟨D, hD⟩ : ∃ D, D = B0 + cst + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  obtain ⟨nL, hnL⟩ : ∃ nL, nL = ‖restrictLinToSnd‖ := ⟨_, rfl⟩
  have hnL0 : 0 ≤ nL := by rw [hnL]; positivity
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = (k.factorial : ℝ) * nL * D ^ k := ⟨_, rfl⟩
  have ha1p : 0 ≤ a1 := by rw [ha1]; positivity
  refine ⟨min 1 (min (θ2 / (cst + 1)) (η / 2 / (a1 + 1))), by positivity, ?_⟩
  intro ρ N c hJ hN hc hrhs hcz x hx
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 (min (θ2 / (cst + 1)) (η / 2 / (a1 + 1))) := ⟨_, rfl⟩
  rw [← hθ] at hrhs hcz
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθa : θ ≤ θ2 / (cst + 1) := hθ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hθb : θ ≤ η / 2 / (a1 + 1) := hθ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hθ1 : θ ≤ 1 := hθ ▸ min_le_left _ _
  have hcθ : cst * θ ≤ θ2 :=
    (mul_le_mul_of_nonneg_left hθa hcst0).trans (mul_div_add_one_le hcst0 hθ2.le)
  have haθ : a1 * θ ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left hθb ha1p).trans (mul_div_add_one_le ha1p (by positivity))
  have hU := (hTT ρ).1
  have hxU := mem_tube_of_mem_box hJ hx
  have hn := hU.mem_nhds hxU
  have hO : IsOpen (tube ρ ×ˢ (univ : Set MatterSpace)) := hU.prod isOpen_univ
  have hN' : ContDiffOn ℝ ∞ (uncurriedEquation N) (tube ρ ×ˢ univ) := hN
  have hGd : ContDiffOn ℝ ∞ (fiberFDeriv N) (tube ρ ×ˢ univ) := restrictLinToSnd.contDiff.comp_contDiffOn (contDiffOn_fderiv_of_isOpen hN' hO)
  have hcs' : ContDiffOn ℝ ∞ (fun y => (c y).snd) (tube ρ) :=
    (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hg : ContDiffOn ℝ ∞ (matterGraph c) (tube ρ) := contDiffOn_id.prodMk hcs'
  have hgm : MapsTo (matterGraph c) (tube ρ) (tube ρ ×ˢ univ) := fun y hy => ⟨hy, trivial⟩
  have hgd : IteratedFDerivNormLe (fun y => matterGraph c y - matterGraph z y) x k (cst * θ) := by
    have h1 := iteratedFDerivNormLe_continuousLinearMap_comp (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) ((hc.sub hz.contDiffOn).contDiffAt hn) (hcz x hx)
    have h2 := iteratedFDerivNormLe_continuousLinearMap_comp (ContinuousLinearMap.inr ℝ RealFourSpace MatterSpace)
      ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.contDiffAt.comp x ((hc.sub hz.contDiffOn).contDiffAt hn)) h1
    refine iteratedFDerivNormLe_congr (Filter.Eventually.of_forall fun y => ?_) (h2.mono le_rfl (le_of_eq (by rw [hcst]; ring)))
    simp [matterGraph, orthogonalSumSnd]
  have hJg0 : IteratedFDerivNormLe (matterGraph z) x k (B0 + cst) := (hB0 x hx).mono le_rfl (by linarith)
  have hJg : IteratedFDerivNormLe (matterGraph c) x k (B0 + cst) := by
    have h := iteratedFDerivNormLe_add hg0.contDiffAt ((hg.sub hg0.contDiffOn).contDiffAt hn) (hB0 x hx) hgd
    refine iteratedFDerivNormLe_congr (Filter.Eventually.of_forall fun y => ?_) (h.mono le_rfl ?_)
    · simp
    · nlinarith
  have Pdiff : IteratedFDerivNormLe (fun y => fiberFDeriv N₀ (matterGraph c y) - fiberFDeriv N₀ (matterGraph z y)) x k (η / 2) :=
    hcs (matterGraph c) (matterGraph z) (tube ρ) x hU hxU hg hg0.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _) ⟨x, hx, rfl⟩
      hJg hJg0 (hgd.mono le_rfl hcθ)
  have hGG : ContDiffOn ℝ ∞ (fun p => fiberFDeriv N p - fiberFDeriv N₀ p) (tube ρ ×ˢ univ) := hGd.sub hGd0.contDiffOn
  have hC : IteratedFDerivNormLe (fun p => fiberFDeriv N p - fiberFDeriv N₀ p) (matterGraph c x) k (nL * θ) := by
    rw [hnL]
    have hgx : matterGraph c x ∈ tube ρ ×ˢ (univ : Set MatterSpace) := hgm hxU
    have hnp := hO.mem_nhds hgx
    have hdiff : ContDiffOn ℝ ∞ (fun p => uncurriedEquation N p - uncurriedEquation N₀ p) (tube ρ ×ˢ univ) := hN'.sub hN₀'.contDiffOn
    have h1 := iteratedFDerivNormLe_continuousLinearMap_comp restrictLinToSnd ((contDiffOn_fderiv_of_isOpen hdiff hO).contDiffAt hnp) (iteratedFDerivNormLe_fderiv (hrhs x hx (c x).snd))
    refine iteratedFDerivNormLe_congr ?_ h1
    filter_upwards [hnp] with p hp
    simp only [fiberFDeriv, ← map_sub]
    congr 1
    exact fderiv_fun_sub (differentiableAt_of_contDiffOn_of_isOpen hN' hO hp) (hN₀'.differentiable (by simp) p)
  have P1 := iteratedFDerivNormLe_comp hO hU hxU hGG hg hgm hC hD1 (hJg.mono le_rfl (by linarith))
  have c1 : ContDiffAt ℝ ∞ (fun y => fiberFDeriv N (matterGraph c y) - fiberFDeriv N₀ (matterGraph c y)) x := (hGG.comp hg hgm).contDiffAt hn
  have c2 : ContDiffAt ℝ ∞ (fun y => fiberFDeriv N₀ (matterGraph c y) - fiberFDeriv N₀ (matterGraph z y)) x :=
    ((hGd0.comp_contDiffOn hg).sub (hGd0.comp hg0).contDiffOn).contDiffAt hn
  have P := iteratedFDerivNormLe_add c1 c2 P1 Pdiff
  refine iteratedFDerivNormLe_congr ?_ (P.mono le_rfl ?_)
  · filter_upwards [hn] with y hy
    rw [fderiv_apply_eq_restrictLinToSnd hU hN hy, fderiv_apply_eq_restrictLinToSnd isOpen_univ hN₀.contDiffOn (mem_univ y)]
    simp only [fiberFDeriv, matterGraph, uncurriedEquation]
    abel
  · have e1 : (k.factorial : ℝ) * (nL * θ) * D ^ k = a1 * θ := by rw [ha1]; ring
    linarith

end FrameJetLinearization
end MonopoleEquations
