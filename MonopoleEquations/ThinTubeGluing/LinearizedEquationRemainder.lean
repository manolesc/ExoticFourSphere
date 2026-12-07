import MonopoleEquations.ThinTubeGluing.UnitaryGaugeQuadraticBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SliceEquationEstimates
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem norm_sub_sub_fderiv_le_of_prod_iteratedFDeriv_le {E4 W Eqv : Type*} [NormedAddCommGroup E4] [NormedSpace ℝ E4] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Eqv] [NormedSpace ℝ Eqv] {T : Set E4} {N : E4 → W → Eqv}
    (hopen : IsOpen T)
    (hsm : ContDiffOn ℝ ∞ (fun p : E4 × W => N p.1 p.2) (T ×ˢ univ)) {x : E4} (hx : x ∈ T) {C : ℝ}
    (hC : ∀ w, ‖iteratedFDeriv ℝ 2 (fun p : E4 × W => N p.1 p.2) (x, w)‖ ≤ C) (Φ φ : W) :
    ‖N x (Φ + φ) - N x Φ - fderiv ℝ (N x) Φ φ‖ ≤ C * ‖φ‖ ^ 2 := by
  have hso : IsOpen (T ×ˢ (univ : Set W)) := hopen.prod isOpen_univ
  have hF2 : ContDiffOn ℝ 2 (fun p : E4 × W => N p.1 p.2) (T ×ˢ univ) :=
    hsm.of_le (WithTop.coe_le_coe.2 le_top)
  have hfst : ∀ p ∈ segment ℝ (x, Φ) ((x, Φ) + ((0 : E4), φ)), p.1 = x := by
    intro p hp
    rw [segment_eq_image'] at hp
    obtain ⟨t, -, rfl⟩ := hp
    simp
  have hseg : segment ℝ (x, Φ) ((x, Φ) + ((0 : E4), φ)) ⊆ T ×ˢ univ :=
    fun p hp => ⟨by rw [hfst p hp]; exact hx, trivial⟩
  have hT := norm_sub_sub_fderiv_le_of_segment hso hF2 hseg (C := C) (fun p hp => by
    have : p = (x, p.2) := Prod.ext (hfst p hp) rfl
    rw [this]; exact hC _)
  have hD : fderiv ℝ (N x) Φ φ = fderiv ℝ (fun p : E4 × W => N p.1 p.2) (x, Φ) ((0 : E4), φ) := by
    have hFd : DifferentiableAt ℝ (fun p : E4 × W => N p.1 p.2) (x, Φ) :=
      (hF2.differentiableOn (by norm_num) _ ⟨hx, trivial⟩).differentiableAt
        (hso.mem_nhds ⟨hx, trivial⟩)
    have hi : HasFDerivAt (fun w : W => (x, w)) (ContinuousLinearMap.inr ℝ E4 W) Φ :=
      hasFDerivAt_prodMk_right x Φ
    have key : HasFDerivAt (N x) ((fderiv ℝ (fun p : E4 × W => N p.1 p.2) (x, Φ)).comp
        (ContinuousLinearMap.inr ℝ E4 W)) Φ := hFd.hasFDerivAt.comp Φ hi
    rw [key.fderiv]
    rfl
  have hn : ‖((0 : E4), φ)‖ = ‖φ‖ := by simp [Prod.norm_def]
  simp only [Prod.mk_add_mk, add_zero] at hT
  rw [hD, ← hn]
  exact hT

theorem linearizedEquations_eq_remainder_sub_quadraticPart (hOp : DeformationOperatorCalculus) {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} (hsme : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ))
    (hsm : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (tube ρ ×ˢ univ))
    (heqv : ∀ x ∈ tube ρ, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v))
    (hc : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) c) (hcv : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) (c + v)) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    periodicLinearizedEquations branchedCoverMetric.orthonormalFrame N c v x = (N x ((c x).snd + (v x).snd) - N x (c x).snd - fderiv ℝ (N x) (c x).snd (v x).snd)
      - bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x) := by
  have hv : ContDiffOn ℝ ∞ v (tube ρ) := by
    have := hcv.1.sub hc.1
    simpa using this
  obtain ⟨-, hop⟩ := hOp
  obtain ⟨-, -, -, hT, -, -⟩ := hop branchedCoverMetric.orthonormalFrame (tube ρ) N c hsme hsm hc.1 heqv
  obtain ⟨-, h1, h2, -⟩ := ((hT v hv).2.2.2 x hx)
  have e1 := hcv.2 x hx
  have e0 := hc.2 x hx
  simp only [Pi.add_apply, WithLp.add_snd] at e1
  rw [h2]
  have h3 : periodicLinearizedEquations branchedCoverMetric.orthonormalFrame 0 c v x = periodicFieldEquations branchedCoverMetric.orthonormalFrame (c + v) x - periodicFieldEquations branchedCoverMetric.orthonormalFrame c x - bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x) := by
    rw [h1]; abel
  rw [h3, e1, e0]; abel

theorem sq_norm_deformationOperator_eq_sq_norm_linearizedEquations (hOp : DeformationOperatorCalculus) {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {ξ : RealFourSpace → GaugeAlgebra}
    (hsme : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ))
    (hsm : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (tube ρ ×ˢ univ))
    (heqv : ∀ x ∈ tube ρ, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v))
    (hc : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) c) (hv : ContDiffOn ℝ ∞ v (tube ρ)) (hξ : ContDiffOn ℝ ∞ ξ (tube ρ))
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hgf : balancedGaugeCondition branchedCoverMetric.orthonormalFrame c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x = 0) :
    ‖deformationOperator branchedCoverMetric.orthonormalFrame N c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x‖ ^ 2 = ‖periodicLinearizedEquations branchedCoverMetric.orthonormalFrame N c v x‖ ^ 2 := by
  obtain ⟨-, hop⟩ := hOp
  obtain ⟨-, -, -, hT, hI, -⟩ := hop branchedCoverMetric.orthonormalFrame (tube ρ) N c hsme hsm hc.1 heqv
  obtain ⟨hIs, hI0⟩ := hI ξ hξ
  have hlin := ((hT _ hIs).2.2.2 x hx).2.2.2 (fun _ => (-1 : ℝ)) v contDiffOn_const hv
  have hfun : (fun y => (fun _ => (-1 : ℝ)) y • infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ y + v y) = v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ := by
    funext y; simp [sub_eq_neg_add]
  rw [hfun] at hlin
  have hd : ∀ i, branchedCoverMetric.orthonormalFrame.directionalDeriv i (fun _ => (-1 : ℝ)) x = 0 := fun i => by simp [Frame.directionalDeriv]
  simp only [hd, zero_smul, Finset.sum_const_zero, add_zero] at hlin
  have hz := hI0 hc x hx
  have hsnd := congrArg WithLp.snd hlin
  have hfs := congrArg (fun w => (WithLp.fst w).snd) hlin
  simp [deformationOperator, hz] at hsnd hfs
  have e1 := ((hT (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) (hv.sub hIs)).2.2.2 x hx).1
  rw [e1, hgf, WithLp.prod_norm_sq_eq_of_L2 (periodicLinearizedEquations branchedCoverMetric.orthonormalFrame N c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x),
    WithLp.prod_norm_sq_eq_of_L2 (periodicLinearizedEquations branchedCoverMetric.orthonormalFrame N c v x), hsnd, hfs]
  simp

end SliceEquationEstimates
end MonopoleEquations
