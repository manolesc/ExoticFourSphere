import MonopoleEquations.ThinTubeGluing.CurrentPairingEquivariance
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem withLp_prod_ext {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] {a b : WithLp 2 (W × W')}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem scaledMomentMap_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v w : MatterSpace) (a : Fin 3) :
    bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (bifundamentalDoubletFirstRep.groupAction g v) (bifundamentalDoubletFirstRep.groupAction g w) a = InfinitesimalGaugeAlgebra.adjointAction g (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w a) := by
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_groupAction hg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem quaternionMul_groupAction_comm (g : GaugeAmbientAlgebra 2 2) (p : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul p v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g p); simpa using this.symm

theorem equationRhs_fst (n : RepresentationSpace → RankTwoGaugeAlgebra) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace) (v : MatterSpace) (a : Fin 3) :
    (equationRhs n e f ρ lam x v).fst a = curvatureEquationRhs n e f ρ lam a (x, v) := rfl

theorem equationRhs_snd (n : RepresentationSpace → RankTwoGaugeAlgebra) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace) (v : MatterSpace) :
    (equationRhs n e f ρ lam x v).snd = chiralEquationRhs e f ρ (x, v) := rfl

theorem equationRhs_groupAction {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace)
    {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    equationRhs n e f ρ lam x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) (equationRhs n e f ρ lam x v) := by
  refine withLp_prod_ext ?_ ?_
  · refine piLp_ext fun a => ?_
    rw [equationSymmetryAction_one_one_fst, equationRhs_fst, equationRhs_fst]
    simp only [curvatureEquationRhs, scaledMomentMap_groupAction hg, hT.apply_groupAction g hg, map_add, map_smul]
  · rw [equationSymmetryAction_one_one_snd, equationRhs_snd, equationRhs_snd]
    simp only [chiralEquationRhs, map_add, map_smul, map_sum, groupAction_symbol_comm, quaternionMul_groupAction_comm]

theorem chiralEquationRhs_add (e : Frame) (f ρ : RealFourSpace → ℝ) (x : RealFourSpace) (v w : MatterSpace) :
    chiralEquationRhs e f ρ (x, v + w) = chiralEquationRhs e f ρ (x, v) + chiralEquationRhs e f ρ (x, w) := by
  simp only [chiralEquationRhs, map_add, smul_add, Finset.sum_add_distrib]; abel

theorem chiralEquationRhs_smul (e : Frame) (f ρ : RealFourSpace → ℝ) (x : RealFourSpace) (s : ℝ) (v : MatterSpace) :
    chiralEquationRhs e f ρ (x, s • v) = s • chiralEquationRhs e f ρ (x, v) := by
  simp only [chiralEquationRhs, map_smul, smul_add, Finset.smul_sum, smul_comm s]

theorem contDiff_equationRhs {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace) :
    ContDiff ℝ ∞ (equationRhs n e f ρ lam x) := by
  have hn := hT.contDiff
  unfold equationRhs curvatureEquationRhs chiralEquationRhs QuaternionicRepresentation.scaledMomentMap
  refine WithLp.contDiff_toLp.comp (ContDiff.prodMk ?_ ?_)
  · refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun a => ?_)
    dsimp only
    fun_prop
  · dsimp only
    fun_prop

theorem apply_basePoint_add_eq_diagonalImagUnit {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {ψ : RepresentationSpace} (hψ : ψ ∈ normalSlice) (hs : ‖ψ‖ < δ₀) :
    n (firstRepBasePointAtOne + ψ) = diagonalImagUnit := (hT.apply_seed_add_of_mem_normalSlice ψ hψ hs).1

theorem add_mem_normalSlice {φ ψ : RepresentationSpace} (hφ : φ ∈ normalSlice) (hψ : ψ ∈ normalSlice) : φ + ψ ∈ normalSlice := fun ξ => by
  rw [inner_add_right, hφ ξ, hψ ξ, add_zero]

theorem smul_mem_normalSlice {φ : RepresentationSpace} (hφ : φ ∈ normalSlice) (s : ℝ) : s • φ ∈ normalSlice := fun ξ => by
  rw [inner_smul_right, hφ ξ, mul_zero]

theorem withLp_toLp_prod_fst {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (a : W) (b : W') :
    (WithLp.toLp 2 (a, b) : WithLp 2 (W × W')).fst = a := rfl
theorem withLp_toLp_prod_snd {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (a : W) (b : W') :
    (WithLp.toLp 2 (a, b) : WithLp 2 (W × W')).snd = b := rfl

theorem bilinear_add_smul_add_smul {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V →L[ℝ] V →L[ℝ] W) (Φ φ : V) (t : ℝ) :
    B (Φ + t • φ) (Φ + t • φ) = B Φ Φ + t • (B Φ φ + B φ Φ) + t ^ 2 • B φ φ := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_add, smul_smul]
  rw [sq]; abel

theorem equationRhs_basePoint_add_smul {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (e : Frame) (f lam : RealFourSpace → ℝ) (x : RealFourSpace)
    {ψ φ : RepresentationSpace} (hψ : ψ ∈ normalSlice) (hφ : φ ∈ normalSlice) (t : ℝ) (hs : ‖ψ‖ < δ₀) (ht : ‖ψ + t • φ‖ < δ₀) :
    equationRhs n e f (fun _ => 1) lam x (firstRepBasePointAtOne + ψ + t • φ) = equationRhs n e f (fun _ => 1) lam x (firstRepBasePointAtOne + ψ) +
      t • (WithLp.toLp 2 (WithLp.toLp 2 fun a => (lam x ^ 2 - 1) •
        (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + ψ) φ a + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ (firstRepBasePointAtOne + ψ) a), chiralEquationRhs e f (fun _ => 1) (x, φ)) : EquationSpace) +
      t ^ 2 • (WithLp.toLp 2 (WithLp.toLp 2 fun a => (lam x ^ 2 - 1) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ φ a, 0) : EquationSpace) := by
  have hn1 : n (firstRepBasePointAtOne + ψ + t • φ) = diagonalImagUnit := by
    rw [add_assoc]; exact apply_basePoint_add_eq_diagonalImagUnit hT (add_mem_normalSlice hψ (smul_mem_normalSlice hφ t)) ht
  have hn0 : n (firstRepBasePointAtOne + ψ) = diagonalImagUnit := apply_basePoint_add_eq_diagonalImagUnit hT hψ hs
  refine withLp_prod_ext ?_ ?_
  · refine piLp_ext fun a => ?_
    simp only [WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply, equationRhs_fst, curvatureEquationRhs, hn1, hn0,
      withLp_toLp_prod_fst, PiLp.toLp_apply, QuaternionicRepresentation.scaledMomentMap]
    rw [bilinear_add_smul_add_smul]
    simp only [map_add, map_smul]
    module
  · simp only [WithLp.add_snd, WithLp.smul_snd, equationRhs_snd, chiralEquationRhs_add, chiralEquationRhs_smul]
    change _ = _ + t • chiralEquationRhs e f (fun _ => 1) (x, φ) + t ^ 2 • (0 : MatterSpace)
    rw [smul_zero, add_zero]

theorem fderiv_apply_eq_of_quadratic_on_line {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : V → Y} {Φ φ : V} (hF : DifferentiableAt ℝ F Φ) (c1 c2 : Y)
    (hline : ∀ᶠ t in 𝓝 (0 : ℝ), F (Φ + t • φ) = F Φ + t • c1 + t ^ 2 • c2) : fderiv ℝ F Φ φ = c1 := by
  have hlim := hF.hasFDerivAt.lim φ (c := fun k : ℕ => (k : ℝ)) (l := Filter.atTop)
    (by simpa using tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) • (F (Φ + (k : ℝ)⁻¹ • φ) - F Φ) = c1 + (k : ℝ)⁻¹ • c2 := by
    filter_upwards [(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hline, Filter.eventually_ne_atTop 0]
      with k hk hk0
    rw [hk]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    simp only [add_assoc, add_sub_cancel_left, smul_add, smul_smul]
    rw [mul_inv_cancel₀ this, one_smul]
    congr 2
    field_simp
  have h2 : Filter.Tendsto (fun k : ℕ => c1 + (k : ℝ)⁻¹ • c2) Filter.atTop (𝓝 c1) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const c2)
  exact tendsto_nhds_unique (hlim.congr' hev) h2

theorem fderiv_equationRhs_apply_of_mem_normalSlice {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (e : Frame) (f lam : RealFourSpace → ℝ) (x : RealFourSpace)
    {ψ φ : RepresentationSpace} (hψ : ψ ∈ normalSlice) (hs : ‖ψ‖ < δ₀) (hφ : φ ∈ normalSlice) :
    fderiv ℝ (equationRhs n e f (fun _ => 1) lam x) (firstRepBasePointAtOne + ψ) φ =
      WithLp.toLp 2 (WithLp.toLp 2 fun a => (lam x ^ 2 - 1) •
        (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + ψ) φ a + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ (firstRepBasePointAtOne + ψ) a), chiralEquationRhs e f (fun _ => 1) (x, φ)) := by
  have hc : Continuous fun t : ℝ => ‖ψ + t • φ‖ := by fun_prop
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), ‖ψ + t • φ‖ < δ₀ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hs)
  exact fderiv_apply_eq_of_quadratic_on_line ((contDiff_equationRhs hT e f (fun _ => 1) lam x).differentiable (by simp) (firstRepBasePointAtOne + ψ)) _ _
    (hlt.mono fun t ht => equationRhs_basePoint_add_smul hT e f lam x hψ hφ t hs ht)

end CurrentPairingInequality
end MonopoleEquations
