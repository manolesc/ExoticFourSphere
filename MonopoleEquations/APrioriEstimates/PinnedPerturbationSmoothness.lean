import MonopoleEquations.APrioriEstimates.PinnedPerturbationEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations.PinnedPerturbation
open MonopoleEquations

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace}

theorem contDiffOn_fderiv_of_contDiffOn_prod (hU : IsOpen U) {F : ℝ → RealFourSpace → W}
    (h : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => F z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => fderiv ℝ (F z.1) z.2) (univ ×ˢ U) := by
  intro z hz
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hG : ContDiffAt ℝ ∞ (fun w : ℝ × RealFourSpace => F w.1 w.2) z := h.contDiffAt (hO.mem_nhds hz)
  have hp : ContDiffAt ℝ ∞ (fun q : (ℝ × RealFourSpace) × RealFourSpace => (q.1.1, q.2)) (z, z.2) :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × RealFourSpace) (y : RealFourSpace) => F w.1 y) (z, z.2) :=
    ContDiffAt.comp (g := fun w : ℝ × RealFourSpace => F w.1 w.2) (z, z.2) hG hp
  exact (ContDiffAt.fderiv (f := fun (w : ℝ × RealFourSpace) (y : RealFourSpace) => F w.1 y) (g := Prod.snd) hf
    contDiffAt_snd MonopoleEquations.FrameVectorFieldBracket.infty_add_one_le).contDiffWithinAt

variable (hU : IsOpen U) {e : ℝ → Frame}
  (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ s, ∀ x ∈ U, (e s x).IsInvertible)
include he

theorem contDiffOn_basisVector (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (univ ×ˢ U) :=
  he.clm_apply contDiffOn_const

include hU in
theorem contDiffOn_frameDeriv {F : ℝ → RealFourSpace → W} (hF : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => F z.1 z.2) (univ ×ˢ U))
    (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).directionalDeriv i (F z.1) z.2) (univ ×ˢ U) :=
  (contDiffOn_fderiv_of_contDiffOn_prod hU hF).clm_apply (contDiffOn_basisVector he i)

include hU hinv in
theorem contDiffOn_coframe : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).coframe z.2) (univ ×ˢ U) := by
  intro z hz
  obtain ⟨M, hM⟩ := hinv z.1 z.2 hz.2
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e z.1 z.2) := hM ▸ contDiffAt_map_inverse M
  exact (h1.comp z (he.contDiffAt ((isOpen_univ.prod hU).mem_nhds hz))).contDiffWithinAt

include hU hinv in
theorem contDiffOn_structureCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) (univ ×ˢ U) := by
  have hlb : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      fderiv ℝ ((e z.1).basisVector j) z.2 ((e z.1).basisVector i z.2) - fderiv ℝ ((e z.1).basisVector i) z.2 ((e z.1).basisVector j z.2))
      (univ ×ˢ U) :=
    ((contDiffOn_fderiv_of_contDiffOn_prod (F := fun s => (e s).basisVector j) hU (contDiffOn_basisVector he j)).clm_apply (contDiffOn_basisVector he i)).sub
      ((contDiffOn_fderiv_of_contDiffOn_prod (F := fun s => (e s).basisVector i) hU (contDiffOn_basisVector he i)).clm_apply (contDiffOn_basisVector he j))
  have h := (contDiffOn_coframe hU he hinv).clm_apply hlb
  exact (contDiffOn_piLp_iff.1 h k).congr fun z _ => rfl

include hU hinv in
theorem contDiffOn_connectionCoeff (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i j k z.2) (univ ×ˢ U) :=
  ((((contDiffOn_structureCoeff hU he hinv i j k).sub (contDiffOn_structureCoeff hU he hinv i k j)).sub (contDiffOn_structureCoeff hU he hinv j k i)).div_const 2)

include hU hinv in
theorem contDiffOn_spinConnectionForm : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).selfDualConnectionForm z.2) (univ ×ˢ U) :=
  contDiffOn_pi.2 fun i => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_connectionCoeff hU he hinv i j k).div_const 4).smul contDiffOn_const

include hU hinv in
theorem contDiffOn_connectionFormICoeff : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionFormICoeff z.2) (univ ×ˢ U) := by
  refine contDiffOn_toLp fun i => ?_
  have h1 := contDiffOn_pi.1 (contDiffOn_spinConnectionForm hU he hinv) i
  refine ((contDiffOn_const (c := imaginaryUnits 0)).inner ℝ h1).congr fun y _ => ?_
  rw [← MonopoleEquations.QuaternionicConnectionTensor.imCoords_eq_inner]; rfl

include hU hinv in
theorem contDiffOn_connectionFormJKPart : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionFormJKPart z.2) (univ ×ˢ U) := by
  refine contDiffOn_toLp fun i => ?_
  exact (contDiffOn_pi.1 (contDiffOn_spinConnectionForm hU he hinv) i).sub
    ((contDiffOn_piLp_iff.1 (contDiffOn_connectionFormICoeff hU he hinv) i).smul contDiffOn_const)

include hU in
theorem contDiffOn_covariantDeriv_zero {f : ℝ → RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => f z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => covariantDeriv (e z.1) (0 : Connection ℝ) (f z.1) z.2) (univ ×ˢ U) := by
  refine contDiffOn_toLp fun i => ((contDiffOn_frameDeriv hU he hf i).add (contDiffOn_const (c := (0 : ℝ)))).congr
    fun z _ => ?_
  simp [covariantDerivAlong]

include hU in
theorem contDiffOn_scaledComplexGradient (c : ℝ) {f : ℝ → RealFourSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => f z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).scaledComplexGradient c (f z.1) z.2) (univ ×ˢ U) :=
  ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv_zero hU he hf)).const_smul (-c)

include hU hinv in
theorem contDiffOn_covariantDeriv_cotangentTensor {w : ℝ → RealFourSpace → RealFourSpace} (hw : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => w z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => covariantDeriv (e z.1) (Connection.cotangentTensor 0 (e z.1)) (w z.1) z.2) (univ ×ˢ U) := by
  have hT : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Connection.cotangentTensor (0 : Connection ℝ) (e z.1) z.2 i) (univ ×ˢ U) := by
    intro i
    unfold Connection.cotangentTensor
    exact contDiffOn_piLpCLM fun j => (contDiffOn_const.clm_comp contDiffOn_const).sub
      (ContDiffOn.sum fun k _ => (contDiffOn_connectionCoeff hU he hinv i j k).smul contDiffOn_const)
  exact contDiffOn_toLp fun i => (contDiffOn_frameDeriv hU he hw i).add ((hT i).clm_apply hw)

include hU hinv in
theorem contDiffOn_quarterTwistSelfDualCurvature {f : ℝ → RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => f z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => quarterTwistSelfDualCurvature (e z.1) (f z.1) z.2) (univ ×ˢ U) := by
  have hw := (contDiffOn_connectionFormICoeff hU he hinv).add (contDiffOn_scaledComplexGradient hU he (1 / 4) hf)
  exact (selfDualComponents ℝ).contDiff.comp_contDiffOn ((antisymmetrize ℝ).contDiff.comp_contDiffOn
    (contDiffOn_covariantDeriv_cotangentTensor (w := fun s y => (e s).connectionFormICoeff y + (e s).scaledComplexGradient (1 / 4) (f s) y) hU he hinv hw))

end

theorem contDiffOn_equationRhs {U : Set RealFourSpace} (hU : IsOpen U) {n : RepresentationSpace → RankTwoGaugeAlgebra} (hn : ContDiff ℝ ∞ n) {e : ℝ → Frame}
    (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
    (hinv : ∀ s, ∀ x ∈ U, (e s x).IsInvertible) {f ρ lam : ℝ → RealFourSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => f z.1 z.2) (univ ×ˢ U))
    (hρ : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => ρ z.1 z.2) (univ ×ˢ U))
    (hl : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => lam z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => equationRhs n (e z.1) (f z.1) (ρ z.1) (lam z.1) z.2.1 z.2.2)
      ((univ : Set ℝ) ×ˢ U ×ˢ (univ : Set RepresentationSpace)) := by
  set S3 := (univ : Set ℝ) ×ˢ U ×ˢ (univ : Set RepresentationSpace)
  have hπ : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : ℝ × RealFourSpace → W},
      ContDiffOn ℝ ∞ G (univ ×ˢ U) → ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => G (z.1, z.2.1)) S3 :=
    fun hG => hG.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have hv : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => z.2.2) S3 := (contDiff_snd.comp contDiff_snd).contDiffOn
  have hL := hπ hl
  have hR := hπ hρ
  have hP := hπ (contDiffOn_quarterTwistSelfDualCurvature hU he hinv hf)
  have hd : ∀ k, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => (e z.1).directionalDeriv k (f z.1) z.2.1) S3 :=
    fun k => hπ (contDiffOn_frameDeriv hU he hf k)
  have hK := hπ (contDiffOn_connectionFormJKPart hU he hinv)
  have hnv := hn.comp_contDiffOn hv
  have htm : ∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings z.2.2 z.2.2 c) S3 := fun c =>
    ((InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings).contDiff.comp_contDiffOn
      (((bifundamentalDoubletFirstRep.polarizedMomentMap c).contDiff.comp_contDiffOn hv).clm_apply hv)).congr fun z _ => rfl
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => (WithLp.toLp 2 fun c =>
      curvatureEquationRhs n (e z.1) (f z.1) (ρ z.1) (lam z.1) c (z.2.1, z.2.2) : SelfDualTensor RankTwoGaugeAlgebra)) S3 := by
    refine contDiffOn_toLp fun c => ?_
    exact (((hL.pow 2).sub contDiffOn_const).smul (htm c)).add
      ((hR.mul ((contDiffOn_piLp_iff.1 hP c).sub ((hL.pow 2).mul contDiffOn_const))).smul hnv)
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace =>
      chiralEquationRhs (e z.1) (f z.1) (ρ z.1) (z.2.1, z.2.2)) S3 := by
    exact ((ContDiffOn.sum fun k _ => (hd k).smul ((bifundamentalDoubletFirstRep.symbol k).contDiff.comp_contDiffOn hv)).const_smul
      (1 / 4 : ℝ)).add (hR.smul (ContDiffOn.sum fun i _ => (bifundamentalDoubletFirstRep.symbol i).contDiff.comp_contDiffOn
        ((bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_piLp_iff.1 hK i)).clm_apply hv)))
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (SelfDualTensor RankTwoGaugeAlgebra) RepresentationSpace).symm.contDiff.comp_contDiffOn
    (hF.prodMk hD)).congr fun z _ => rfl

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem contDiffOn_localize_of_contMDiff [IsManifold (𝓡 4) ∞ X] {F : ℝ → X → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => F z.1 z.2)) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝒜.localize (F z.1) a z.2) (univ ×ˢ 𝒜.chartTarget a) := by
  have h1 := (hF.contMDiffOn (s := Set.univ)).comp (contMDiffOn_fst.prodMk
      ((contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)).comp
        (contMDiffOn_snd (s := Set.univ ×ˢ 𝒜.chartTarget a)) fun z hz => hz.2))
      (fun _ _ => Set.mem_univ _)
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h1
end

end MonopoleEquations.PinnedPerturbation
