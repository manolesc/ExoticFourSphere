import MonopoleEquations.APrioriEstimates.NormCutoffMomentMap
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.UniformDerivativeBounds

abbrev PerturbationData : Type := LocalConfiguration 2 2 RepresentationSpace × (RealFourSpace → ℝ) × (RealFourSpace → ℝ) × (RealFourSpace → ℝ)

def IsAdmissible (n : RepresentationSpace → RankTwoGaugeAlgebra) (K₀ : ℝ) (d : ℕ) (K : ℝ) (p : PerturbationData) : Prop :=
  p.1.IsPinnedSolution n p.2.1 p.2.2.1 p.2.2.2 ∧ FrameBoundedOn p.1.frame p.1.domain (d + 2) K ∧ IteratedFDerivBoundedOn p.2.1 p.1.domain (d + 2) K ∧
    IteratedFDerivBoundedOn p.2.2.1 p.1.domain d K ∧ IteratedFDerivBoundedOn p.2.2.2 p.1.domain d K ∧ ∀ x ∈ p.1.domain, ‖p.1.spinor x‖ ≤ K₀

def cutoffCurvatureRhs (n : RepresentationSpace → RankTwoGaugeAlgebra) (K₀ : ℝ) (p : PerturbationData) (a : Fin 3) (z : RealFourSpace × RepresentationSpace) : RankTwoGaugeAlgebra :=
  normCutoff K₀ z.2 • curvatureEquationRhs n p.1.frame p.2.1 p.2.2.1 p.2.2.2 a z
def cutoffMatterRhs (K₀ : ℝ) (p : PerturbationData) (z : RealFourSpace × RepresentationSpace) : RepresentationSpace := normCutoff K₀ z.2 • chiralEquationRhs p.1.frame p.2.1 p.2.2.1 z

theorem uniformContDiffBound_of_eventually_bounded {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {f : ι → RealFourSpace → ℝ} {k : ℕ} {K : ℝ}
    (h : ∀ᶠ n in l, IsOpen (U n) ∧ ContDiffOn ℝ ∞ (f n) (U n) ∧ IteratedFDerivBoundedOn (f n) (U n) k K) : UniformContDiffBound l U k f :=
  ⟨K, by filter_upwards [h] with n hn using ⟨hn.1, hn.2.1, fun j hj y hy => hn.2.2 y hy j hj⟩⟩

def symbolCompQuaternion (i : Fin 4) : ℍ →L[ℝ] RepresentationSpace →L[ℝ] RepresentationSpace :=
  (ContinuousLinearMap.compL ℝ RepresentationSpace RepresentationSpace RepresentationSpace (bifundamentalDoubletFirstRep.symbol i)) ∘L bifundamentalDoubletFirstRep.quaternionMul

section
variable (n : RepresentationSpace → RankTwoGaugeAlgebra) (K₀ : ℝ) (d : ℕ) (K : ℝ) [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem uniformContDiffBound_cutoffRhs (hn : ContDiff ℝ ∞ n) :
    (∀ a, UniformContDiffBound (⊤ : Filter {p // IsAdmissible n K₀ d K p}) (fun q => q.1.1.domain ×ˢ (univ : Set RepresentationSpace)) d
      (fun q => cutoffCurvatureRhs n K₀ q.1 a)) ∧
    UniformContDiffBound (⊤ : Filter {p // IsAdmissible n K₀ d K p}) (fun q => q.1.1.domain ×ˢ (univ : Set RepresentationSpace)) d
      (fun q => cutoffMatterRhs K₀ q.1) := by
  set ι := {p // IsAdmissible n K₀ d K p}
  have hS : ∀ᶠ q in (⊤ : Filter ι), (q.1.1.frame).IsSmoothOn q.1.1.domain :=
    Eventually.of_forall fun q => q.2.1.isSmooth.frame_isSmoothOn
  have hU : ∀ᶠ q in (⊤ : Filter ι), IsOpen q.1.1.domain := isOpen_of_frame_isSmoothOn hS
  have hB : ∀ᶠ q in (⊤ : Filter ι), FrameBoundedOn q.1.1.frame q.1.1.domain (d + 2) K :=
    Eventually.of_forall fun q => q.2.2.1
  have hf : UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) (d + 2) (fun q => q.1.2.1) :=
    uniformContDiffBound_of_eventually_bounded (Eventually.of_forall fun q => ⟨q.2.1.isSmooth.frame_isSmoothOn.isOpen, q.2.1.contDiffOn_f, q.2.2.2.1⟩)
  have hρ : UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) d (fun q => q.1.2.2.1) :=
    uniformContDiffBound_of_eventually_bounded (Eventually.of_forall fun q => ⟨q.2.1.isSmooth.frame_isSmoothOn.isOpen, q.2.1.contDiffOn_rho, q.2.2.2.2.1⟩)
  have hl : UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) d (fun q => q.1.2.2.2) :=
    uniformContDiffBound_of_eventually_bounded (Eventually.of_forall fun q => ⟨q.2.1.isSmooth.frame_isSmoothOn.isOpen, q.2.1.contDiffOn_lam, q.2.2.2.2.2.1⟩)
  have hB1 : ∀ᶠ q in (⊤ : Filter ι), FrameBoundedOn q.1.1.frame q.1.1.domain (d + 1) K :=
    Eventually.of_forall fun q x hx => ⟨(q.2.2.1 x hx).1, fun j hj => (q.2.2.1 x hx).2 j (by omega)⟩
  have hV : ∀ᶠ q in (⊤ : Filter ι), IsOpen (q.1.1.domain ×ˢ (univ : Set RepresentationSpace)) := by
    filter_upwards [hU] with q hq using hq.prod isOpen_univ
  refine ⟨fun a => ?_, ?_⟩
  · have hα : UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) d (fun q x => q.1.2.2.2 x ^ 2 - 1) :=
      uniformContDiffBound_congr (uniformContDiffBound_sub (uniformContDiffBound_mul hl hl) (uniformContDiffBound_const d (1 : ℝ) hU))
        (Eventually.of_forall fun q x _ => by simp only; ring)
    have hβ : UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) d
        (fun q x => q.1.2.2.1 x * (quarterTwistSelfDualCurvature q.1.1.frame q.1.2.1 x a - q.1.2.2.2 x ^ 2 * unitSelfDualI a)) :=
      uniformContDiffBound_congr (uniformContDiffBound_mul hρ (uniformContDiffBound_sub (uniformContDiffBound_quarterTwistSelfDualCurvature hS hB hf a) (uniformContDiffBound_mul (uniformContDiffBound_mul hl hl) (uniformContDiffBound_const d (unitSelfDualI a) hU))))
        (Eventually.of_forall fun q x _ => by simp only; ring)
    have hT := uniformContDiffBound_bilinear_of_hasCompactSupport hα (fun v => normCutoff K₀ v • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v a)
      ((contDiff_normCutoff K₀).smul (contDiff_scaledMomentMap_self a))
      ((hasCompactSupport_normCutoff K₀).smul_right (f' := fun v => bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v a)) (ContinuousLinearMap.lsmul ℝ ℝ)
    have hN := uniformContDiffBound_bilinear_of_hasCompactSupport hβ (fun v => normCutoff K₀ v • n v) ((contDiff_normCutoff K₀).smul hn)
      ((hasCompactSupport_normCutoff K₀).smul_right (f' := n)) (ContinuousLinearMap.lsmul ℝ ℝ)
    refine uniformContDiffBound_congr (uniformContDiffBound_add hT hN) (Eventually.of_forall fun q z _ => ?_)
    simp only [cutoffCurvatureRhs, curvatureEquationRhs, ContinuousLinearMap.lsmul_apply, smul_add]
    rw [smul_comm (normCutoff K₀ z.2), smul_comm (normCutoff K₀ z.2)]
  · have hdf : ∀ k, UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) d
        (fun q x => (1 / 4 : ℝ) * q.1.1.frame.directionalDeriv k q.1.2.1 x) := fun k =>
      uniformContDiffBound_mul (uniformContDiffBound_const d (1 / 4 : ℝ) hU)
        (uniformContDiffBound_fderiv_apply (uniformContDiffBound_mono hf (by omega)) (uniformContDiffBound_mono (uniformContDiffBound_basisVector hS hB k) (by omega)))
    have hkap : ∀ i, UniformContDiffBound (⊤ : Filter ι) (fun q => q.1.1.domain) d
        (fun q x => q.1.2.2.1 x • q.1.1.frame.connectionFormJKPart x i) := fun i =>
      uniformContDiffBound_smul hρ (uniformContDiffBound_continuousLinearMap_comp (PiLp.proj 2 (fun _ : Fin 4 => ℍ) i) (uniformContDiffBound_connectionFormJKPart hS hB1))
    have hD1 := uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hV fun k _ =>
      uniformContDiffBound_bilinear_of_hasCompactSupport (hdf k) (fun v => bifundamentalDoubletFirstRep.symbol k (normCutoff K₀ v • v))
        ((bifundamentalDoubletFirstRep.symbol k).contDiff.comp ((contDiff_normCutoff K₀).smul contDiff_id))
        (((hasCompactSupport_normCutoff K₀).smul_right (f' := id)).comp_left (map_zero (bifundamentalDoubletFirstRep.symbol k)))
        (ContinuousLinearMap.lsmul ℝ ℝ)
    have hD2 := uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hV fun i _ =>
      uniformContDiffBound_bilinear_of_hasCompactSupport (hkap i) (fun v => normCutoff K₀ v • v) ((contDiff_normCutoff K₀).smul contDiff_id)
        ((hasCompactSupport_normCutoff K₀).smul_right (f' := id)) (symbolCompQuaternion i)
    refine uniformContDiffBound_congr (uniformContDiffBound_add hD1 hD2) (Eventually.of_forall fun q z _ => ?_)
    simp only [cutoffMatterRhs, chiralEquationRhs, symbolCompQuaternion, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_add,
      Finset.smul_sum, smul_smul]
end
end MonopoleEquations.UniformDerivativeBounds
