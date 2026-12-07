import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.LocalFlowBoxDerivative
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameDeterminant
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.SphereChartOrientationSign
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationComparison
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameDeterminant

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {l : ℕ}
  (D : IndexWindowData T ξ (l + 1)) (p : T.CriticalPointOfIndex (l + 1)) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)
  (q : T.CriticalPointOfIndex (l + 1 + 1))

namespace IndexWindowData

section

variable (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) (hz : z.1 ∈ D.unstableSphereFlowOut p w.width)

def sphereLevelCoordDeriv : TangentSpace (𝓡 n) z →ₗ[ℝ] (Fin (l + 1) → ℝ) :=
  (EuclideanSpace.equiv (Fin (l + 1)) ℝ).toLinearEquiv.toLinearMap ∘ₗ
    (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) z).toLinearMap

lemma sphereLevelCoordDeriv_apply (v : TangentSpace (𝓡 n) z) (k : Fin (l + 1)) :
    D.sphereLevelCoordDeriv p w z v k = WithLp.ofLp (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) z v) k := rfl

def upperLevelSectionFrame (k : Fin (l + 1)) : TangentSpace (𝓡 n) z :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 n) (D.upperLevelSection p w z) 0 (EuclideanSpace.single k 1)

include hz in
lemma mfderiv_sphereLevelCoord_comp_upperLevelSection :
    (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) z).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 n) (D.upperLevelSection p w z) 0) = ContinuousLinearMap.id ℝ _ := by
  have hzN : z.1 ∈ D.upperFlowBox p w := D.mem_upperFlowBox_of_mem_unstableSphereFlowOut p w hz
  have hL := (D.contMDiffAt_sphereLevelCoord p w z hzN).mdifferentiableAt (by simp)
  have hS := (D.contMDiffAt_upperLevelSection p w z hz).mdifferentiableAt (by simp)
  rw [← D.upperLevelSection_zero p w z hz] at hL
  have hcomp := hL.hasMFDerivAt.comp 0 hS.hasMFDerivAt
  have hid : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w ∘ D.upperLevelSection p w z) 0
      (ContinuousLinearMap.id ℝ _) := by
    refine (hasMFDerivAt_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) 0).congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_goodParameterSet p w z).mem_nhds (D.zero_mem_goodParameterSet p w z hz)] with x hx
    exact D.sphereLevelCoord_upperLevelSection p w z hz hx
  have heq := hasMFDerivAt_unique hcomp hid
  rw [D.upperLevelSection_zero p w z hz] at heq
  exact heq

include hz in
lemma matrixOfApplyFamily_upperLevelSectionFrame : matrixOfApplyFamily (D.sphereLevelCoordDeriv p w z) (D.upperLevelSectionFrame p w z) = 1 := by
  ext k j
  simp only [matrixOfApplyFamily, Matrix.of_apply, sphereLevelCoordDeriv_apply, upperLevelSectionFrame]
  have := congrArg (fun f : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) => WithLp.ofLp (f (EuclideanSpace.single j 1)) k)
    (D.mfderiv_sphereLevelCoord_comp_upperLevelSection p w z hz)
  change WithLp.ofLp ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) z)
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 n) (D.upperLevelSection p w z) 0) (EuclideanSpace.single j 1))) k =
    WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)) k at this
  rw [this, Matrix.one_apply]
  simp [PiLp.single_apply]

end

section

variable (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1)

def unstableSphereFrame (i : Fin D.unstableSphereDim) : TangentSpace (𝓡 n) (D.sphereToLevelSet p u) := mfderiv (𝓡 D.unstableSphereDim) (𝓡 n) (D.sphereToLevelSet p) u (tangentBasis u i)

lemma sphereLevelCoordDeriv_unstableSphereFrame (i : Fin D.unstableSphereDim) : D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u) (D.unstableSphereFrame p u i) = 0 := by
  ext k
  rw [sphereLevelCoordDeriv_apply, unstableSphereFrame]
  have := congrArg (fun f : TangentSpace (𝓡 D.unstableSphereDim) u →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) => WithLp.ofLp (f (tangentBasis u i)) k)
    (D.mfderiv_sphereLevelCoord_comp_mfderiv_unstableSphere p w u (D.unstableSphere_mem_unstableSphereFlowOut p w u))
  exact this

def finEquivSumDims : Fin n ≃ Fin D.unstableSphereDim ⊕ Fin (l + 1) := (finCongr D.unstableSphereDim_add_index_eq.symm).trans finSumFinEquiv.symm

def splitTangentBasis (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) : Module.Basis (Fin D.unstableSphereDim ⊕ Fin (l + 1)) ℝ (TangentSpace (𝓡 n) z) :=
  (tangentBasis z).reindex (D.finEquivSumDims)

lemma linearIndependent_unstableSphereFrame : LinearIndependent ℝ (D.unstableSphereFrame p u) :=
  (tangentBasis u).linearIndependent.map' (mfderiv (𝓡 D.unstableSphereDim) (𝓡 n) (D.sphereToLevelSet p) u).toLinearMap
    (LinearMap.ker_eq_bot.2 ((D.criticalPointBelowLevel p).mfderiv_unstableSphere_injective (Ψ := D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p) u))

lemma sphereLevelCoordDeriv_comp_upperLevelSectionFrame : D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u) ∘ D.upperLevelSectionFrame p w (D.sphereToLevelSet p u) = fun k => Pi.single k (1 : ℝ) := by
  funext k; ext j
  have := congrArg (fun M : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ => M j k) (D.matrixOfApplyFamily_upperLevelSectionFrame p w (D.sphereToLevelSet p u) (D.unstableSphere_mem_unstableSphereFlowOut p w u))
  simp only [matrixOfApplyFamily, Matrix.of_apply] at this
  rw [Function.comp_apply, this, Matrix.one_apply, Pi.single_apply]

lemma linearIndependent_upperLevelSectionFrame : LinearIndependent ℝ (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u)) := by
  refine LinearIndependent.of_comp (D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u)) ?_
  rw [D.sphereLevelCoordDeriv_comp_upperLevelSectionFrame p w u]
  convert (Pi.basisFun ℝ (Fin (l + 1))).linearIndependent using 1
  funext k; simp [Pi.basisFun_apply]

theorem isBasis_sumElim_unstableSphereFrame_sectionFrame :
    LinearIndependent ℝ (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u))) ∧
      Submodule.span ℝ (Set.range (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u)))) = ⊤ := by
  have hli : LinearIndependent ℝ (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u))) := by
    refine linearIndependent_sum.2 ⟨D.linearIndependent_unstableSphereFrame p u, D.linearIndependent_upperLevelSectionFrame p w u, ?_⟩
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have hG0 : D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u) v = 0 := by
      refine Submodule.span_induction (p := fun v _ => D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u) v = 0) ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hv1
      rintro _ ⟨i, rfl⟩; exact D.sphereLevelCoordDeriv_unstableSphereFrame p w u i
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv2
    have hsingle : ∀ k', D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u) k') = Pi.single k' (1 : ℝ) := fun k' =>
      congrFun (D.sphereLevelCoordDeriv_comp_upperLevelSectionFrame p w u) k'
    have hGv : D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u) (∑ k, c k • D.upperLevelSectionFrame p w (D.sphereToLevelSet p u) k) = c := by
      rw [map_sum]
      simp_rw [map_smul, hsingle]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hc : c = 0 := by rw [← hGv]; exact hG0
    simp [hc]
  refine ⟨hli, hli.span_eq_top_of_card_eq_finrank' ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_tangentSpace, D.unstableSphereDim_add_index_eq]

theorem det_sumElim_unstableSphereFrame_eq_mul (B : Fin (l + 1) → TangentSpace (𝓡 n) (D.sphereToLevelSet p u)) :
    (D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) B) =
      (D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u))) * (matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u)) B).det := by
  have h := det_sumElim_mul_det_matrixOfApplyFamily (D.splitTangentBasis (D.sphereToLevelSet p u)) (D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u)) (D.unstableSphereFrame p u) (D.sphereLevelCoordDeriv_unstableSphereFrame p w u) B
    (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u)) (D.isBasis_sumElim_unstableSphereFrame_sectionFrame p w u)
  rw [D.matrixOfApplyFamily_upperLevelSectionFrame p w (D.sphereToLevelSet p u) (D.unstableSphere_mem_unstableSphereFlowOut p w u), Matrix.det_one, mul_one] at h
  exact h

end

section

variable (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1)

omit p w q in
lemma splitTangentBasis_det_sumElim (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) (A : Fin D.unstableSphereDim → TangentSpace (𝓡 n) z) (B : Fin (l + 1) → TangentSpace (𝓡 n) z) :
    (D.splitTangentBasis z).det (Sum.elim A B) = (tangentBasis z).det fun i => Fin.append A B (Fin.cast D.unstableSphereDim_add_index_eq.symm i) := by
  rw [splitTangentBasis, Module.Basis.det_reindex]
  congr 1
  funext i
  simp only [Function.comp_apply, finEquivSumDims, Equiv.trans_apply, finCongr_apply]
  generalize Fin.cast D.unstableSphereDim_add_index_eq.symm i = j
  induction j using Fin.addCases with
  | left a => simp
  | right b => simp

theorem intersectionSign_eq_basisSign_mul_realSign_det (x : Sphere l) :
    intersectionSign (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq u x =
      basisSign (tangentBasis u) ((D.unstableSphereOrientation p).toFun u) * basisSign (tangentBasis x) ((D.stableSphereOrientation q).toFun x) *
        basisSign (tangentBasis (D.sphereToLevelSet p u)) (D.levelOrientation.toFun (D.sphereToLevelSet p u)) *
        (realSign ((D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u)))) *
          realSign ((matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u)) fun j => mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (tangentBasis x j)).det)) := by
  unfold intersectionSign
  rw [← D.splitTangentBasis_det_sumElim (D.sphereToLevelSet p u)]
  change _ * realSign ((D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) fun j => mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (tangentBasis x j))) = _
  rw [D.det_sumElim_unstableSphereFrame_eq_mul p w u (fun j => mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (tangentBasis x j)), realSign_mul]

end

section

variable {x₀ : Sphere l} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) (x : Sphere l) (hux : D.sphereToLevelSet p u = D.stableSphere q x)
  (hxs : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)

include hux hxs in
theorem hasFDerivAt_localFlowBoxCoord_comp_mfderiv :
    HasFDerivAt (D.localFlowBoxCoord p w q x₀)
      ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x)).comp
        ((mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm
            ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x))))
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀
  have hzA : (D.stableSphere q x).1 ∈ D.unstableSphereFlowOut p w.width := hux ▸ D.unstableSphere_mem_unstableSphereFlowOut p w u
  have hLC := (D.contMDiffAt_sphereLevelCoord p w (D.stableSphere q x) (D.mem_upperFlowBox_of_mem_unstableSphereFlowOut p w hzA)).mdifferentiableAt (by simp)
  have hLS := (((D.criticalPointAboveLevel q).contMDiff_stableSphere (Ψ' := D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q)).contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) e.symm (e x) :=
    ((contMDiffOn_chart_symm (I := 𝓡 (l + 1)) (n := ∞)).contMDiffAt (e.open_target.mem_nhds (e.map_source hxs))).mdifferentiableAt
      (by simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))
      (D.sphereLevelCoord p w ∘ D.stableSphere q ∘ e.symm) (e x)
      ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x)).comp
        ((mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) e.symm (e x)))) := by
    have h1 := hE.hasMFDerivAt
    rw [← e.left_inv hxs] at hLS hLC
    have h2 := hLS.hasMFDerivAt.comp (e x) h1
    have h3 := hLC.hasMFDerivAt.comp (e x) h2
    rw [e.left_inv hxs] at h3
    exact h3
  rw [D.localFlowBoxCoord_eq p w q x₀]
  exact hcomp.hasFDerivAt

def stableSphereChartFrame (j : Fin (l + 1)) : TangentSpace (𝓡 n) (D.stableSphere q x) := mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (chartFrameBasis x₀ hxs j)

def stableSphereFrame (j : Fin (l + 1)) : TangentSpace (𝓡 n) (D.stableSphere q x) := mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (tangentBasis x j)

include hux in
theorem det_fderiv_localFlowBoxCoord_eq {L : EuclideanSpace ℝ (Fin (l + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1))}
    (hd : HasFDerivAt (D.localFlowBoxCoord p w q x₀) (L : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)))
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1))) =
      (matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.stableSphere q x)) (D.stableSphereChartFrame q x hxs)).det := by
  have hL := hd.unique (D.hasFDerivAt_localFlowBoxCoord_comp_mfderiv p w q u x hux hxs)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (l + 1)) ℝ).toBasis]
  congr 1
  ext k j
  rw [LinearMap.toMatrix_apply, matrixOfApplyFamily, Matrix.of_apply, sphereLevelCoordDeriv_apply, stableSphereChartFrame, chartFrameBasis_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) => WithLp.ofLp (f (EuclideanSpace.single j 1)) k) hL

lemma matrixOfApplyFamily_stableSphereChartFrame :
    matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.stableSphere q x)) (D.stableSphereChartFrame q x hxs) =
      matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.stableSphere q x)) (D.stableSphereFrame q x) * (tangentBasis x).toMatrix (chartFrameBasis x₀ hxs) := by
  ext k j
  simp only [matrixOfApplyFamily, Matrix.of_apply, Matrix.mul_apply, stableSphereChartFrame, stableSphereFrame, Module.Basis.toMatrix_apply]
  have hj : chartFrameBasis x₀ hxs j = ∑ i, (tangentBasis x).repr (chartFrameBasis x₀ hxs j) i • tangentBasis x i :=
    ((tangentBasis x).sum_repr _).symm
  conv_lhs => rw [hj]
  rw [map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem realSign_det_fderiv_localFlowBoxCoord {L : EuclideanSpace ℝ (Fin (l + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1))}
    (hd : HasFDerivAt (D.localFlowBoxCoord p w q x₀) (L : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)))
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x)) (hux : D.sphereToLevelSet p u = D.stableSphere q x) :
    realSign (LinearMap.det (L : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1)))) =
      realSign ((matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.stableSphere q x)) (D.stableSphereFrame q x)).det) * realSign ((tangentBasis x).det (chartFrameBasis x₀ hxs)) := by
  rw [D.det_fderiv_localFlowBoxCoord_eq p w q u x hux hxs hd, D.matrixOfApplyFamily_stableSphereChartFrame p w q x hxs, Matrix.det_mul, realSign_mul, Module.Basis.det_apply]

end

section

omit D p w q in
lemma basisSign_mul_self {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W] (b : Module.Basis ι ℝ W)
    (o : Orientation ℝ W ι) : basisSign b o * basisSign b o = 1 := by
  unfold basisSign; split_ifs <;> simp

omit D p w q in
lemma realSign_mul_self {d : ℝ} (hd : d ≠ 0) : realSign d * realSign d = 1 := by
  rcases hd.lt_or_gt with h | h
  · rw [realSign_of_neg h]; norm_num
  · rw [realSign_of_pos h]; norm_num

def unstableSphereSign (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) : ℤ :=
  basisSign (tangentBasis u) ((D.unstableSphereOrientation p).toFun u) * basisSign (tangentBasis (D.sphereToLevelSet p u)) (D.levelOrientation.toFun (D.sphereToLevelSet p u)) *
    realSign ((D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u))))

def chartFrameSign {x₀ : Sphere l} (x : Sphere l) (hxs : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source) : ℤ :=
  basisSign (chartFrameBasis x₀ hxs) ((D.stableSphereOrientation q).toFun x)

lemma det_sumElim_unstableSphereFrame_ne_zero (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :
    (D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u))) ≠ 0 :=
  ((Module.Basis.is_basis_iff_det (D.splitTangentBasis (D.sphereToLevelSet p u))).1 (D.isBasis_sumElim_unstableSphereFrame_sectionFrame p w u)).ne_zero

lemma chartFrameSign_eq {x₀ : Sphere l} (x : Sphere l) (hxs : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source) :
    D.chartFrameSign q x hxs = basisSign (tangentBasis x) ((D.stableSphereOrientation q).toFun x) * realSign ((tangentBasis x).det (chartFrameBasis x₀ hxs)) := by
  rw [chartFrameSign, ← frameSign_basis_eq_basisSign (tangentBasis x) ((D.stableSphereOrientation q).toFun x) (chartFrameBasis x₀ hxs)]; rfl

theorem realSign_det_eq_chartFrameSign_mul_intersectionSign {x₀ : Sphere l} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) (x : Sphere l)
    (hux : D.sphereToLevelSet p u = D.stableSphere q x) (hxs : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    {L : EuclideanSpace ℝ (Fin (l + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1))}
    (hd : HasFDerivAt (D.localFlowBoxCoord p w q x₀) (L : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)))
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x)) :
    realSign (LinearMap.det (L : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1)))) =
      D.chartFrameSign q x hxs * D.unstableSphereSign p w u * intersectionSign (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq u x := by
  rw [D.realSign_det_fderiv_localFlowBoxCoord p w q u x hxs hd hux, D.intersectionSign_eq_basisSign_mul_realSign_det p w q u x, D.chartFrameSign_eq q x hxs, unstableSphereSign]
  have hB : realSign ((matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.stableSphere q x)) (D.stableSphereFrame q x)).det) =
      realSign ((matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u)) fun j => mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (tangentBasis x j)).det) := by
    rw [hux]; rfl
  rw [hB]
  have h1 := basisSign_mul_self (tangentBasis u) ((D.unstableSphereOrientation p).toFun u)
  have h2 := basisSign_mul_self (tangentBasis (D.sphereToLevelSet p u)) (D.levelOrientation.toFun (D.sphereToLevelSet p u))
  have h3 := basisSign_mul_self (tangentBasis x) ((D.stableSphereOrientation q).toFun x)
  have h4 := realSign_mul_self (D.det_sumElim_unstableSphereFrame_ne_zero p w u)
  set eP := basisSign (tangentBasis u) ((D.unstableSphereOrientation p).toFun u)
  set eV := basisSign (tangentBasis (D.sphereToLevelSet p u)) (D.levelOrientation.toFun (D.sphereToLevelSet p u))
  set eQ := basisSign (tangentBasis x) ((D.stableSphereOrientation q).toFun x)
  set rAC := realSign ((D.splitTangentBasis (D.sphereToLevelSet p u)).det (Sum.elim (D.unstableSphereFrame p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u))))
  set rB := realSign ((matrixOfApplyFamily (D.sphereLevelCoordDeriv p w (D.sphereToLevelSet p u)) fun j => mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x (tangentBasis x j)).det)
  set rP := realSign ((tangentBasis x).det (chartFrameBasis x₀ hxs))
  linear_combination (-(rB * rP * eV * eV * rAC * rAC)) * h1 + (-(rB * rP * rAC * rAC)) * h2 + (-(rB * rP * eP * eP * eV * eV * rAC * rAC)) * h3 +
    (-(rB * rP)) * h4

end

section

variable (x₀ : Sphere l)

omit D p w q in
lemma isPreconnected_univ_sphere : IsPreconnected (Set.univ : Set (Sphere l)) := by
  have h := isPreconnected_sphere (E := EuclideanSpace ℝ (Fin (l + 1 + 1))) (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega) (0 : EuclideanSpace ℝ (Fin (l + 1 + 1))) 1
  have : PreconnectedSpace (Sphere l) := Subtype.preconnectedSpace h
  exact isPreconnected_univ

theorem exists_basisSign_stableSphereOrientation_eq_mul : ∃ ν : ℤˣ, ∀ (x : Sphere l) (b : Module.Basis (Fin (l + 1)) ℝ (TangentSpace (𝓡 (l + 1)) x)),
    basisSign b ((D.stableSphereOrientation q).toFun x) = (ν : ℤ) * basisSign b ((standardSphereOrientation (l + 1)).toFun x) := by
  obtain ⟨ν, h⟩ := ContinuousTangentOrientation.exists_unit_basisSign_eq (D.stableSphereOrientation q) (standardSphereOrientation (l + 1)) isPreconnected_univ_sphere
  exact ⟨ν, fun x b => h x (mem_univ _) b⟩

theorem generatorSign_mul_chartFrameSign_eq {x x' : Sphere l} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    (hx' : x' ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    (B : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x) (B' : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x') :
    generatorSign B * D.chartFrameSign q x hx = generatorSign B' * D.chartFrameSign q x' hx' := by
  obtain ⟨ν, hν⟩ := D.exists_basisSign_stableSphereOrientation_eq_mul q
  rw [generatorSign_eq_of_mem_chartAt_source x₀ hx hx' B B', chartFrameSign, chartFrameSign, hν, hν, basisSign_chartFrameBasis_eq_of_mem_source (x₀ := x₀) hx hx']

end

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
