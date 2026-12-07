import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationFrameSign
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationComparison
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.DiscFrameEmbedding

noncomputable section

open Set Function Matrix Topology Filter
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameOrientationSign

section

variable {r s : ℕ} {W U U' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  (B : Module.Basis (Fin (r + s)) ℝ W) (BU : Module.Basis (Fin r) ℝ U) (BU' : Module.Basis (Fin s) ℝ U')
  (f : U →ₗ[ℝ] W) (g : U' →ₗ[ℝ] W)

def blockChangeOfFrameMatrix (ζ : Fin r → U) (η : Fin s → U') : Matrix (Fin (r + s)) (Fin (r + s)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (BU.toMatrix ζ) 0 0 (BU'.toMatrix η))

lemma det_blockChangeOfFrameMatrix (ζ : Fin r → U) (η : Fin s → U') : (blockChangeOfFrameMatrix BU BU' ζ η).det = BU.det ζ * BU'.det η := by
  rw [blockChangeOfFrameMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, BU.det_apply, BU'.det_apply]

lemma blockChangeOfFrameMatrix_castAdd_castAdd (ζ : Fin r → U) (η : Fin s → U') (k j : Fin r) :
    blockChangeOfFrameMatrix BU BU' ζ η (Fin.castAdd s k) (Fin.castAdd s j) = BU.repr (ζ j) k := by
  simp [blockChangeOfFrameMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Module.Basis.toMatrix_apply]

lemma blockChangeOfFrameMatrix_natAdd_castAdd (ζ : Fin r → U) (η : Fin s → U') (k : Fin s) (j : Fin r) :
    blockChangeOfFrameMatrix BU BU' ζ η (Fin.natAdd r k) (Fin.castAdd s j) = 0 := by
  simp [blockChangeOfFrameMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]

lemma blockChangeOfFrameMatrix_castAdd_natAdd (ζ : Fin r → U) (η : Fin s → U') (k : Fin r) (j : Fin s) :
    blockChangeOfFrameMatrix BU BU' ζ η (Fin.castAdd s k) (Fin.natAdd r j) = 0 := by
  simp [blockChangeOfFrameMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]

lemma blockChangeOfFrameMatrix_natAdd_natAdd (ζ : Fin r → U) (η : Fin s → U') (k j : Fin s) :
    blockChangeOfFrameMatrix BU BU' ζ η (Fin.natAdd r k) (Fin.natAdd r j) = BU'.repr (η j) k := by
  simp [blockChangeOfFrameMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Module.Basis.toMatrix_apply]

lemma toMatrix_append_eq_mul_blockChangeOfFrameMatrix (ζ : Fin r → U) (η : Fin s → U') :
    B.toMatrix (Fin.append (f ∘ ζ) (g ∘ η)) = B.toMatrix (Fin.append (f ∘ BU) (g ∘ BU')) * blockChangeOfFrameMatrix BU BU' ζ η := by
  ext i j
  rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Module.Basis.toMatrix_apply, Fin.append_left, Fin.append_right,
    Function.comp_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with j' | j'
  · simp only [finSumFinEquiv_apply_left]
    simp only [Fin.append_left, Function.comp_apply, blockChangeOfFrameMatrix_castAdd_castAdd, blockChangeOfFrameMatrix_natAdd_castAdd, mul_zero, Finset.sum_const_zero,
      add_zero]
    have hz : f (ζ j') = ∑ x, BU.repr (ζ j') x • f (BU x) := by
      calc f (ζ j') = f (∑ x, BU.repr (ζ j') x • BU x) := by rw [BU.sum_repr]
        _ = ∑ x, BU.repr (ζ j') x • f (BU x) := by rw [map_sum]; simp_rw [map_smul]
    rw [hz]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp only [finSumFinEquiv_apply_right]
    simp only [Fin.append_right, Function.comp_apply, blockChangeOfFrameMatrix_castAdd_natAdd, blockChangeOfFrameMatrix_natAdd_natAdd, mul_zero, Finset.sum_const_zero,
      zero_add]
    have hz : g (η j') = ∑ x, BU'.repr (η j') x • g (BU' x) := by
      calc g (η j') = g (∑ x, BU'.repr (η j') x • BU' x) := by rw [BU'.sum_repr]
        _ = ∑ x, BU'.repr (η j') x • g (BU' x) := by rw [map_sum]; simp_rw [map_smul]
    rw [hz]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem det_append_comp_eq_mul_det (ζ : Fin r → U) (η : Fin s → U') :
    B.det (Fin.append (f ∘ ζ) (g ∘ η)) = B.det (Fin.append (f ∘ BU) (g ∘ BU')) * BU.det ζ * BU'.det η := by
  rw [B.det_apply, B.det_apply, toMatrix_append_eq_mul_blockChangeOfFrameMatrix B BU BU' f g, Matrix.det_mul, det_blockChangeOfFrameMatrix, mul_assoc]

end

section

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
  (o : ContinuousTangentOrientation m M)

omit [IsManifold (𝓡 m) ∞ M] in
lemma continuous_det_basisFun : Continuous fun v : Fin m → EuclideanSpace ℝ (Fin m) =>
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det v := by
  have h : (fun v : Fin m → EuclideanSpace ℝ (Fin m) => (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det v) =
      fun v => Matrix.det (Matrix.of fun i j => v j i) := by
    funext v
    rw [Module.Basis.det_apply]
    congr 1
  rw [h]
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp (continuous_apply j)

theorem frameSign_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {γ : X → M}
    (hγ : ContinuousOn γ S) (ζ : X → Fin m → EuclideanSpace ℝ (Fin m))
    (hcont : ∀ i, ContinuousOn (fun x => (⟨γ x, ζ x i⟩ : TangentBundle (𝓡 m) M)) S)
    (hnd : ∀ x ∈ S, (tangentBasis (γ x)).det (fun i => (ζ x i : TangentSpace (𝓡 m) (γ x))) ≠ 0) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    frameSign (tangentBasis (γ x)) (o.toFun (γ x)) (fun i => (ζ x i : TangentSpace (𝓡 m) (γ x))) =
      frameSign (tangentBasis (γ y)) (o.toFun (γ y)) (fun i => (ζ y i : TangentSpace (𝓡 m) (γ y))) := by
  classical
  let σ : X → ℤ := fun x => frameSign (tangentBasis (γ x)) (o.toFun (γ x)) (fun i => (ζ x i : TangentSpace (𝓡 m) (γ x)))
  have hlc : ∀ x₀ ∈ S, ∀ᶠ x in 𝓝[S] x₀, σ x = σ x₀ := by
    intro x₀ hx₀
    let b := γ x₀
    let e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) b
    have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
    let B₀ : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    have hread : ∀ x, ∀ hxb : γ x ∈ e.baseSet, σ x = frameSign B₀ (Orientation.map (Fin m) (e.continuousLinearEquivAt ℝ (γ x) hxb).toLinearEquiv (o.toFun (γ x)))
        (fun i => (e ⟨γ x, ζ x i⟩).2) := by
      intro x hxb
      let g := (e.continuousLinearEquivAt ℝ (γ x) hxb).toLinearEquiv
      have h1 := frameSign_map (tangentBasis (γ x)) (o.toFun (γ x)) g (fun i => (ζ x i : TangentSpace (𝓡 m) (γ x)))
      show frameSign (tangentBasis (γ x)) (o.toFun (γ x)) (fun i => (ζ x i : TangentSpace (𝓡 m) (γ x))) = _
      rw [← h1, frameSign_eq_frameSign _ B₀]
      rfl
    have h1 : ∀ᶠ x in 𝓝[S] x₀, ∃ hxb : γ x ∈ e.baseSet,
        Orientation.map (Fin m) (e.continuousLinearEquivAt ℝ (γ x) hxb).toLinearEquiv (o.toFun (γ x)) =
          Orientation.map (Fin m) (e.continuousLinearEquivAt ℝ b hb).toLinearEquiv (o.toFun b) := (hγ x₀ hx₀).eventually (o.eventually_eq b)
    have hv : ContinuousWithinAt (fun x => fun i => (e ⟨γ x, ζ x i⟩).2) S x₀ :=
      continuousWithinAt_pi.2 fun i => ((FiberBundle.continuousWithinAt_totalSpace (EuclideanSpace ℝ (Fin m)) _).1 (hcont i x₀ hx₀)).2
    have hdet : ContinuousWithinAt (fun x => B₀.det fun i => (e ⟨γ x, ζ x i⟩).2) S x₀ := continuous_det_basisFun.continuousWithinAt.comp hv
      (mapsTo_univ _ _)
    have hnd₀ : B₀.det (fun i => (e ⟨γ x₀, ζ x₀ i⟩).2) ≠ 0 := by
      let g := (e.continuousLinearEquivAt ℝ b hb).toLinearEquiv
      have hg : ((tangentBasis (γ x₀)).map g).det (fun i => (e ⟨γ x₀, ζ x₀ i⟩).2) ≠ 0 := by
        rw [Module.Basis.det_map]
        have : (g.symm ∘ fun i => (e ⟨γ x₀, ζ x₀ i⟩).2) = fun i => (ζ x₀ i : TangentSpace (𝓡 m) (γ x₀)) := by
          funext i
          exact g.symm_apply_apply (ζ x₀ i)
        rw [this]; exact hnd x₀ hx₀
      exact (det_ne_zero_iff_det_ne_zero _ B₀ _).1 hg
    have h2 : ∀ᶠ x in 𝓝[S] x₀, realSign (B₀.det fun i => (e ⟨γ x, ζ x i⟩).2) = realSign (B₀.det fun i => (e ⟨γ x₀, ζ x₀ i⟩).2) := by
      rcases hnd₀.lt_or_gt with hlt | hgt
      · filter_upwards [hdet.eventually (Iio_mem_nhds hlt)] with x hx'
        rw [realSign_of_neg hx', realSign_of_neg hlt]
      · filter_upwards [hdet.eventually (Ioi_mem_nhds hgt)] with x hx'
        rw [realSign_of_pos hx', realSign_of_pos hgt]
    filter_upwards [h1, h2] with x hx1 hx2
    obtain ⟨hxb, hor⟩ := hx1
    rw [hread x hxb, hread x₀ hb, hor]
    unfold frameSign
    rw [hx2]
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hlc' : IsLocallyConstant (fun z : S => σ z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have := hlc z z.2
    rw [← eventually_nhds_subtype_iff] at this
    exact this
  exact hlc'.apply_eq_of_isPreconnected isPreconnected_univ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (mem_univ _) (mem_univ _)

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameOrientationSign
