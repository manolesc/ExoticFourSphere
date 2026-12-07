import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace EquivariantMultilinearLift
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

abbrev CoeffSpace (n : ℕ) (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] : Type :=
  PiLp 2 (fun _ : Fin n => W')

def coeffInvolution {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') : CoeffSpace n W' →L[ℝ] CoeffSpace n W' :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => W')).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => σ' ∘L ∑ j, ⟪b j, σ (b i)⟫ • PiLp.proj 2 (fun _ : Fin n => W') j)

theorem coeffInvolution_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') (y : CoeffSpace n W')
    (i : Fin n) : coeffInvolution b σ σ' y i = σ' (∑ j, ⟪b j, σ (b i)⟫ • y j) := by
  simp [coeffInvolution]

def coordContraction {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) : W →L[ℝ] CoeffSpace n W' →L[ℝ] W' :=
  ∑ i, (innerSL ℝ (b i)).smulRight (PiLp.proj 2 (fun _ : Fin n => W') i)

theorem coordContraction_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) (x : W) (y : CoeffSpace n W') :
    coordContraction b x y = ∑ i, ⟪b i, x⟫ • y i := by
  simp [coordContraction]

theorem apply_cons_eq_sum_inner_smul {d n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) => W) W') (x : W) (v : Fin d → W) :
    f (Fin.cons x v) = ∑ j, ⟪b j, x⟫ • f (Fin.cons (b j) v) := by
  have h : ∀ y : W, f (Fin.cons y v) = f.curryLeft y v := fun y => rfl
  conv_lhs => rw [h, ← b.sum_repr' x]
  simp only [map_sum, map_smul, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, h]

theorem coordContraction_apply_coeffInvolution {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W')
    (hσ : ∀ w, σ (σ w) = w) (x : W) (y : CoeffSpace n W') :
    coordContraction b (σ x) (coeffInvolution b σ σ' y) = σ' (coordContraction b x y) := by
  have key : ∀ j, ∑ i, ⟪b i, σ x⟫ * ⟪b j, σ (b i)⟫ = ⟪b j, x⟫ := by
    intro j
    have : ⟪b j, σ (∑ i, ⟪b i, σ x⟫ • b i)⟫ = ∑ i, ⟪b i, σ x⟫ * ⟪b j, σ (b i)⟫ := by
      simp [map_sum, map_smul, inner_sum, inner_smul_right]
    rw [← this, b.sum_repr', hσ]
  simp only [coordContraction_apply, coeffInvolution_apply, ← map_smul, ← map_sum]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, key]

def curryLeftCoords {d n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) => W) W') :
    ContinuousMultilinearMap ℝ (fun _ : Fin d => W) (CoeffSpace n W') :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => W) _ _
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => W')).symm.toContinuousLinearMap
    (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin d => W) (fun i : Fin n =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (d + 1) => W) W' f (b i)))

theorem curryLeftCoords_apply {d n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) => W) W') (v : Fin d → W) (i : Fin n) :
    curryLeftCoords b f v i = f (Fin.cons (b i) v) := rfl

theorem contDiffOn_curryLeftCoords {d n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W)
    {β : ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) => W) W'} {O : Set ℂ}
    (hβ : ContDiffOn ℝ ∞ β O) : ContDiffOn ℝ ∞ (fun z => curryLeftCoords b (β z)) O := by
  unfold curryLeftCoords
  refine (ContinuousLinearMap.contDiff _).comp_contDiffOn ?_
  refine (LinearIsometryEquiv.contDiff _).comp_contDiffOn ?_
  refine contDiffOn_pi.2 fun i => ?_
  exact ((LinearIsometryEquiv.contDiff _).comp_contDiffOn hβ).clm_apply contDiffOn_const

theorem curryLeftCoords_comp_eq_coeffInvolution {d n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W')
    (hσ : ∀ w, σ (σ w) = w) (f g : ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) => W) W')
    (hfg : ∀ v : Fin (d + 1) → W, f (fun i => σ (v i)) = σ' (g v)) (v : Fin d → W) :
    curryLeftCoords b f (fun i => σ (v i)) = coeffInvolution b σ σ' (curryLeftCoords b g v) := by
  ext i
  rw [curryLeftCoords_apply, coeffInvolution_apply]
  have hc : (Fin.cons (b i) (fun k => σ (v k)) : Fin (d + 1) → W) =
      fun k => σ ((Fin.cons (σ (b i)) v : Fin (d + 1) → W) k) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [hσ]
    · simp
  rw [hc, hfg, apply_cons_eq_sum_inner_smul b g (σ (b i)) v]
  simp only [curryLeftCoords_apply]

end EquivariantMultilinearLift
end MonopoleEquations
