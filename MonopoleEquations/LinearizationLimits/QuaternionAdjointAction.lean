import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace QuotientOrthogonalRepresentation
variable {r s : ℕ}

theorem adjointAction_apply (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem mul_apply_eq_apply_apply (A B : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (x : InfinitesimalGaugeAlgebra r s) : (A * B) x = A (B x) := rfl

theorem adjointAction_eq_comp_mulLeftRight : (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) = fun g =>
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) g
      (starCLM g) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) := rfl

theorem toGaugeAlgebra_fst_apply (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [ofGaugeAlgebra_inl, toGaugeAlgebra_fst_apply, imCoords, imaginaryQuaternion]
  · simp [ofGaugeAlgebra_inr, toGaugeAlgebra_snd]
theorem toGaugeAlgebra_injective : Function.Injective (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) := fun x y h => by
  rw [← ofGaugeAlgebra_toGaugeAlgebra x, h, ofGaugeAlgebra_toGaugeAlgebra]
theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst_apply, imaginaryQuaternion]
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd]
theorem toGaugeAlgebra_ofGaugeAlgebra_eq_smul_sub_star (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = (1 / 2 : ℝ) • (g - star g) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst_apply, ofGaugeAlgebra_inl, imCoords, imaginaryQuaternion] <;> ring
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd, ofGaugeAlgebra_inr] <;> ring
theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = g := by
  rw [toGaugeAlgebra_ofGaugeAlgebra_eq_smul_sub_star, hg, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]; norm_num
theorem toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g := by
  rw [adjointAction_apply, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  simp [star_mul, star_toGaugeAlgebra, mul_assoc]
theorem adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s) = 1 := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  simp [toGaugeAlgebra_adjointAction]
theorem adjointAction_mul (g h : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction (g * h) = InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction h := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  rw [mul_apply_eq_apply_apply, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, star_mul]; noncomm_ring
theorem contDiff_adjointAction : ContDiff ℝ ∞ (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) := by
  rw [adjointAction_eq_comp_mulLeftRight]
  exact contDiff_const.clm_comp (((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)).contDiff.clm_apply
    starCLM.contDiff).clm_comp contDiff_const)

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c p => by ext <;> simp }

theorem quaternionCoords_eq_inner (p : ℍ) (m : Fin 4) : quaternionCoords p m = ⟪quaternionBasis m, p⟫ := by
  fin_cases m <;> simp [quaternionCoords, quaternionBasis, Quaternion.inner_def]
theorem imCoords_eq_inner (p : ℍ) (k : Fin 3) : imCoords p k = ⟪imaginaryUnits k, p⟫ := by
  fin_cases k <;> simp [imCoords, imaginaryUnits, Quaternion.inner_def]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem contDiff_piLpCLM {ι : Type} [Fintype ι] {f : E → ι → (A →L[ℝ] W)}
    (hf : ∀ j, ContDiff ℝ ∞ (fun y => f y j)) : ContDiff ℝ ∞ (fun y => piLpCLM (f y)) := by
  classical
  have : (fun y => piLpCLM (f y)) = fun y => ∑ j, ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : ι => W)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℝ (fun _ : ι => W) j) ∘L
      f y j := by
    funext y; ext a k
    simp [piLpCLM, Pi.single_apply]
  rw [this]
  exact ContDiff.sum fun j _ => contDiff_const.clm_comp (hf j)

theorem contDiff_leftRightMulCLM {p q : E → ℍ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun x => leftRightMulCLM (p x) (q x)) := by
  unfold leftRightMulCLM
  apply contDiff_piLpCLM
  intro m
  refine ContDiff.sum fun n _ => ?_
  have hs : ContDiff ℝ ∞ (fun x => star (q x)) := quaternionStarCLM.contDiff.comp hq
  have hc : ContDiff ℝ ∞ (fun x => leftRightMulMatrix (p x) (q x) m n) := by
    simp only [leftRightMulMatrix, quaternionCoords_eq_inner]
    exact contDiff_const.inner ℝ ((hp.mul contDiff_const).mul hs)
  exact hc.smul contDiff_const

theorem contDiff_selfDualTensorMap {q : E → ℍ} {κ : E → W →L[ℝ] W'} (hq : ContDiff ℝ ∞ q) (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (fun x => selfDualTensorMap (q x) (κ x)) := by
  unfold selfDualTensorMap
  apply contDiff_piLpCLM
  intro a
  refine ContDiff.sum fun b _ => ?_
  have hs : ContDiff ℝ ∞ (fun x => star (q x)) := quaternionStarCLM.contDiff.comp hq
  have hc : ContDiff ℝ ∞ (fun x => conjImMatrix (q x) a b) := by
    simp only [conjImMatrix, imCoords_eq_inner]
    exact contDiff_const.inner ℝ ((hq.mul contDiff_const).mul hs)
  exact hc.smul (hκ.clm_comp contDiff_const)

theorem contDiff_cotangentTensorMap {O : E → RealFourSpace →L[ℝ] RealFourSpace} {κ : E → W →L[ℝ] W'} (hO : ContDiff ℝ ∞ O)
    (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (fun x => pullbackTensorMap (O x) (κ x)) := by
  unfold pullbackTensorMap
  apply contDiff_piLpCLM
  intro i
  refine ContDiff.sum fun j _ => ?_
  exact ContDiff.smul ((contDiff_piLp 2).mp (hO.clm_apply contDiff_const) j)
    (hκ.clm_comp contDiff_const)

theorem cotangentTensorMap_one_one : pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (1 : W →L[ℝ] W) = 1 := by
  ext1 w; refine PiLp.ext fun i => ?_
  simp [pullbackTensorMap, ite_smul]

def blockDiagonal (f : W →L[ℝ] W) (g : W' →L[ℝ] W') : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' :=
  orthogonalSumProd (f ∘L orthogonalSumFst W W') (g ∘L orthogonalSumSnd W W')

theorem blockDiagonal_apply_fst (f : W →L[ℝ] W) (g : W' →L[ℝ] W') (w : OrthogonalSum W W') : (blockDiagonal f g w).fst = f w.fst := rfl
theorem blockDiagonal_apply_snd (f : W →L[ℝ] W) (g : W' →L[ℝ] W') (w : OrthogonalSum W W') : (blockDiagonal f g w).snd = g w.snd := rfl

theorem orthogonalSum_ext {u v : OrthogonalSum W W'} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem blockDiagonal_one : blockDiagonal (1 : W →L[ℝ] W) (1 : W' →L[ℝ] W') = 1 :=
  ContinuousLinearMap.ext fun _ => orthogonalSum_ext rfl rfl

theorem blockDiagonal_mul (f f' : W →L[ℝ] W) (g g' : W' →L[ℝ] W') : blockDiagonal (f * f') (g * g') = blockDiagonal f g * blockDiagonal f' g' :=
  ContinuousLinearMap.ext fun _ => orthogonalSum_ext rfl rfl

theorem norm_blockDiagonal_apply {f : W →L[ℝ] W} {g : W' →L[ℝ] W'} (hf : ∀ v, ‖f v‖ = ‖v‖) (hg : ∀ v, ‖g v‖ = ‖v‖)
    (w : OrthogonalSum W W') : ‖blockDiagonal f g w‖ = ‖w‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, blockDiagonal_apply_fst, blockDiagonal_apply_snd, hf, hg]

theorem contDiff_blockDiagonal {f : E → W →L[ℝ] W} {g : E → W' →L[ℝ] W'} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => blockDiagonal (f x) (g x)) := by
  unfold blockDiagonal orthogonalSumProd
  have e : (fun x => (f x ∘L orthogonalSumFst W W').prod (g x ∘L orthogonalSumSnd W W')) = fun x =>
      ContinuousLinearMap.inl ℝ W W' ∘L (f x ∘L orthogonalSumFst W W') + ContinuousLinearMap.inr ℝ W W' ∘L (g x ∘L orthogonalSumSnd W W') := by
    funext x; ext <;> simp
  have h : ContDiff ℝ ∞ (fun x => (f x ∘L orthogonalSumFst W W').prod (g x ∘L orthogonalSumSnd W W')) := by
    rw [e]
    exact (contDiff_const.clm_comp (hf.clm_comp contDiff_const)).add
      (contDiff_const.clm_comp (hg.clm_comp contDiff_const))
  exact contDiff_const.clm_comp h
end

end QuotientOrthogonalRepresentation
end MonopoleEquations
