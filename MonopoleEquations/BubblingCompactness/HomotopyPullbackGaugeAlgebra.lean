import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace HomotopyPullbackPotential
variable {r s : ℕ}

theorem toGaugeAlgebra_apply (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ =
    (fun a => imaginaryQuaternion fun k => ξ (Sum.inl (a, k)), fun b => (⟨0, ξ (Sum.inr b)⟩ : ℂ)) := rfl
theorem ofGaugeAlgebra_apply (w : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra w =
    WithLp.toLp 2 (Sum.elim (fun p => imCoords (w.1 p.1) p.2) fun b => (w.2 b).im) := rfl

theorem toGaugeAlgebra_ofGaugeAlgebra_commutator (x y : GaugeAmbientAlgebra r s) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (x * y - y * x)) = x * y - y * x := by
  refine Prod.ext (funext fun p => ?_) (funext fun b => ?_)
  · rw [toGaugeAlgebra_apply, ofGaugeAlgebra_apply]
    ext <;> simp [imaginaryQuaternion, imCoords, Quaternion.re_mul]; ring
  · rw [toGaugeAlgebra_apply, ofGaugeAlgebra_apply]
    apply Complex.ext <;> simp [mul_comm]

theorem toGaugeAlgebra_bracket (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  have : InfinitesimalGaugeAlgebra.bracket ξ η = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := by
    simp [InfinitesimalGaugeAlgebra.bracket]
  rw [this, toGaugeAlgebra_ofGaugeAlgebra_commutator]

theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun p => ?_) (funext fun b => ?_)
  · rw [toGaugeAlgebra_apply]; ext <;> simp [imaginaryQuaternion]
  · rw [toGaugeAlgebra_apply]; apply Complex.ext <;> simp

theorem adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

def toAmbientOneForm : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s :=
  ∑ n : Fin 4, (ContinuousLinearMap.smulRightL ℝ RealFourSpace (GaugeAmbientAlgebra r s) (EuclideanSpace.proj n)) ∘L
    InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) n

theorem toAmbientOneForm_apply (ξ : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : RealFourSpace) : toAmbientOneForm ξ w = ∑ n, w n • InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ n) := by
  simp [toAmbientOneForm]

theorem eq_sum_smul_single (p : RealFourSpace) : p = ∑ m, p m • EuclideanSpace.single m (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

theorem fderiv_comp_fderiv_sub_swap {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : E → F} {om : F → F →L[ℝ] X} {z : E} (u v : E) (hH : ContDiffAt ℝ 2 H z)
    (hom : DifferentiableAt ℝ om (H z)) :
    fderiv ℝ (fun w => om (H w) (fderiv ℝ H w v)) z u -
      fderiv ℝ (fun w => om (H w) (fderiv ℝ H w u)) z v =
    fderiv ℝ om (H z) (fderiv ℝ H z u) (fderiv ℝ H z v) -
      fderiv ℝ om (H z) (fderiv ℝ H z v) (fderiv ℝ H z u) := by
  have h1 : DifferentiableAt ℝ H z := hH.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hH.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hc : HasFDerivAt (fun w => om (H w)) (fderiv ℝ om (H z) ∘L fderiv ℝ H z) z :=
    hom.hasFDerivAt.comp z h1.hasFDerivAt
  have ha := hc.clm_apply (h2.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  have hb := hc.clm_apply (h2.hasFDerivAt.clm_apply (hasFDerivAt_const u z))
  rw [ha.fderiv, hb.fderiv]
  simp [hs u v]

theorem fderiv_conj_sub_fderiv_mul_star {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]
    {g α β : E → 𝔸} {z : E} (u v : E) (hg : ContDiffAt ℝ 2 g z) (hα : DifferentiableAt ℝ α z)
    (hβ : DifferentiableAt ℝ β z) (hgu : (fun w => fderiv ℝ g w u) =ᶠ[𝓝 z] fun w => g w * β w)
    (hst : star (β z) = -β z) :
    fderiv ℝ (fun w => g w * α w * star (g w) - fderiv ℝ g w v * star (g w)) z u =
      g z * (fderiv ℝ α z u - fderiv ℝ β z v + (β z * α z - α z * β z)) * star (g z) := by
  have h1 : DifferentiableAt ℝ g z := hg.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hgz : fderiv ℝ g z u = g z * β z := hgu.eq_of_nhds
  have hd : fderiv ℝ (fun w => fderiv ℝ g w u) z v = fderiv ℝ g z v * β z + g z * fderiv ℝ β z v := by
    rw [hgu.fderiv_eq]
    have hm : HasFDerivAt (fun w => g w * β w) _ z := h1.hasFDerivAt.mul' hβ.hasFDerivAt
    rw [hm.fderiv]; simp; abel
  have hd' : fderiv ℝ (fun w => fderiv ℝ g w u) z v = fderiv ℝ (fderiv ℝ g) z u v := by
    rw [(h2.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).fderiv]; simp [hs v u]
  have hA : HasFDerivAt (fun w => g w * α w * star (g w) - fderiv ℝ g w v * star (g w)) _ z :=
    ((h1.hasFDerivAt.mul' hα.hasFDerivAt).mul' h1.hasFDerivAt.star).sub
      ((h2.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).mul' h1.hasFDerivAt.star)
  rw [hA.fderiv]
  simp
  rw [hgz, ← hd', hd, star_mul, hst]
  noncomm_ring

end HomotopyPullbackPotential
end MonopoleEquations
