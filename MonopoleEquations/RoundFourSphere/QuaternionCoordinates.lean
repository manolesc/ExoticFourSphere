import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ}

theorem toQuaternion_add (x y : RealFourSpace) : toQuaternion (x + y) = toQuaternion x + toQuaternion y := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (x : RealFourSpace) : toQuaternion (c • x) = c • toQuaternion x := by ext <;> simp [toQuaternion]
def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := LinearMap.toContinuousLinearMap ⟨⟨toQuaternion, toQuaternion_add⟩, toQuaternion_smul⟩
@[simp] theorem toQuaternionCLM_apply (y : RealFourSpace) : toQuaternionCLM y = toQuaternion y := rfl
theorem ofQuaternion_add (p q : ℍ) : ofQuaternion (p + q) = ofQuaternion p + ofQuaternion q := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
def ofQuaternionCLM : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap ⟨⟨ofQuaternion, ofQuaternion_add⟩, ofQuaternion_smul⟩
@[simp] theorem ofQuaternionCLM_apply (p : ℍ) : ofQuaternionCLM p = ofQuaternion p := rfl
@[simp] theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := by ext <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
@[simp] theorem ofQuaternion_toQuaternion (y : RealFourSpace) : ofQuaternion (toQuaternion y) = y := by ext i; fin_cases i <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
theorem toQuaternion_sub (x y : RealFourSpace) : toQuaternion (x - y) = toQuaternion x - toQuaternion y := map_sub toQuaternionCLM x y
theorem toQuaternion_zero : toQuaternion (0 : RealFourSpace) = 0 := map_zero toQuaternionCLM
theorem toQuaternion_injective {x y : RealFourSpace} (h : toQuaternion x = toQuaternion y) : x = y := by
  rw [← ofQuaternion_toQuaternion x, h, ofQuaternion_toQuaternion]

theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Quaternion.normSq_def']
  simp [toQuaternion, Fin.sum_univ_four]
theorem norm_ofQuaternion (p : ℍ) : ‖ofQuaternion p‖ = ‖p‖ := by rw [← norm_toQuaternion, toQuaternion_ofQuaternion]
theorem quaternionNegInv_quaternionNegInv (y : RealFourSpace) : quaternionNegInv (quaternionNegInv y) = y := by simp [quaternionNegInv]
theorem norm_quaternionNegInv (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := by simp [quaternionNegInv, norm_ofQuaternion, norm_toQuaternion]
theorem toQuaternion_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : toQuaternion w ≠ 0 := by
  intro h; apply hw; rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero]
theorem toQuaternion_quaternionNegInv (y : RealFourSpace) : toQuaternion (quaternionNegInv y) = -(toQuaternion y)⁻¹ := by simp [quaternionNegInv]
theorem quaternionNegInv_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : quaternionNegInv w ≠ 0 := by
  intro h; have := norm_quaternionNegInv w; rw [h, norm_zero] at this
  exact (inv_ne_zero (norm_ne_zero_iff.2 hw)) this.symm
theorem contDiffOn_quaternionNegInv : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (toQuaternion w) (toQuaternion_ne_zero hw))
  simp only [Ring.inverse_eq_inv', Units.val_mk0] at h0
  have h : ContDiffAt ℝ ∞ (fun q : ℍ => -q⁻¹) (toQuaternionCLM w) := h0.neg
  have : quaternionNegInv = ofQuaternionCLM ∘ (fun q : ℍ => -q⁻¹) ∘ toQuaternionCLM := rfl
  rw [this]
  exact ofQuaternionCLM.contDiff.contDiffAt.comp w (h.comp w toQuaternionCLM.contDiff.contDiffAt)
theorem contDiffAt_quaternionNegInv {w : RealFourSpace} (hw : w ≠ 0) : ContDiffAt ℝ ∞ quaternionNegInv w :=
  contDiffOn_quaternionNegInv.contDiffAt (isOpen_compl_singleton.mem_nhds hw)

theorem toQuaternion_leftRightMulCLM (a b : ℍ) (v : RealFourSpace) : toQuaternion (leftRightMulCLM a b v) = a * toQuaternion v * star b := by
  ext <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, toQuaternion, Fin.sum_univ_four] <;> ring
theorem leftRightMulCLM_eq_ofQuaternion (a b : ℍ) (v : RealFourSpace) : leftRightMulCLM a b v = ofQuaternion (a * toQuaternion v * star b) := by
  rw [← toQuaternion_leftRightMulCLM, ofQuaternion_toQuaternion]
theorem norm_leftRightMulCLM_one (p : ℍ) (y : RealFourSpace) : ‖leftRightMulCLM p 1 y‖ = ‖p‖ * ‖y‖ := by
  rw [← norm_toQuaternion, toQuaternion_leftRightMulCLM]; simp [norm_mul, norm_toQuaternion]
theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = ContinuousLinearMap.id ℝ RealFourSpace := by
  ext1 y; apply toQuaternion_injective; rw [toQuaternion_leftRightMulCLM]; simp
theorem contDiff_leftRightMulCLM_one : ContDiff ℝ ∞ (fun z : ℍ × RealFourSpace => leftRightMulCLM z.1 1 z.2) := by
  have : (fun z : ℍ × RealFourSpace => leftRightMulCLM z.1 1 z.2) = fun z => ofQuaternionCLM (z.1 * toQuaternionCLM z.2) := by
    funext z; rw [leftRightMulCLM_eq_ofQuaternion]; simp
  rw [this]
  exact ofQuaternionCLM.contDiff.comp (contDiff_fst.mul (toQuaternionCLM.contDiff.comp contDiff_snd))

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem cotangentTensorMap_id_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ W) a i = contract (O (EuclideanSpace.single i 1)) a := by
  simp [pullbackTensorMap, contract]
theorem contract_single (i : Fin 4) (a : CotangentTensor W) : contract (EuclideanSpace.single i (1 : ℝ)) a = a i := by
  simp [contract]
theorem contract_add (u u' : RealFourSpace) (a : CotangentTensor W) : contract (u + u') a = contract u a + contract u' a := by
  simp [contract, add_smul, Finset.sum_add_distrib]
theorem contract_smul (c : ℝ) (u : RealFourSpace) (a : CotangentTensor W) : contract (c • u) a = c • contract u a := by
  simp [contract, Finset.smul_sum, smul_smul]
theorem contract_zero (a : CotangentTensor W) : contract (0 : RealFourSpace) a = 0 := by simp [contract]
theorem contract_cotangentTensorMap (u : RealFourSpace) (O : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    contract u (pullbackTensorMap O (ContinuousLinearMap.id ℝ W) a) = contract (O u) a := by
  have hu : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul]
  have hs : ∀ (S : Finset (Fin 4)) (f : Fin 4 → RealFourSpace), contract (∑ i ∈ S, f i) a = ∑ i ∈ S, contract (f i) a := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [contract_zero]
    | insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, contract_add, ih]
  rw [hs]
  simp only [contract_smul, ← cotangentTensorMap_id_apply]
  rfl
theorem cotangentTensorMap_cotangentTensorMap (O1 O2 : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    pullbackTensorMap O1 (ContinuousLinearMap.id ℝ W) (pullbackTensorMap O2 (ContinuousLinearMap.id ℝ W) a) =
      pullbackTensorMap (O2 ∘L O1) (ContinuousLinearMap.id ℝ W) a := by
  ext i; rw [cotangentTensorMap_id_apply, cotangentTensorMap_id_apply, contract_cotangentTensorMap]; rfl
theorem cotangentTensorMap_id_id (a : CotangentTensor W) :
    pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ W) a = a := by
  ext i; rw [cotangentTensorMap_id_apply]; simp [contract_single]
end

end SimilarityTransformedPotential
end MonopoleEquations

namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ}

theorem gaugeTransform_congr {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (hg : g =ᶠ[𝓝 x] g')
    (hA : A x = A' x) : gaugeTransform Frame.flat g A x = gaugeTransform Frame.flat g' A' x := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.fderiv_eq, hg.eq_of_nhds, hA]
theorem gaugeTransform_congr_potential {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (hA : A x = A' x) :
    gaugeTransform Frame.flat g A x = gaugeTransform Frame.flat g A' x := gaugeTransform_congr (EventuallyEq.refl _ _) hA
theorem pullbackPotential_congr_potential {A A' : GaugePotential r s} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}
    (h : A (ψ x) = A' (ψ x)) : pullbackPotential A ψ O x = pullbackPotential A' ψ O x := by simp only [pullbackPotential, h]
theorem pullbackPotential_congr_map {A : GaugePotential r s} {ψ ψ' : RealFourSpace → RealFourSpace} {x : RealFourSpace} (h : ψ =ᶠ[𝓝 x] ψ') :
    pullbackPotential A ψ (fderiv ℝ ψ) x = pullbackPotential A ψ' (fderiv ℝ ψ') x := by
  simp only [pullbackPotential, h.fderiv_eq, h.eq_of_nhds]
theorem pullbackPotential_pullbackPotential {A : GaugePotential r s} {f h : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hf : DifferentiableAt ℝ f (h x))
    (hh : DifferentiableAt ℝ h x) :
    pullbackPotential (pullbackPotential A f (fderiv ℝ f)) h (fderiv ℝ h) x = pullbackPotential A (f ∘ h) (fderiv ℝ (f ∘ h)) x := by
  simp only [pullbackPotential, fderiv_comp x hf hh, cotangentTensorMap_cotangentTensorMap, Function.comp]
theorem adjointAction_apply (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]
theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]
theorem gaugeTransform_one (A : GaugePotential r s) : gaugeTransform Frame.flat (fun _ => 1) A = A := by
  funext x; ext i : 1
  simp [gaugeTransform, Frame.directionalDeriv, adjointAction_apply, ofGaugeAlgebra_toGaugeAlgebra]

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }
theorem contDiff_star_gaugeAmbientAlgebra : ContDiff ℝ ∞ (fun g : GaugeAmbientAlgebra r s => star g) :=
  (starCLM (r := r) (s := s)).contDiff

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem contDiffOn_fderiv_snd {S : Set (ℝ × RealFourSpace)} (hS : IsOpen S) {F : ℝ × RealFourSpace → W} (hF : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => fderiv ℝ (fun y => F (z.1, y)) z.2) S := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × RealFourSpace) (y : RealFourSpace) => F (z.1, y)) (z, z.2) := by
    have : (Function.uncurry fun (z : ℝ × RealFourSpace) (y : RealFourSpace) => F (z.1, y)) =
        F ∘ fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2) := rfl
    rw [this]
    exact (hF.contDiffAt (hS.mem_nhds hz)).comp _ (by fun_prop)
  exact ContDiffAt.fderiv h1 contDiffAt_snd (by simp)
end

theorem contDiffOn_gaugeTransform_param {S : Set (ℝ × RealFourSpace)} (hS : IsOpen S) {G : ℝ × RealFourSpace → GaugeAmbientAlgebra r s}
    {P : ℝ × RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hG : ContDiffOn ℝ ∞ G S) (hP : ContDiffOn ℝ ∞ P S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      gaugeTransform Frame.flat (fun y => G (z.1, y)) (fun y => P (z.1, y)) z.2) S := by
  rw [contDiffOn_piLp]
  intro i
  have hd := (contDiffOn_fderiv_snd hS hG).clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1:ℝ)))
  have hPi : ContDiffOn ℝ ∞ (fun z => P z i) S := ((contDiffOn_piLp _).1 hP) i
  have e : (fun z : ℝ × RealFourSpace => (gaugeTransform Frame.flat (fun y => G (z.1, y)) (fun y => P (z.1, y)) z.2) i) =
      fun z => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (G z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (P z i) * star (G z)) -
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (fun y => G (z.1, y)) z.2 (EuclideanSpace.single i 1) * star (G z)) := by
    funext z; simp [gaugeTransform, Frame.directionalDeriv, Frame.basisVector, Frame.flat, adjointAction_apply]
  rw [e]
  have hs := contDiff_star_gaugeAmbientAlgebra.comp_contDiffOn hG
  exact (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn ((hG.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn hPi)).mul hs)).sub
    (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn (hd.mul hs))

theorem contDiffOn_pullbackPotential_param {S S' : Set (ℝ × RealFourSpace)} {Ψ : ℝ × RealFourSpace → RealFourSpace} {Om : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    {P : ℝ × RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hΨ : ContDiffOn ℝ ∞ Ψ S)
    (hO : ∀ i, ContDiffOn ℝ ∞ (fun z => Om z (EuclideanSpace.single i 1)) S)
    (hP : ContDiffOn ℝ ∞ P S') (hm : MapsTo (fun z => (z.1, Ψ z)) S S') :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      pullbackPotential (fun y => P (z.1, y)) (fun y => Ψ (z.1, y)) (fun y => Om (z.1, y)) z.2) S := by
  rw [contDiffOn_piLp]
  intro i
  have hPc : ContDiffOn ℝ ∞ (fun z => P (z.1, Ψ z)) S := hP.comp (contDiffOn_fst.prodMk hΨ) hm
  have e : (fun z : ℝ × RealFourSpace =>
      (pullbackPotential (fun y => P (z.1, y)) (fun y => Ψ (z.1, y)) (fun y => Om (z.1, y)) z.2) i) =
      fun z => ∑ j, (Om z (EuclideanSpace.single i 1)) j • P (z.1, Ψ z) j := by
    funext z; simp [pullbackPotential, pullbackTensorMap]
  rw [e]
  refine ContDiffOn.sum fun j _ => ?_
  exact (((contDiffOn_piLp _).1 (hO i)) j).smul (((contDiffOn_piLp _).1 hPc) j)

end SimilarityTransformedPotential
end MonopoleEquations
