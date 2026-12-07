import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace AnticommutingSymbolPairs

theorem conj_central_mul_eq {z : ℍ} (hc : ∀ w : ℍ, z * w = w * z) (hu : z * star z = 1) (p y : ℍ) :
    (z * p) * y * star (z * p) = p * y * star p := by
  calc (z * p) * y * star (z * p) = z * (p * y * star p) * star z := by
        rw [star_mul]; simp only [mul_assoc]
    _ = p * y * star p * (z * star z) := by rw [hc]; simp only [mul_assoc]
    _ = p * y * star p := by rw [hu, mul_one]

theorem conj_eq_self_of_central_unit {z : ℍ} (hc : ∀ w : ℍ, z * w = w * z) (hu : z * star z = 1) (y : ℍ) :
    z * y * star z = y := by
  simpa using conj_central_mul_eq hc hu 1 y

theorem conjImMatrix_central_mul {z : ℍ} (hc : ∀ w : ℍ, z * w = w * z) (hu : z * star z = 1) (p : ℍ) :
    conjImMatrix (z * p) = conjImMatrix p := by
  funext k l; unfold conjImMatrix; rw [conj_central_mul_eq hc hu]

theorem selfDualTensorMap_central_mul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {z : ℍ} (hc : ∀ w : ℍ, z * w = w * z)
    (hu : z * star z = 1) (p : ℍ) (κ : W →L[ℝ] W') : selfDualTensorMap (z * p) κ = selfDualTensorMap p κ := by
  unfold selfDualTensorMap; rw [conjImMatrix_central_mul hc hu]

variable {r s : ℕ}

theorem central_unit_of_isIneffectiveCentral {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) (i : Fin r) :
    (∀ w : ℍ, z.2.2.1 i * w = w * z.2.2.1 i) ∧ z.2.2.1 i * star (z.2.2.1 i) = 1 := by
  refine ⟨fun w => ?_, ?_⟩
  · have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2.1 i)
      (hz.2.1 ((0 : ℍ), (0 : ℍ), ((Pi.single i w : Fin r → ℍ), (0 : Fin s → ℂ))))
    simpa using this
  · have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2.1 i) (Unitary.mul_star_self_of_mem hz.1)
    simpa using this

theorem quaternionComponent_unit_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (i : Fin r) :
    star (k.2.2.1 i) * k.2.2.1 i = 1 ∧ k.2.2.1 i * star (k.2.2.1 i) = 1 ∧ ‖k.2.2.1 i‖ = 1 := by
  have h1 : star (k.2.2.1 i) * k.2.2.1 i = 1 := by
    have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2.1 i) (Unitary.star_mul_self_of_mem hk)
    simpa using this
  have h2 : k.2.2.1 i * star (k.2.2.1 i) = 1 := by
    have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2.1 i) (Unitary.mul_star_self_of_mem hk)
    simpa using this
  exact ⟨h1, h2, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 h1⟩

theorem contDiffOn_quaternionComponent {U : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k U) (i : Fin r) :
    ContDiffOn ℝ ∞ (fun x => (k x).2.2.1 i) U :=
  ((contDiff_apply ℝ ℍ i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).comp_contDiffOn hk

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c p => by ext <;> simp }

theorem imCoords_eq_inner (p : ℍ) (a : Fin 3) : imCoords p a = ⟪imaginaryUnits a, p⟫ := by
  fin_cases a <;> simp [imCoords, imaginaryUnits, Quaternion.inner_def]

theorem contDiffOn_piLpCLM {A W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {U : Set RealFourSpace} {ι : Type} [Fintype ι] {f : RealFourSpace → ι → (A →L[ℝ] W)}
    (hf : ∀ j, ContDiffOn ℝ ∞ (fun y => f y j) U) :
    ContDiffOn ℝ ∞ (fun y => piLpCLM (f y)) U := by
  classical
  have : (fun y => piLpCLM (f y)) = fun y => ∑ j, ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => W)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℝ (fun _ : ι => W) j) ∘L f y j := by
    funext y; ext a k
    simp [piLpCLM, Pi.single_apply]
  rw [this]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.clm_comp (hf j)

theorem contDiffOn_selfDualTensorMap {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U : Set RealFourSpace}
    {p : RealFourSpace → ℍ} {κ : RealFourSpace → (W →L[ℝ] W)}
    (hp : ContDiffOn ℝ ∞ p U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun x => selfDualTensorMap (p x) (κ x)) U := by
  unfold selfDualTensorMap
  apply contDiffOn_piLpCLM
  intro a
  apply ContDiffOn.sum
  intro b _
  have hs : ContDiffOn ℝ ∞ (fun x => star (p x)) U :=
    quaternionStarCLM.contDiff.comp_contDiffOn hp
  have : ContDiffOn ℝ ∞ (fun x => p x * imaginaryUnits b * star (p x)) U :=
    (hp.mul contDiffOn_const).mul hs
  have ha : ContDiffOn ℝ ∞ (fun x => conjImMatrix (p x) a b) U := by
    simp only [conjImMatrix, imCoords_eq_inner]
    exact contDiffOn_const.inner ℝ this
  exact ha.smul (hκ.clm_comp contDiffOn_const)

theorem contDiffOn_mulLeftRight_star {U : Set RealFourSpace} {p : RealFourSpace → ℍ} (hp : ContDiffOn ℝ ∞ p U) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.mulLeftRight ℝ ℍ (p x) (star (p x))) U :=
  ((ContinuousLinearMap.mulLeftRight ℝ ℍ).contDiff.comp_contDiffOn hp).clm_apply
    (quaternionStarCLM.contDiff.comp_contDiffOn hp)

theorem mulLeftRight_star_mul_of_mul_eq_central_mul {p q r z : ℍ} (hc : ∀ w : ℍ, z * w = w * z) (hu : z * star z = 1)
    (h : p * q = z * r) :
    ContinuousLinearMap.mulLeftRight ℝ ℍ p (star p) * ContinuousLinearMap.mulLeftRight ℝ ℍ q (star q) =
      ContinuousLinearMap.mulLeftRight ℝ ℍ r (star r) := by
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mulLeftRight_apply]
  rw [← conj_central_mul_eq hc hu r y, ← h, star_mul]
  simp only [mul_assoc]

theorem mulLeftRight_star_central_eq_one {z : ℍ} (hc : ∀ w : ℍ, z * w = w * z) (hu : z * star z = 1) :
    ContinuousLinearMap.mulLeftRight ℝ ℍ z (star z) = 1 := by
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.one_apply]
  exact conj_eq_self_of_central_unit hc hu y

theorem isInvertible_of_mul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E →L[ℝ] E}
    (h1 : f * g = 1) (h2 : g * f = 1) : f.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse f g
    (fun v => by simpa using congrArg (fun T : E →L[ℝ] E => T v) h2)
    (fun v => by simpa using congrArg (fun T : E →L[ℝ] E => T v) h1), rfl⟩

theorem mulSingle_mem_unitary {p : ℍ} (hp : ‖p‖ = 1) (i : Fin r) : GaugeAmbientAlgebra.mulSingle (s := s) i p ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => by simp [GaugeAmbientAlgebra.mulSingle]⟩
  by_cases h : a = i
  · subst h; simp [GaugeAmbientAlgebra.mulSingle, hp]
  · simp [GaugeAmbientAlgebra.mulSingle, h]

theorem contDiffOn_mulSingle {U : Set RealFourSpace} {p : RealFourSpace → ℍ} (hp : ContDiffOn ℝ ∞ p U) (i : Fin r) :
    ContDiffOn ℝ ∞ (fun x => GaugeAmbientAlgebra.mulSingle (s := s) i (p x)) U := by
  unfold GaugeAmbientAlgebra.mulSingle
  refine ContDiffOn.prodMk ?_ contDiffOn_const
  refine contDiffOn_pi.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using hp
  · simpa [Pi.mulSingle_apply, h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : RealFourSpace => (1 : ℍ)) U)

theorem mulSingle_mul_comm_of_conj {g : GaugeAmbientAlgebra r s} {pa pb : ℍ} (i : Fin r) (h : pa = g.1 i * pb * star (g.1 i))
    (hu : star (g.1 i) * g.1 i = 1) : GaugeAmbientAlgebra.mulSingle i pa * g = g * GaugeAmbientAlgebra.mulSingle i pb := by
  refine Prod.ext (funext fun j => ?_) (funext fun b => by simp [GaugeAmbientAlgebra.mulSingle])
  by_cases hj : j = i
  · subst hj; simp [GaugeAmbientAlgebra.mulSingle, h, mul_assoc, hu]
  · simp [GaugeAmbientAlgebra.mulSingle, hj]

end AnticommutingSymbolPairs
end MonopoleEquations
