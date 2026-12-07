import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.ConnectionsAndCurvature.ParametricIntegralSmoothness
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.ConnectionsAndCurvature.TwoFormDecomposition
import MonopoleEquations.ConnectionsAndCurvature.SelfDualCodifferentialIdentities
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeCorrection
variable {r s : ℕ}

theorem toGaugeAlgebra_fst (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [ofGaugeAlgebra_inl, toGaugeAlgebra_fst, imCoords, imaginaryQuaternion]
  · simp [ofGaugeAlgebra_inr, toGaugeAlgebra_snd]
theorem toGaugeAlgebra_injective : Function.Injective (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) := fun x y h => by
  rw [← ofGaugeAlgebra_toGaugeAlgebra x, h, ofGaugeAlgebra_toGaugeAlgebra]
theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst, imaginaryQuaternion]
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd]
theorem toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = (1 / 2 : ℝ) • (g - star g) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst, ofGaugeAlgebra_inl, imCoords, imaginaryQuaternion] <;> ring
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd, ofGaugeAlgebra_inr] <;> ring
theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = g := by
  rw [toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, hg, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]; norm_num
theorem adjointAction_eq_ofGaugeAlgebra (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl
theorem toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g := by
  rw [adjointAction_eq_ofGaugeAlgebra, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  simp [star_mul, star_toGaugeAlgebra, mul_assoc]
theorem adjointAction_adjointAction_star {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
  apply toGaugeAlgebra_injective
  rw [toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, star_star,
    show g * (star g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g) * star g = (g * star g) * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * (g * star g) by
      simp only [mul_assoc], Unitary.mul_star_self_of_mem hg]
  simp
theorem adjointAction_star_adjointAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = ξ := by
  have := adjointAction_adjointAction_star (Unitary.star_mem hg) ξ
  rwa [star_star] at this

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem contDiff_adjointAction {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : ContDiff ℝ ∞ h) {u : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun y => InfinitesimalGaugeAlgebra.adjointAction (h y) (u y) := by
  have hs : ContDiff ℝ ∞ fun y => star (h y) :=
    (starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp hh
  simp only [adjointAction_eq_ofGaugeAlgebra]
  exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp ((hh.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp hu)).mul hs)

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, by simp [Frame.flat]⟩⟩
theorem flat_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (i : Fin 4) (f : RealFourSpace → A)
    (x : RealFourSpace) : Frame.flat.directionalDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem sum_smul_single (w : RealFourSpace) : ∑ m, w m • EuclideanSpace.single m (1 : ℝ) = w := by
  ext j; simp [Pi.single_apply]

theorem covariantDerivAlong_flat {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W)
    (i : Fin 4) (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantDerivAlong Frame.flat Γ i u x = fderiv ℝ u x (EuclideanSpace.single i 1) + Γ x i (u x) := rfl

theorem contract_covariantDeriv (A : GaugePotential r s) (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) (w : RealFourSpace) :
    contract w (covariantDeriv Frame.flat (adjointConnection A) ξ w) = fderiv ℝ ξ w w + InfinitesimalGaugeAlgebra.bracket (contract w (A w)) (ξ w) := by
  simp only [contract, covariantDeriv, covariantDerivAlong_flat, adjointConnection, PiLp.toLp_apply, smul_add, Finset.sum_add_distrib]
  congr 1
  · have h1 := congrArg (fderiv ℝ ξ w) (sum_smul_single w)
    rw [← h1]
    simp [map_sum, map_smul]
  · simp [map_sum, map_smul]

theorem map_contract {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (L : W →L[ℝ] W') (w : RealFourSpace) (v : CotangentTensor W) :
    L (contract w v) = ∑ m, w m • L (v m) := by
  simp [contract, map_sum, map_smul]

theorem contract_sub {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : RealFourSpace) (v v' : CotangentTensor W) :
    contract w (v - v') = contract w v - contract w v' := by
  simp [contract, smul_sub, Finset.sum_sub_distrib]

theorem contract_zero_left {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : CotangentTensor W) :
    contract (0 : RealFourSpace) v = 0 := by simp [contract]

theorem contDiff_contract {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X → RealFourSpace} {v : X → CotangentTensor W} (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun y => contract (p y) (v y) := by
  unfold contract
  refine ContDiff.sum fun m _ => ?_
  exact ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).contDiff.comp hp).smul ((piLpProj W m).contDiff.comp hv)

theorem covariantDerivAlong_adjointAction_gaugeTransform [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {h : RealFourSpace → GaugeAmbientAlgebra r s}
    (hh : IsSmoothUnitaryOn h univ) {u : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hu : ContDiff ℝ ∞ u) (i : Fin 4) (x : RealFourSpace) :
    covariantDerivAlong Frame.flat (adjointConnection (gaugeTransform Frame.flat h A)) i (fun y => InfinitesimalGaugeAlgebra.adjointAction (h y) (u y)) x =
      InfinitesimalGaugeAlgebra.adjointAction (h x) (covariantDerivAlong Frame.flat (adjointConnection A) i u x) :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A h (flat_isSmoothOn isOpen_univ) hA.contDiffOn
    hh).2.2.2.2.2.2.2 [i] u hu.contDiffOn x trivial

theorem contDiff_gaugeTransform_flat [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {h : RealFourSpace → GaugeAmbientAlgebra r s}
    (hh : IsSmoothUnitaryOn h univ) : ContDiff ℝ ∞ (gaugeTransform Frame.flat h A) :=
  contDiffOn_univ.1 ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A h (flat_isSmoothOn isOpen_univ)
    hA.contDiffOn hh).1

end RadialGaugeCorrection
end MonopoleEquations
