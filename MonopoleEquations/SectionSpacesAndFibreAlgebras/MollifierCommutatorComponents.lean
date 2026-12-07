import MonopoleEquations.SectionSpacesAndFibreAlgebras.CommutatorBoundInduction
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma integrable_norm_sq {g : RealFourSpace → X} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun x => ‖g x‖ ^ 2) :=
  (hg.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_of_forall_eq_zero_imp hs fun x h => by simp [h])
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def coordinateTensor (m : Fin 4) : W →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ)

def coefficientComponent (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (m : Fin 4) (x : RealFourSpace) : W →L[ℝ] W' := (a x).comp (coordinateTensor m)

lemma apply_eq_sum_coefficientComponent (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (x : RealFourSpace) (L : RealFourSpace →L[ℝ] W) :
    a x L = ∑ m, coefficientComponent a m x (L (coordVector m)) := by
  conv_lhs => rw [continuousLinearMap_eq_sum_smulRight L]
  rw [map_sum]; rfl

lemma contDiff_coefficientComponent {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (m : Fin 4) :
    ContDiff ℝ ∞ (coefficientComponent a m) :=
  ha.clm_comp contDiff_const

lemma hasCompactSupport_coefficientComponent {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} (ha : HasCompactSupport a) (m : Fin 4) :
    HasCompactSupport (coefficientComponent a m) :=
  hasCompactSupport_of_forall_eq_zero_imp ha fun x h => by simp [coefficientComponent, h]

def mollifierDerivCommutator (ρ : RealFourSpace → ℝ) (n : ℕ) (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (f : RealFourSpace → W) (m : Fin 4) (x : RealFourSpace) :
    W' :=
  coefficientComponent a m x (fderiv ℝ (convolve (rescaledMollifier ρ n) f) x (coordVector m)) -
    convolve (rescaledMollifier ρ n) (fun y => coefficientComponent a m y (fderiv ℝ f y (coordVector m))) x

variable [Fact MollifierConvolutionEstimates] {ρ : RealFourSpace → ℝ} {K : Set RealFourSpace}

lemma mollifierCommutator_eq_sum_add_sub (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n : ℕ) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (has : HasCompactSupport a) (hb : ContDiff ℝ ∞ b)
    {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) (x : RealFourSpace) :
    mollifierCommutator ρ n a b f x = ∑ m, mollifierDerivCommutator ρ n a f m x +
      (b x (convolve (rescaledMollifier ρ n) f x) - convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x) := by
  have hc := (contDiff_rescaledMollifier hρ n).continuous
  have hh : ∀ m, ContDiff ℝ ∞ (fun y => coefficientComponent a m y (fderiv ℝ f y (coordVector m))) := fun m =>
    (contDiff_coefficientComponent ha m).clm_apply (contDiff_coordDeriv hf m)
  have hhs : ∀ m, HasCompactSupport (fun y => coefficientComponent a m y (fderiv ℝ f y (coordVector m))) := fun m =>
    hasCompactSupport_of_forall_eq_zero_imp (hasCompactSupport_coefficientComponent has m) fun y h => by simp [h]
  have hbf : ContDiff ℝ ∞ (fun y => b y (f y)) := hb.clm_apply hf
  have hbfs : HasCompactSupport (fun y => b y (f y)) :=
    hasCompactSupport_of_tsupport_subset hK ((tsupport_subset_of_forall_eq_zero_imp (g := f) fun y h => by simp [h]).trans hs)
  have hsumc : Continuous (fun y => ∑ m, coefficientComponent a m y (fderiv ℝ f y (coordVector m))) :=
    continuous_finsetSum _ fun m _ => (hh m).continuous
  have hsums : HasCompactSupport (fun y => ∑ m, coefficientComponent a m y (fderiv ℝ f y (coordVector m))) :=
    hasCompactSupport_of_forall_eq_zero_imp has fun y h => by simp [coefficientComponent, h]
  have hop : firstOrderOp a b f = (fun y => ∑ m, coefficientComponent a m y (fderiv ℝ f y (coordVector m))) + (fun y => b y (f y)) := by
    funext y; simp only [firstOrderOp, Pi.add_apply]; rw [apply_eq_sum_coefficientComponent a y]
  have e1 := convolve_add hc hsumc hsums hbf.continuous hbfs
  have e2 := convolve_sum hc Finset.univ (f := fun m y => coefficientComponent a m y (fderiv ℝ f y (coordVector m)))
    (fun m => (hh m).continuous) hhs
  beta_reduce at e2
  simp only [mollifierCommutator, Pi.sub_apply]
  rw [hop, e1, e2]
  simp only [firstOrderOp, Pi.add_apply, mollifierDerivCommutator]
  rw [apply_eq_sum_coefficientComponent a x (fderiv ℝ (convolve (rescaledMollifier ρ n) f) x), Finset.sum_sub_distrib]
  abel

lemma sq_norm_mollifierCommutator_le (hρ : IsMollifierProfile ρ) (hK : IsCompact K) (n : ℕ) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiff ℝ ∞ a) (has : HasCompactSupport a) (hb : ContDiff ℝ ∞ b)
    {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) (x : RealFourSpace) :
    ‖mollifierCommutator ρ n a b f x‖ ^ 2 ≤ 8 * (∑ m, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2) + 4 * ‖b x (convolve (rescaledMollifier ρ n) f x)‖ ^ 2 +
      4 * ‖convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x‖ ^ 2 := by
  rw [mollifierCommutator_eq_sum_add_sub hρ hK n ha has hb hf hs x]
  set s := ∑ m, ‖mollifierDerivCommutator ρ n a f m x‖ with hsdef
  set p := ‖b x (convolve (rescaledMollifier ρ n) f x)‖
  set q := ‖convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x‖
  have hs2 : s ^ 2 ≤ 4 * ∑ m, ‖mollifierDerivCommutator ρ n a f m x‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun m => ‖mollifierDerivCommutator ρ n a f m x‖)
    simpa using this
  have hn : ‖∑ m, mollifierDerivCommutator ρ n a f m x + (b x (convolve (rescaledMollifier ρ n) f x) -
      convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x)‖ ≤ s + p + q := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sum_le (Finset.univ : Finset (Fin 4)) (fun m => mollifierDerivCommutator ρ n a f m x)
    have := norm_sub_le (b x (convolve (rescaledMollifier ρ n) f x)) (convolve (rescaledMollifier ρ n) (fun y => b y (f y)) x)
    linarith
  have h0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (s - p - q), sq_nonneg (p - q)]

end
end FirstOrderMollifierCommutator
end MonopoleEquations
