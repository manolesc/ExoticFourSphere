import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.BubblingCompactness.EquationsPassToSmoothLimit
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConnectionConvergence
open SmoothLocalConvergenceGaugeFields

section
variable {A W W' : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def piLinearMap (κ : Type) [Fintype κ] : (κ → (A →L[ℝ] W)) →ₗ[ℝ] (A →L[ℝ] PiLp 2 (fun _ : κ => W)) where
  toFun := piLpCLM
  map_add' f g := by ext v a; simp [piLpCLM]
  map_smul' c f := by ext v a; simp [piLpCLM]

def sumLinearMap : ((A →L[ℝ] W) × (A →L[ℝ] W')) →ₗ[ℝ] (A →L[ℝ] OrthogonalSum W W') where
  toFun p := orthogonalSumProd p.1 p.2
  map_add' p q := by ext v; simp only [orthogonalSumProd]; simp [← WithLp.toLp_add]
  map_smul' c p := by ext v; simp only [orthogonalSumProd]; simp [← WithLp.toLp_smul]
end

def imCoordLinearMap (a : Fin 3) : ℍ →ₗ[ℝ] ℝ where
  toFun p := imCoords p a
  map_add' p q := by fin_cases a <;> simp [imCoords]
  map_smul' c p := by fin_cases a <;> simp [imCoords]

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_linearMap_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (φ : X →ₗ[ℝ] Y)
    {f : ι → RealFourSpace → X} {g : RealFourSpace → X} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ (f n x)) (fun x => φ (g x)) :=
  (hf.continuousLinearMap (LinearMap.toContinuousLinearMap φ)).congr_of_forall_eq (fun _ _ => by simp) (fun _ => by simp)

theorem tendstoSmoothLocally_pi {κ W : Type} [Fintype κ] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : ι → RealFourSpace → κ → W} {g : RealFourSpace → κ → W} (hU : IsOpen U)
    (h : ∀ a, TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x a) (fun x => g x a)) :
    TendstoSmoothLocally (l : Filter ι) U f g := by
  have hp : TendstoSmoothLocally (l : Filter ι) U (fun n x => (WithLp.toLp 2 (f n x) : PiLp 2 (fun _ : κ => W)))
      (fun x => WithLp.toLp 2 (g x)) := TendstoSmoothLocally.piLp hU fun a => (h a).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  exact (hp.continuousLinearMap (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => W)).toContinuousLinearMap).congr_of_forall_eq
    (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_prodMk {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : ι → RealFourSpace → X} {g : RealFourSpace → X} {f' : ι → RealFourSpace → Y} {g' : RealFourSpace → Y}
    (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (f n x, f' n x)) (fun x => (g x, g' x)) :=
  ((hf.continuousLinearMap (ContinuousLinearMap.inl ℝ X Y)).add (hg.continuousLinearMap (ContinuousLinearMap.inr ℝ X Y))).congr_of_forall_eq
    (fun _ _ => by simp) (fun _ => by simp)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem tendstoSmoothLocally_comp_continuousLinearMap {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : ι → RealFourSpace → (X →L[ℝ] Y)} {g : RealFourSpace → (X →L[ℝ] Y)} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (p : W →L[ℝ] X) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x ∘L p) (fun x => g x ∘L p) :=
  (hf.continuousLinearMap ((ContinuousLinearMap.compL ℝ W X Y).flip p)).congr_of_forall_eq (fun _ _ => by simp) (fun _ => by simp)

theorem tendstoSmoothLocally_orthogonalSum {Γ : ι → Connection W} {Γ' : Connection W} {Δ : ι → Connection W'} {Δ' : Connection W'}
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i))
    (hΔ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Δ n x i) (fun x => Δ' x i)) :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => (Γ n).orthogonalSum (Δ n) x i) (fun x => Γ'.orthogonalSum Δ' x i) :=
  fun i => (tendstoSmoothLocally_linearMap_comp sumLinearMap (tendstoSmoothLocally_prodMk (tendstoSmoothLocally_comp_continuousLinearMap (hΓ i) (orthogonalSumFst W W')) (tendstoSmoothLocally_comp_continuousLinearMap (hΔ i) (orthogonalSumSnd W W')))).congr_of_forall_eq
    (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_connectionTensor {e : ι → Frame} {e' : Frame} (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    {Γ : ι → Connection W} {Γ' : Connection W}
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i)) :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => (Γ n).cotangentTensor (e n) x i) (fun x => Γ'.cotangentTensor e' x i) := by
  intro i
  have hU := he.isOpen
  have hc := tendstoSmoothLocally_pi (f := fun n x j => Γ n x i ∘L piLpProj W j - ∑ k, (e n).connectionCoeff i j k x • piLpProj W k)
    (g := fun x j => Γ' x i ∘L piLpProj W j - ∑ k, e'.connectionCoeff i j k x • piLpProj W k) hU fun j =>
    (tendstoSmoothLocally_comp_continuousLinearMap (hΓ i) (piLpProj W j)).sub
      (TendstoSmoothLocally.sum (f := fun k n x => (e n).connectionCoeff i j k x • piLpProj W k) (g := fun k x => e'.connectionCoeff i j k x • piLpProj W k)
        Finset.univ hU fun k _ => (tendstoSmoothLocally_connectionCoeff he he' i j k).smul (TendstoSmoothLocally.const hU (piLpProj W k)))
  exact (tendstoSmoothLocally_linearMap_comp (piLinearMap (Fin 4)) hc).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_selfDualCovariantDeriv {Γ : ι → Connection W} {Γ' : Connection W} {sp : ι → RealFourSpace → Fin 4 → ℍ} {sp' : RealFourSpace → Fin 4 → ℍ}
    (hU : IsOpen U) (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i))
    (hsp : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => sp n x i) (fun x => sp' x i)) :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => (Γ n).imaginaryTensor (sp n) x i) (fun x => Γ'.imaginaryTensor sp' x i) := by
  intro i
  have hq : ∀ a b, TendstoSmoothLocally (l : Filter ι) U (fun n x => imCoords (sp n x i * imaginaryUnits b - imaginaryUnits b * sp n x i) a)
      (fun x => imCoords (sp' x i * imaginaryUnits b - imaginaryUnits b * sp' x i) a) := fun a b =>
    (tendstoSmoothLocally_linearMap_comp (imCoordLinearMap a) (((hsp i).bilinear (ContinuousLinearMap.mul ℝ ℍ) (TendstoSmoothLocally.const hU (imaginaryUnits b))).sub
      ((TendstoSmoothLocally.const hU (imaginaryUnits b)).bilinear (ContinuousLinearMap.mul ℝ ℍ) (hsp i)))).congr_of_forall_eq
      (fun _ _ => by simp [imCoordLinearMap]) (fun _ => by simp [imCoordLinearMap])
  have hc := tendstoSmoothLocally_pi (f := fun n x a => Γ n x i ∘L piLpProj W a +
      ∑ b, imCoords (sp n x i * imaginaryUnits b - imaginaryUnits b * sp n x i) a • piLpProj W b)
    (g := fun x a => Γ' x i ∘L piLpProj W a + ∑ b, imCoords (sp' x i * imaginaryUnits b - imaginaryUnits b * sp' x i) a • piLpProj W b) hU
    fun a => (tendstoSmoothLocally_comp_continuousLinearMap (hΓ i) (piLpProj W a)).add
      (TendstoSmoothLocally.sum (f := fun b n x => imCoords (sp n x i * imaginaryUnits b - imaginaryUnits b * sp n x i) a • piLpProj W b)
        (g := fun b x => imCoords (sp' x i * imaginaryUnits b - imaginaryUnits b * sp' x i) a • piLpProj W b)
        Finset.univ hU fun b _ => (hq a b).smul (TendstoSmoothLocally.const hU (piLpProj W b)))
  exact (tendstoSmoothLocally_linearMap_comp (piLinearMap (Fin 3)) hc).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
end

end ConnectionConvergence
end MonopoleEquations
