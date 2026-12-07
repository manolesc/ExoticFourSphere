import MonopoleEquations.SectionSpacesAndFibreAlgebras.UnitaryActionNormInvariance
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConnectionCoefficientsAlongPath
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeInvariantOpenDomain
open MonopoleEquations

theorem tendsto_toLp_of_forall_tendsto {ι : Type} [Fintype ι] {Z : Type} [NormedAddCommGroup Z] {l : Filter ℕ}
    {f : ℕ → ι → Z} {g : ι → Z} (h : ∀ i, Tendsto (fun n => f n i) l (𝓝 (g i))) :
    Tendsto (fun n => WithLp.toLp 2 (f n)) l (𝓝 (WithLp.toLp 2 g)) :=
  ((PiLp.continuous_toLp 2 (fun _ : ι => Z)).tendsto g).comp (tendsto_pi_nhds.2 h)

theorem tendsto_bilinear_apply {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G) {l : Filter ℕ}
    {u : ℕ → E} {v : ℕ → F} {u0 : E} {v₀ : F} (hu : Tendsto u l (𝓝 u0)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun n => L (u n) (v n)) l (𝓝 (L u0 v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L u0, v₀)).comp
    (((L.continuous.tendsto u0).comp hu).prodMk_nhds hv)

variable {r s : ℕ}

def fieldStrengthOfJet (e : Frame) (x : RealFourSpace) (v : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (D : RealFourSpace →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    D (e.basisVector i x) j - D (e.basisVector j x) i + InfinitesimalGaugeAlgebra.bracket (v i) (v j) - ∑ k, e.structureCoeff i j k x • v k

theorem fieldStrength_eq_fieldStrengthOfJet {e : Frame} {A : GaugePotential r s} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) :
    fieldStrength e A x = fieldStrengthOfJet e x (A x) (fderiv ℝ A x) := by
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = fderiv ℝ A x (e.basisVector i x) j := by
    intro i j
    have h := (piLpProj (InfinitesimalGaugeAlgebra r s) j).hasFDerivAt.comp x hA.hasFDerivAt
    simp only [Frame.directionalDeriv]
    rw [show (fun y => A y j) = (piLpProj (InfinitesimalGaugeAlgebra r s) j) ∘ A from rfl, h.fderiv,
      ContinuousLinearMap.comp_apply, piLpProj_apply]
  unfold fieldStrength fieldStrengthOfJet
  congr 1; funext i; congr 1; funext j
  rw [hd i j, hd j i]

theorem tendsto_selfDualFieldStrength_of_tendsto_fderiv {e : ℝ → Frame} {U : Set RealFourSpace} (hU : IsOpen U)
    (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
    (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible)
    {l : Filter ℕ} {tn : ℕ → ℝ} {t : ℝ} {An : ℕ → GaugePotential r s} {A : GaugePotential r s} {yn : ℕ → RealFourSpace} {y : RealFourSpace}
    (hy : y ∈ U) (htn : Tendsto tn l (𝓝 t)) (hyn : Tendsto yn l (𝓝 y))
    (hdA : ∀ᶠ n in l, DifferentiableAt ℝ (An n) (yn n)) (hA : DifferentiableAt ℝ A y)
    (h0 : Tendsto (fun n => An n (yn n)) l (𝓝 (A y)))
    (h1 : Tendsto (fun n => fderiv ℝ (An n) (yn n)) l (𝓝 (fderiv ℝ A y))) :
    Tendsto (fun n => selfDualFieldStrength (e (tn n)) (An n) (yn n)) l (𝓝 (selfDualFieldStrength (e t) A y)) := by
  have hz : Tendsto (fun n => (tn n, yn n)) l (𝓝 (t, y)) := htn.prodMk_nhds hyn
  have hS : univ ×ˢ U ∈ 𝓝 (t, y) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hy⟩
  have hvec : ∀ i, Tendsto (fun n => (e (tn n)).basisVector i (yn n)) l (𝓝 ((e t).basisVector i y)) := fun i =>
    ((OperatorCoefficientsAlongPath.contDiffOn_frameVec he i).continuousOn.continuousAt hS).tendsto.comp hz
  have hc : ∀ i j k, Tendsto (fun n => (e (tn n)).structureCoeff i j k (yn n)) l (𝓝 ((e t).structureCoeff i j k y)) :=
    fun i j k => ((OperatorCoefficientsAlongPath.contDiffOn_structureCoeff hU he hinv i j k).continuousOn.continuousAt hS).tendsto.comp hz
  have hD : ∀ i, Tendsto (fun n => fderiv ℝ (An n) (yn n) ((e (tn n)).basisVector i (yn n))) l
      (𝓝 (fderiv ℝ A y ((e t).basisVector i y))) := fun i =>
    (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ A y, (e t).basisVector i y)).comp
      (h1.prodMk_nhds (hvec i))
  have hv : ∀ i, Tendsto (fun n => An n (yn n) i) l (𝓝 (A y i)) := fun i =>
    ((piLpProj (InfinitesimalGaugeAlgebra r s) i).continuous.tendsto _).comp h0
  have hDj : ∀ i j, Tendsto (fun n => fderiv ℝ (An n) (yn n) ((e (tn n)).basisVector i (yn n)) j) l
      (𝓝 (fderiv ℝ A y ((e t).basisVector i y) j)) := fun i j =>
    ((piLpProj (InfinitesimalGaugeAlgebra r s) j).continuous.tendsto _).comp (hD i)
  have hbr : ∀ i j, Tendsto (fun n => InfinitesimalGaugeAlgebra.bracket (An n (yn n) i) (An n (yn n) j)) l
      (𝓝 (InfinitesimalGaugeAlgebra.bracket (A y i) (A y j))) := fun i j => tendsto_bilinear_apply InfinitesimalGaugeAlgebra.bracket (hv i) (hv j)
  have hF : Tendsto (fun n => fieldStrengthOfJet (e (tn n)) (yn n) (An n (yn n)) (fderiv ℝ (An n) (yn n))) l
      (𝓝 (fieldStrengthOfJet (e t) y (A y) (fderiv ℝ A y))) := by
    unfold fieldStrengthOfJet
    refine tendsto_toLp_of_forall_tendsto fun i => tendsto_toLp_of_forall_tendsto fun j => ?_
    exact (((hDj i j).sub (hDj j i)).add (hbr i j)).sub
      (tendsto_finset_sum _ fun k _ => (hc i j k).smul (hv k))
  have hG : Tendsto (fun n => selfDualComponents _ (fieldStrengthOfJet (e (tn n)) (yn n) (An n (yn n)) (fderiv ℝ (An n) (yn n)))) l
      (𝓝 (selfDualComponents _ (fieldStrengthOfJet (e t) y (A y) (fderiv ℝ A y)))) :=
    ((selfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.tendsto _).comp hF
  rw [selfDualFieldStrength, fieldStrength_eq_fieldStrengthOfJet hA]
  refine hG.congr' (hdA.mono fun n hn => ?_)
  simp only [selfDualFieldStrength, fieldStrength_eq_fieldStrengthOfJet hn]

end MonopoleEquations.GaugeInvariantOpenDomain
