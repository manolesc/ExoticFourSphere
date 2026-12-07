import MonopoleEquations.BubblingCompactness.GaugeGluingOnRefinement
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeGluingOnRefinement
open SmoothLocalConvergenceGaugeFields

variable {r s : ℕ}

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by ext <;> simp }

def quaternionCoordCLM (m : Fin 4) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => quaternionCoords x m
    map_add' := fun x y => by fin_cases m <;> simp [quaternionCoords]
    map_smul' := fun c x => by fin_cases m <;> simp [quaternionCoords] }

theorem quaternionCoordCLM_apply (m : Fin 4) (x : ℍ) : quaternionCoordCLM m x = quaternionCoords x m := rfl

theorem quaternionStarCLM_apply (x : ℍ) : quaternionStarCLM x = star x := rfl

theorem contDiff_leftRightMulCLM : ContDiff ℝ ∞ (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_piLp]
  intro m
  have e : (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2 v m) =
      fun pq => ∑ n, quaternionCoordCLM m (pq.1 * quaternionBasis n * quaternionStarCLM pq.2) * v n := by
    funext pq
    simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoordCLM_apply, quaternionStarCLM_apply]
  rw [e]
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ contDiff_const
  exact (quaternionCoordCLM m).contDiff.comp ((contDiff_fst.mul contDiff_const).mul (quaternionStarCLM.contDiff.comp contDiff_snd))

theorem contDiffOn_frameChange_apply {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k W) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j) W := by
  have h1 : ContDiffOn ℝ ∞ (fun x => ((quaternionStarCLM (k x).1, quaternionStarCLM (k x).2.1) : ℍ × ℍ)) W :=
    (quaternionStarCLM.contDiff.comp_contDiffOn hk.fst).prodMk (quaternionStarCLM.contDiff.comp_contDiffOn hk.snd.fst)
  have h2 := contDiff_leftRightMulCLM.comp_contDiffOn h1
  exact ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) j).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn h2))

theorem transitionPotential_apply (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    transitionPotential e ψ k A x i = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (SpinGaugeMonoid.gaugePart k x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
      A (ψ x) j) * star (SpinGaugeMonoid.gaugePart k x)) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (SpinGaugeMonoid.gaugePart k) x (e x (EuclideanSpace.single i 1)) * star (SpinGaugeMonoid.gaugePart k x)) := by
  simp [transitionPotential, gaugeTransform, pullbackPotential, pullbackTensorMap, InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, Frame.directionalDeriv, Frame.basisVector]
  simp [Finset.mul_sum, Finset.sum_mul, map_sum, map_smul]

section
variable {ι : Type} {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_transitionPotential {W U' : Set RealFourSpace} (hW : IsOpen W) {ψ : RealFourSpace → RealFourSpace} (hψ : ContDiffOn ℝ ∞ ψ W)
    (hm : MapsTo ψ W U') {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k W) {e : ι → Frame} {e' : Frame}
    (he : TendstoSmoothLocally (l : Filter ι) W e e') {A : ι → GaugePotential r s} {A' : GaugePotential r s}
    (hA : TendstoSmoothLocally (l : Filter ι) U' A A') :
    TendstoSmoothLocally (l : Filter ι) W (fun n => transitionPotential (e n) ψ k (A n)) (transitionPotential e' ψ k A') := by
  have hK : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart k) W := hk.snd.snd
  have sK := tendstoSmoothLocally_const (l := l) hW hK
  have sKs := tendstoSmoothLocally_const (l := l) hW (contDiffOn_star hK)
  have sdK := tendstoSmoothLocally_const (l := l) hW (hK.fderiv_of_isOpen hW (by simp))
  have sA := tendstoSmoothLocally_comp hA hW hψ hm
  refine TendstoSmoothLocally.piLp hW fun i => ?_
  have hpull := TendstoSmoothLocally.sum Finset.univ hW fun j _ =>
    (tendstoSmoothLocally_const (l := l) hW (contDiffOn_frameChange_apply hk i j)).smul (sA.continuousLinearMap (PiLp.proj 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) j))
  have had := ((sK.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) (hpull.continuousLinearMap InfinitesimalGaugeAlgebra.toGaugeAlgebra)).bilinear
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) sKs).continuousLinearMap InfinitesimalGaugeAlgebra.ofGaugeAlgebra
  have hd := (((he.continuousLinearMap (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))).bilinear
    (ContinuousLinearMap.apply ℝ (GaugeAmbientAlgebra r s)) sdK).bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) sKs).continuousLinearMap
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra
  refine (had.sub hd).congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · rw [transitionPotential_apply]; rfl
  · rw [transitionPotential_apply]; rfl

theorem contDiffOn_positiveAction {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k W) :
    ContDiffOn ℝ ∞ (fun x => P.positiveAction (k x)) W :=
  (P.quaternionMul.contDiff.comp_contDiffOn hk.fst).mul (hP.contDiff_groupAction.comp_contDiffOn hk.snd.snd)

theorem tendstoSmoothLocally_positiveAction_comp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {W U' : Set RealFourSpace} (hW : IsOpen W) {ψ : RealFourSpace → RealFourSpace}
    (hψ : ContDiffOn ℝ ∞ ψ W) (hm : MapsTo ψ W U') {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k W)
    {Φ : ι → RealFourSpace → V} {Φ' : RealFourSpace → V} (hΦ : TendstoSmoothLocally (l : Filter ι) U' Φ Φ') :
    TendstoSmoothLocally (l : Filter ι) W (fun n x => P.positiveAction (k x) (Φ n (ψ x))) (fun x => P.positiveAction (k x) (Φ' (ψ x))) :=
  (tendstoSmoothLocally_comp hΦ hW hψ hm).bilinear (ContinuousLinearMap.apply ℝ V) (tendstoSmoothLocally_const (l := l) hW (contDiffOn_positiveAction hP hk))

end

theorem tendsto_transitionPotential {ι : Type} {l : Filter ι} {e : ι → Frame} {e' : Frame} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} {A : ι → GaugePotential r s} {A' : GaugePotential r s} {x : RealFourSpace}
    (he : Tendsto (fun n => e n x) l (𝓝 (e' x))) (hA : Tendsto (fun n => A n (ψ x)) l (𝓝 (A' (ψ x)))) :
    Tendsto (fun n => transitionPotential (e n) ψ k (A n) x) l (𝓝 (transitionPotential e' ψ k A' x)) := by
  let G : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) → CotangentTensor (InfinitesimalGaugeAlgebra r s) := fun p => WithLp.toLp 2 fun i =>
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (SpinGaugeMonoid.gaugePart k x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • p.2 j) *
      star (SpinGaugeMonoid.gaugePart k x)) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (SpinGaugeMonoid.gaugePart k) x (p.1 (EuclideanSpace.single i 1)) *
      star (SpinGaugeMonoid.gaugePart k x))
  have hG : Continuous G := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fun_prop
  have e1 : ∀ E (B : GaugePotential r s), transitionPotential E ψ k B x = G (E x, B (ψ x)) := fun E B => by
    ext i; rw [transitionPotential_apply]
  simp only [e1]
  exact (hG.tendsto _).comp (he.prodMk_nhds hA)

end GaugeGluingOnRefinement
end MonopoleEquations
