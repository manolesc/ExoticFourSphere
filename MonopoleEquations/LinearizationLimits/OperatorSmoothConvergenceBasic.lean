import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.NeckSplicingLimits.ConnectionConvergence
import MonopoleEquations.NeckSplicingLimits.SmoothLocalConvergenceClosure
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OperatorSmoothConvergence
open SmoothLocalConvergenceGaugeFields ConnectionConvergence

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_congr_of_eventuallyEqOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f g : ι → RealFourSpace → W} {f' g' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f f') (he : EqOn g' f' U)
    (h : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U g g' :=
  (tendstoSmoothLocallyClosureProperties ι RealFourSpace W W W l U).1 f g f' g' hf he h

theorem frame_isSmoothOn_mono {e : Frame} {O O' : Set RealFourSpace} (h : e.IsSmoothOn O) (hO' : IsOpen O') (hs : O' ⊆ O) :
    e.IsSmoothOn O' := ⟨hO', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem tendstoSmoothLocally_of_contDiffOn_path {F : ℝ → Frame} {O : Set RealFourSpace} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => F z.1 z.2) (univ ×ˢ O)) {tn : ι → ℝ} {t' : ℝ}
    (ht : Tendsto tn (l : Filter ι) (𝓝 t')) (hU : IsOpen U) (hUO : U ⊆ O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => F (tn n)) (F t') := by
  have c1 := (tendstoSmoothLocallyClosureProperties ι RealFourSpace ℝ RealFourSpace RealFourSpace l U).2.2.1 tn t' hU ht
  have c2 := (tendstoSmoothLocallyClosureProperties ι RealFourSpace RealFourSpace RealFourSpace RealFourSpace l U).2.1 id hU contDiffOn_id
  have hp := ((tendstoSmoothLocallyClosureProperties ι RealFourSpace ℝ RealFourSpace RealFourSpace l U).2.2.2.1 _ _ _ _ c1 c2).1
  have hφ := (tendstoSmoothLocallyClosureProperties ι (ℝ × RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) RealFourSpace RealFourSpace l (univ ×ˢ O)).2.1
    (fun z : ℝ × RealFourSpace => F z.1 z.2) (isOpen_univ.prod hO) hF
  exact (tendstoSmoothLocallyClosureProperties ι RealFourSpace (ℝ × RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) RealFourSpace l U).2.2.2.2.2.1 _ _ _ _ _ hp hφ
    (fun x hx => ⟨mem_univ _, hUO hx⟩)

theorem tendstoSmoothLocally_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} {h : ι → RealFourSpace → W'} {h' : RealFourSpace → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hh : TendstoSmoothLocally (l : Filter ι) U h h') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => orthogonalSumMk (f n x) (h n x)) (fun x => orthogonalSumMk (f' x) (h' x)) :=
  ((tendstoSmoothLocally_prodMk hf hh).continuousLinearMap (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap).congr_of_forall_eq
    (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hU : IsOpen U) {c : ι → W} {c' : W} (hc : Tendsto c (l : Filter ι) (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) (fun _ => c') :=
  (tendstoSmoothLocallyClosureProperties ι RealFourSpace W W W l U).2.2.1 c c' hU hc

variable {r s : ℕ}

def scaleBilinear : (GaugeFactor r s → ℝ) →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := InfinitesimalGaugeAlgebra.couplingScale
    map_add' := fun t t' => by ext ξ α; simp [InfinitesimalGaugeAlgebra.couplingScale, add_mul]
    map_smul' := fun c t => by ext ξ α; simp [InfinitesimalGaugeAlgebra.couplingScale, mul_assoc] }

theorem scaleBilinear_apply (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : scaleBilinear t ξ = InfinitesimalGaugeAlgebra.couplingScale t ξ := rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem tendstoSmoothLocally_scaledMomentMap (P : QuaternionicRepresentation r s V) (hU : IsOpen U) {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) {v w : ι → RealFourSpace → V} {v' w' : RealFourSpace → V}
    (hv : TendstoSmoothLocally (l : Filter ι) U v v') (hw : TendstoSmoothLocally (l : Filter ι) U w w') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.scaledMomentMap (τ n) (v n x) (w n x)) (fun x => P.scaledMomentMap τ' (v' x) (w' x)) :=
  TendstoSmoothLocally.piLp hU fun a => ((tendstoSmoothLocally_const hU hτ).bilinear scaleBilinear (hv.bilinear (P.polarizedMomentMap a) hw)).congr_of_forall_eq
    (fun _ _ => rfl) (fun _ => rfl)

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩ <;> simp [Prod.ext_iff, hg.1, hg.2]

theorem positiveAction_one_one_mk (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (v : V) :
    P.positiveAction ((1 : ℍ), (1 : ℍ), g) v = P.groupAction g v := by
  simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one]

theorem negativeAction_one_one_mk (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (v : V) :
    P.negativeAction ((1 : ℍ), (1 : ℍ), g) v = P.groupAction g v := by
  simp [QuaternionicRepresentation.negativeAction, hV.quaternionMul_one]

end OperatorSmoothConvergence
end MonopoleEquations
