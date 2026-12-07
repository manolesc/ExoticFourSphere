import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformL2Estimate
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem directionalDeriv_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (i : Fin 4) (c : ℝ)
    (f : RealFourSpace → W) (x : RealFourSpace) : e.directionalDeriv i (fun y => c • f y) x = c • e.directionalDeriv i f x := by
  have h : (fun y => c • f y) = c • f := rfl
  simp only [Frame.directionalDeriv, h, fderiv_const_smul_field]; rfl

theorem covariantDerivAlong_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (i : Fin 4)
    (c : ℝ) (f : RealFourSpace → W) (x : RealFourSpace) : covariantDerivAlong e Γ i (fun y => c • f y) x = c • covariantDerivAlong e Γ i f x := by
  simp only [covariantDerivAlong, directionalDeriv_smul, map_smul, smul_add]

theorem firstOrderOperator_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (c : ℝ) (f : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun y => c • f y) x = c • covariantFirstOrderOperator e Γ γ f x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong_smul, map_smul, Finset.smul_sum]

theorem deformationOperator_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (c : ℝ) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e A (fun y => c • u y) x = c • P.unperturbedDeformationOperator e A u x := by
  have h1 : (fun y => (c • u y).fst) = fun y => c • (u y).fst := by funext y; simp
  have h2 : (fun y => (c • u y).snd) = fun y => c • (u y).snd := by funext y; simp
  simp only [QuaternionicRepresentation.unperturbedDeformationOperator, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.codiffSelfDualAdjoint, h1, h2, firstOrderOperator_smul]
  simp only [orthogonalSumMk, Pi.neg_apply, firstOrderOperator_smul, smul_neg, ← WithLp.toLp_smul, Prod.smul_mk]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_smul (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ℝ) (u : 𝒜.LocalFamily W) : M.l2NormSq (c • u) = c ^ 2 * M.l2NormSq u := by
  unfold CompatibleMetric.l2NormSq
  rw [← hm.integral_const_mul]
  congr 1; funext a x
  simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem l2NormSq_nonneg (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : 0 ≤ M.l2NormSq u :=
  hm.integral_nonneg fun _ _ _ => by positivity

theorem l2Inner_smul_left (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (c : ℝ) (u v : 𝒜.LocalFamily W) : M.l2Inner (c • u) v = c * M.l2Inner u v := by
  unfold CompatibleMetric.l2Inner
  rw [← hm.integral_const_mul]
  congr 1; funext a x
  simp only [Pi.smul_apply, real_inner_smul_left]

theorem localDeformationOperator_smul (M : CompatibleMetric B) (A : Fin 𝒜.numCharts → GaugePotential r s) (c : ℝ) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) :
    M.localDeformationOperator A (c • u) = c • M.localDeformationOperator A u := by
  funext a x
  exact deformationOperator_smul P (M.frame a) (A a) c (u a) x

theorem spinorWordProjection_smul (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) (cf : Configuration 𝒜 r s V) (c : ℝ)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (i : Fin p.numWords) : p.spinorWordProjection M cf (c • u) i = c * p.spinorWordProjection M cf u i := by
  unfold ThickeningChoice.spinorWordProjection
  have h : (fun a x => ((c • u) a x).fst) = c • (fun a x => (u a x).fst) := by funext a x; simp
  rw [h, l2Inner_smul_left M hm]

theorem formWordProjection_smul (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) (cf : Configuration 𝒜 r s V) (c : ℝ)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (i : Fin p.numWords) : p.formWordProjection M cf (c • u) i = c * p.formWordProjection M cf u i := by
  unfold ThickeningChoice.formWordProjection
  have h : (fun a x => ((c • u) a x).snd) = c • (fun a x => (u a x).snd) := by funext a x; simp
  rw [h, l2Inner_smul_left M hm]

def uniformEstimateBound (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (cf : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : ℝ :=
  M.l2NormSq (M.localDeformationOperator cf.potential u) + ∑ i, (p.spinorWordProjection M cf u i ^ 2 + p.formWordProjection M cf u i ^ 2)

theorem uniformEstimateBound_smul (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) (cf : Configuration 𝒜 r s V) (c : ℝ)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : uniformEstimateBound p M cf (c • u) = c ^ 2 * uniformEstimateBound p M cf u := by
  simp only [uniformEstimateBound, localDeformationOperator_smul, l2NormSq_smul M hm, spinorWordProjection_smul p M hm, formWordProjection_smul p M hm, mul_pow, Finset.mul_sum,
    mul_add]

theorem uniformEstimateBound_nonneg (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) (cf : Configuration 𝒜 r s V)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : 0 ≤ uniformEstimateBound p M cf u :=
  add_nonneg (l2NormSq_nonneg M hm _) (Finset.sum_nonneg fun _ _ => by positivity)

theorem l2NormSq_eq_one_and_uniformEstimateBound_le_of_lt (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) (cf : Configuration 𝒜 r s V)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (j : ℕ) (hj : 1 ≤ j) (h : (j : ℝ) * uniformEstimateBound p M cf u < M.l2NormSq u) :
    M.l2NormSq ((√(M.l2NormSq u))⁻¹ • u) = 1 ∧ uniformEstimateBound p M cf ((√(M.l2NormSq u))⁻¹ • u) ≤ 1 / j := by
  have hR := uniformEstimateBound_nonneg p M hm cf u
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN : 0 < M.l2NormSq u := lt_of_le_of_lt (mul_nonneg hj'.le hR) h
  have hc : ((√(M.l2NormSq u))⁻¹) ^ 2 = (M.l2NormSq u)⁻¹ := by rw [inv_pow, Real.sq_sqrt hN.le]
  refine ⟨by rw [l2NormSq_smul M hm, hc, inv_mul_cancel₀ hN.ne'], ?_⟩
  rw [uniformEstimateBound_smul p M hm, hc, inv_mul_eq_div, div_le_div_iff₀ hN hj']
  linarith
end

section
variable {ι : Type}

def prodHyperfilter (l : Ultrafilter ι) : Ultrafilter (ι × ℕ) :=
  (hyperfilter ℕ).bind fun j => l.map fun n => (n, j)

theorem eventually_prodHyperfilter_of_eventually_eventually (l : Ultrafilter ι) {Q : ι × ℕ → Prop}
    (h : ∀ᶠ j in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∀ᶠ n in (l : Filter ι), Q (n, j)) :
    ∀ᶠ q in (prodHyperfilter l : Filter (ι × ℕ)), Q q := by
  change {q | Q q} ∈ Filter.bind ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
    fun j => ((l.map fun n => (n, j) : Ultrafilter (ι × ℕ)) : Filter (ι × ℕ))
  rw [Filter.mem_bind']
  exact h

theorem eventually_prodHyperfilter_of_forall_eventually (l : Ultrafilter ι) {Q : ι × ℕ → Prop} (h : ∀ j, ∀ᶠ n in (l : Filter ι), Q (n, j)) :
    ∀ᶠ q in (prodHyperfilter l : Filter (ι × ℕ)), Q q :=
  eventually_prodHyperfilter_of_eventually_eventually l (Eventually.of_forall h)

theorem tendsto_fst_prodHyperfilter (l : Ultrafilter ι) : Tendsto Prod.fst (prodHyperfilter l : Filter (ι × ℕ)) l :=
  fun _ hs => eventually_prodHyperfilter_of_forall_eventually l fun _ => hs

theorem tendsto_snd_prodHyperfilter_atTop (l : Ultrafilter ι) : Tendsto Prod.snd (prodHyperfilter l : Filter (ι × ℕ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hN : ∀ᶠ j in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), N ≤ j :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  exact eventually_prodHyperfilter_of_eventually_eventually l (hN.mono fun j hj => Eventually.of_forall fun _ => hj)
end

end UniformL2Estimate
end MonopoleEquations
