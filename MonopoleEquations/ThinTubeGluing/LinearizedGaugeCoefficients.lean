import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LinearizedGaugeCoefficients

section
variable {ι : Type} {l : Filter ι} {V : ι → Set RealFourSpace} {k : ℕ}
  {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W'']

theorem uniformContDiffBound_congr [Fact UniformContDiffBoundClosure] {f g : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f)
    (he : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) : UniformContDiffBound l V k g :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).1 k f g h he
theorem uniformContDiffBound_mono {k' : ℕ} {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f) (hk : k' ≤ k) : UniformContDiffBound l V k' f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn => ⟨hn.1, hn.2.1, fun j hj => hn.2.2 j (hj.trans hk)⟩⟩
theorem uniformContDiffBound_add [Fact UniformContDiffBoundClosure] {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => f n x + g n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.1 k f g hf hg
theorem uniformContDiffBound_clm_apply [Fact UniformContDiffBoundClosure] (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k fun n x => L (f n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W' l V).2.2.2.1 k L f h
theorem uniformContDiffBound_bilinear [Fact UniformContDiffBoundClosure] (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => B (f n x) (g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' l V).2.2.2.2.1 k B f g hf hg
theorem uniformContDiffBound_prodMk [Fact UniformContDiffBoundClosure] {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => (f n x, g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W' l V).2.2.2.2.2.1 k f g hf hg
theorem uniformContDiffBound_fderiv [Fact UniformContDiffBoundClosure] {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V (k + 1) f) :
    UniformContDiffBound l V k fun n => fderiv ℝ (f n) :=
  (((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.1 k f).1 h |>.2
theorem uniformContDiffBound_sum [Fact UniformContDiffBoundClosure] {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W}
    (hV : ∀ᶠ n in l, IsOpen (V n)) (h : ∀ a ∈ S, UniformContDiffBound l V k (f a)) :
    UniformContDiffBound l V k fun n x => ∑ a ∈ S, f a n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.2.1 k κ S f hV h
theorem uniformContDiffBound_comp [Fact UniformContDiffBoundComp] {f : ι → RealFourSpace → W} (O K : Set W) (φ : W → W') (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hφ : ContDiffOn ℝ ∞ φ O) (hf : UniformContDiffBound l V k f)
    (hmap : ∀ᶠ n in l, MapsTo (f n) (V n) K) : UniformContDiffBound l V k fun n x => φ (f n x) :=
  ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W' l V k f).2.1 O K φ hO hK hKO hφ hf hmap
theorem uniformContDiffBound_const [Fact UniformContDiffBoundComp] (O K : Set RealFourSpace) (φ : RealFourSpace → W) (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (hφ : ContDiffOn ℝ ∞ φ O) (hV : ∀ᶠ n in l, IsOpen (V n) ∧ V n ⊆ K) :
    UniformContDiffBound l V k fun _ => φ :=
  ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W l V k (fun _ => φ)).2.2 O K φ hO hK hKO hφ hV
end

def connectionInclusion : CotangentTensor GaugeAlgebra →L[ℝ] FieldSpace := orthogonalSumProd (ContinuousLinearMap.id ℝ _) 0
def matterInclusion : MatterSpace →L[ℝ] FieldSpace := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ _)
def matterProjection : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd _ _
def connectionProjection : FieldSpace →L[ℝ] CotangentTensor GaugeAlgebra := orthogonalSumFst _ _
def componentInclusion (i : Fin 4) : GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => GaugeAlgebra)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin 4 => GaugeAlgebra) i

theorem piLpCLM_eq_sum_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Fin 4 → (A →L[ℝ] GaugeAlgebra)) :
    piLpCLM f = ∑ i, (componentInclusion i).comp (f i) := by
  ext a j
  simp [piLpCLM, componentInclusion, Pi.single_apply]

variable (y : Fin 4 → ℝ) (Xi : RealFourSpace × MatterSpace → MatterSpace →L[ℝ] GaugeAlgebra)
def infinitesimalGaugeOfSeedDeviation (q : RealFourSpace × FieldSpace) : MatterSpace →L[ℝ] GaugeAlgebra := Xi (q.1, q.2.snd - rotatingSeedOfType y q.1)
def infinitesimalGaugeAlongField (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : MatterSpace →L[ℝ] GaugeAlgebra := infinitesimalGaugeOfSeedDeviation y Xi (x, c x)
def matterDerivApply : RealFourSpace →L[ℝ] ((RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] MatterSpace) :=
  (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] FieldSpace) FieldSpace MatterSpace matterProjection).comp (ContinuousLinearMap.apply ℝ FieldSpace)
def firstOrderCoefficient (c : RealFourSpace → FieldSpace) (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] FieldSpace :=
  connectionInclusion.comp (piLpCLM fun i => (infinitesimalGaugeAlongField y Xi c x).comp (matterDerivApply (e.basisVector i x)))
def zerothOrderCoefficient (c : RealFourSpace → FieldSpace) (e : Frame) (x : RealFourSpace) : FieldSpace →L[ℝ] FieldSpace :=
  ContinuousLinearMap.id ℝ FieldSpace +
    connectionInclusion.comp (piLpCLM fun i => (fderiv ℝ (infinitesimalGaugeAlongField y Xi c) x (e.basisVector i x)).comp matterProjection +
      (InfinitesimalGaugeAlgebra.bracket ((c x).fst i)).comp ((infinitesimalGaugeAlongField y Xi c x).comp matterProjection)) +
    (-matterInclusion).comp ((infinitesimalRepresentation.flip (c x).snd).comp ((infinitesimalGaugeAlongField y Xi c x).comp matterProjection))
def jetNormSum (c : RealFourSpace → FieldSpace) (e : Frame) (x : RealFourSpace) : ℝ :=
  ∑ j ∈ Finset.range 10, (‖iteratedFDeriv ℝ j c x‖ + ‖iteratedFDeriv ℝ j e x‖)
def boundedJetSlab (R a M : ℝ) (c : RealFourSpace → FieldSpace) (e : Frame) : Set RealFourSpace :=
  farAnnulus R ∩ {x | |x 1| < a ∧ |x 3| < a} ∩ {x | jetNormSum c e x < M}

theorem firstOrderCoefficient_apply (c : RealFourSpace → FieldSpace) (e : Frame) (x : RealFourSpace) (m : RealFourSpace →L[ℝ] FieldSpace) :
    firstOrderCoefficient y Xi c e x m = connectionInclusion (WithLp.toLp 2 fun i => infinitesimalGaugeAlongField y Xi c x ((m (e.basisVector i x)).snd)) := by
  simp [firstOrderCoefficient, matterDerivApply, matterProjection, piLpCLM]
theorem zerothOrderCoefficient_apply (c : RealFourSpace → FieldSpace) (e : Frame) (x : RealFourSpace) (u : FieldSpace) :
    zerothOrderCoefficient y Xi c e x u = u + connectionInclusion (WithLp.toLp 2 fun i => fderiv ℝ (infinitesimalGaugeAlongField y Xi c) x (e.basisVector i x) u.snd +
      InfinitesimalGaugeAlgebra.bracket ((c x).fst i) (infinitesimalGaugeAlongField y Xi c x u.snd)) - matterInclusion (infinitesimalRepresentation (infinitesimalGaugeAlongField y Xi c x u.snd) (c x).snd) := by
  simp [zerothOrderCoefficient, matterProjection, piLpCLM, sub_eq_add_neg]

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem continuousOn_norm_iteratedFDeriv {f : RealFourSpace → W} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f x‖) U :=
  ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).congr
    fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm).norm
end

theorem isOpen_farAnnulus [Fact CoverCoordinateDeckProperties] (R : ℝ) : IsOpen (farAnnulus R) := by
  have h : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  exact isOpen_Ioo.preimage h

theorem complexCoord_ne_zero_of_le [Fact CoverCoordinateDeckProperties] {r : ℝ} (hr : 0 < r) {x : RealFourSpace} (hx : r ≤ threeHalvesRadius x) : planeComplexCoord x ≠ 0 := by
  intro h0
  have h := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 x).1
  rw [h0, norm_zero, Real.zero_rpow (by norm_num)] at h
  linarith

theorem isOpen_boundedJetSlab [Fact CoverCoordinateDeckProperties] {R a M : ℝ} {c : RealFourSpace → FieldSpace} {e : Frame} (hc : ContDiffOn ℝ ∞ c (farAnnulus R))
    (he : ContDiffOn ℝ ∞ e (farAnnulus R)) : IsOpen (boundedJetSlab R a M c e) := by
  have h1 : Continuous fun x : RealFourSpace => x 1 := by fun_prop
  have h3 : Continuous fun x : RealFourSpace => x 3 := by fun_prop
  have hco : IsOpen {x : RealFourSpace | |x 1| < a ∧ |x 3| < a} :=
    (isOpen_lt (continuous_abs.comp h1) continuous_const).inter
      (isOpen_lt (continuous_abs.comp h3) continuous_const)
  have hS : ContinuousOn (jetNormSum c e) (farAnnulus R ∩ {x : RealFourSpace | |x 1| < a ∧ |x 3| < a}) := by
    refine (continuousOn_finsetSum _ fun j _ => ?_)
    exact ((continuousOn_norm_iteratedFDeriv (isOpen_farAnnulus R) hc j).add (continuousOn_norm_iteratedFDeriv (isOpen_farAnnulus R) he j)).mono inter_subset_left
  exact hS.isOpen_inter_preimage ((isOpen_farAnnulus R).inter hco) isOpen_Iio

theorem boundedJetSlab_subset_annularBox {R a M : ℝ} {c : RealFourSpace → FieldSpace} {e : Frame} : boundedJetSlab R a M c e ⊆ annularBox a (R + 2) (R + 6) :=
  fun _ hx => ⟨hx.1.2.1.le, hx.1.2.2.le, hx.1.1.1.le, hx.1.1.2.le⟩

theorem boundedJetSlab_subset_farAnnulus {R a M : ℝ} {c : RealFourSpace → FieldSpace} {e : Frame} : boundedJetSlab R a M c e ⊆ farAnnulus R := fun _ hx => hx.1.1

theorem norm_iteratedFDeriv_le_of_mem_boundedJetSlab {R a M : ℝ} {c : RealFourSpace → FieldSpace} {e : Frame} {x : RealFourSpace} (hx : x ∈ boundedJetSlab R a M c e) {j : ℕ}
    (hj : j ≤ 9) : ‖iteratedFDeriv ℝ j c x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j e x‖ ≤ M := by
  have hmem : j ∈ Finset.range 10 := Finset.mem_range.2 (by omega)
  have hle := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j c x‖ + ‖iteratedFDeriv ℝ j e x‖)
    (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hmem
  have hS : jetNormSum c e x < M := hx.2
  have hle' : ‖iteratedFDeriv ℝ j c x‖ + ‖iteratedFDeriv ℝ j e x‖ ≤ jetNormSum c e x := hle
  constructor
  · linarith [norm_nonneg (iteratedFDeriv ℝ j e x)]
  · linarith [norm_nonneg (iteratedFDeriv ℝ j c x)]

end LinearizedGaugeCoefficients
end MonopoleEquations
