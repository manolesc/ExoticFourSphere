import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UniformChartBounds

section
variable (hU : UniformContDiffBoundClosure) {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] {V : ι → Set E}
include hU

theorem uniformContDiffBound_congr {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) (h : ∀ n, EqOn (g n) (f n) (V n)) :
    UniformContDiffBound ⊤ V k g := (hU ι E W ℝ ℝ ⊤ V).1 k f g hf (Filter.Eventually.of_forall h)

theorem uniformContDiffBound_mono {k k' : ℕ} {f : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) (h : k' ≤ k) : UniformContDiffBound ⊤ V k' f := by
  refine (hU ι E W ℝ ℝ ⊤ V).2.1 k k' V f hf h ?_
  obtain ⟨C, hC⟩ := hf
  exact hC.mono fun n hn => ⟨hn.1, subset_rfl⟩

theorem uniformContDiffBound_add {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) (hg : UniformContDiffBound ⊤ V k g) :
    UniformContDiffBound ⊤ V k fun n x => f n x + g n x := (hU ι E W ℝ ℝ ⊤ V).2.2.1 k f g hf hg

theorem uniformContDiffBound_clm_apply {k : ℕ} (L : W →L[ℝ] W') {f : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) :
    UniformContDiffBound ⊤ V k fun n x => L (f n x) := (hU ι E W W' ℝ ⊤ V).2.2.2.1 k L f hf

theorem uniformContDiffBound_bilinear {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → E → W} {g : ι → E → W'}
    (hf : UniformContDiffBound ⊤ V k f) (hg : UniformContDiffBound ⊤ V k g) : UniformContDiffBound ⊤ V k fun n x => B (f n x) (g n x) :=
  (hU ι E W W' W'' ⊤ V).2.2.2.2.1 k B f g hf hg

theorem uniformContDiffBound_succ_iff {k : ℕ} {f : ι → E → W} :
    UniformContDiffBound ⊤ V (k + 1) f ↔ UniformContDiffBound ⊤ V 0 f ∧ UniformContDiffBound ⊤ V k fun n => fderiv ℝ (f n) :=
  (hU ι E W ℝ ℝ ⊤ V).2.2.2.2.2.2.1 k f

theorem uniformContDiffBound_sum {k : ℕ} {κ : Type} (S : Finset κ) (f : κ → ι → E → W) (hV : ∀ n, IsOpen (V n))
    (h : ∀ a ∈ S, UniformContDiffBound ⊤ V k (f a)) : UniformContDiffBound ⊤ V k fun n x => ∑ a ∈ S, f a n x :=
  (hU ι E W ℝ ℝ ⊤ V).2.2.2.2.2.2.2.1 k κ S f (Filter.Eventually.of_forall hV) h

theorem uniformContDiffBound_piLp {k : ℕ} {κ : Type} [Fintype κ] (f : ι → E → PiLp 2 fun _ : κ => W)
    (hV : ∀ n, IsOpen (V n)) (h : ∀ a, UniformContDiffBound ⊤ V k fun n x => f n x a) : UniformContDiffBound ⊤ V k f :=
  ((hU ι E W ℝ ℝ ⊤ V).2.2.2.2.2.2.2.2 k κ f (Filter.Eventually.of_forall hV)).1 h

theorem uniformContDiffBound_neg {k : ℕ} {f : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) : UniformContDiffBound ⊤ V k fun n x => -f n x :=
  uniformContDiffBound_clm_apply hU (-ContinuousLinearMap.id ℝ W) hf

theorem uniformContDiffBound_sub {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) (hg : UniformContDiffBound ⊤ V k g) :
    UniformContDiffBound ⊤ V k fun n x => f n x - g n x :=
  uniformContDiffBound_congr hU (uniformContDiffBound_add hU hf (uniformContDiffBound_neg hU hg)) fun _ _ _ => sub_eq_add_neg _ _

theorem uniformContDiffBound_smul {k : ℕ} (a : ℝ) {f : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) :
    UniformContDiffBound ⊤ V k fun n x => a • f n x :=
  uniformContDiffBound_clm_apply hU (a • ContinuousLinearMap.id ℝ W) hf

theorem uniformContDiffBound_mul {k : ℕ} {f g : ι → E → ℝ} (hf : UniformContDiffBound ⊤ V k f) (hg : UniformContDiffBound ⊤ V k g) :
    UniformContDiffBound ⊤ V k fun n x => f n x * g n x :=
  uniformContDiffBound_bilinear hU (ContinuousLinearMap.mul ℝ ℝ) hf hg
end

theorem exists_bound_of_uniformContDiffBound_zero {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {V : ι → Set E} {f : ι → E → W} (hf : UniformContDiffBound ⊤ V 0 f) :
    ∃ C, ∀ n, ∀ x ∈ V n, ‖f n x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun n x hx => ?_⟩
  have := (Filter.eventually_top.1 hC n).2.2 0 le_rfl x hx
  simpa [norm_iteratedFDeriv_zero] using this

theorem contDiffOn_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro x hx
  obtain ⟨A, hA⟩ := he.isInvertible x hx
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e x) := by
    rw [← hA]; exact contDiffAt_map_inverse A
  have h2 : ContDiffAt ℝ ∞ e x := he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)
  exact (h1.comp x h2).contDiffWithinAt

theorem hasFDerivAt_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    HasFDerivAt e.coframe ((-(ContinuousLinearMap.mulLeftRight ℝ (RealFourSpace →L[ℝ] RealFourSpace) (e.coframe x) (e.coframe x))).comp
      (fderiv ℝ e x)) x := by
  obtain ⟨A, hA⟩ := he.isInvertible x hx
  have hco' : ∀ y, e.coframe y = Ring.inverse (e y) := fun y => by
    rw [ContinuousLinearMap.ringInverse_eq_inverse]; rfl
  let u : (RealFourSpace →L[ℝ] RealFourSpace)ˣ := ⟨e x, (A.symm : RealFourSpace →L[ℝ] RealFourSpace), by rw [← hA]; ext1 v; simp,
    by rw [← hA]; ext1 v; simp⟩
  have hu : (u : RealFourSpace →L[ℝ] RealFourSpace) = e x := rfl
  have hui : ((u⁻¹ : (RealFourSpace →L[ℝ] RealFourSpace)ˣ) : RealFourSpace →L[ℝ] RealFourSpace) = e.coframe x := by
    rw [hco' x, ← hu, Ring.inverse_unit]
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu, hui] at h1
  have h2 : HasFDerivAt e (fderiv ℝ e x) x :=
    ((he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.comp x h2
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hco' y)

section
variable {ι : Type} {V : ι → Set RealFourSpace} {e : ι → Frame} (hU : UniformContDiffBoundClosure)
include hU

theorem uniformContDiffBound_coframe (hs : ∀ n, (e n).IsSmoothOn (V n)) {K : ℝ} (hK : ∀ n, ∀ x ∈ V n, ‖(e n).coframe x‖ ≤ K)
    {d : ℕ} (he : UniformContDiffBound ⊤ V d e) : ∀ m ≤ d, UniformContDiffBound ⊤ V m fun n => (e n).coframe := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨K, Filter.Eventually.of_forall fun n => ⟨(hs n).isOpen, contDiffOn_coframe (hs n), ?_⟩⟩
    intro j hj y hy
    obtain rfl : j = 0 := by omega
    simpa [norm_iteratedFDeriv_zero] using hK n y hy
  | succ m ih =>
    intro hm
    have hIH := ih (by omega)
    refine (uniformContDiffBound_succ_iff hU).2 ⟨uniformContDiffBound_mono hU hIH (Nat.zero_le _), ?_⟩
    have hde : UniformContDiffBound ⊤ V m fun n => fderiv ℝ (e n) := ((uniformContDiffBound_succ_iff hU).1 (uniformContDiffBound_mono hU he hm)).2
    have hB := uniformContDiffBound_neg hU (uniformContDiffBound_bilinear hU (ContinuousLinearMap.compL ℝ RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace))
      (uniformContDiffBound_bilinear hU (ContinuousLinearMap.mulLeftRight ℝ (RealFourSpace →L[ℝ] RealFourSpace)) hIH hIH) hde)
    refine uniformContDiffBound_congr hU hB fun n x hx => ?_
    rw [(hasFDerivAt_coframe (hs n) hx).fderiv]
    simp [ContinuousLinearMap.neg_comp]

theorem uniformContDiffBound_structureCoeff_of_frame (hs : ∀ n, (e n).IsSmoothOn (V n)) {K : ℝ} (hK : ∀ n, ∀ x ∈ V n, ‖(e n).coframe x‖ ≤ K)
    {d : ℕ} (he : UniformContDiffBound ⊤ V (d + 1) e) (i j m : Fin 4) : UniformContDiffBound ⊤ V d fun n => (e n).structureCoeff i j m := by
  have hco := uniformContDiffBound_coframe hU hs hK (uniformContDiffBound_mono hU he (Nat.le_succ d)) d le_rfl
  have hv : ∀ a : Fin 4, UniformContDiffBound ⊤ V (d + 1) fun n x => (e n) x (EuclideanSpace.single a 1) :=
    fun a => uniformContDiffBound_clm_apply hU (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single a 1)) he
  have hv0 : ∀ a : Fin 4, UniformContDiffBound ⊤ V d fun n x => (e n) x (EuclideanSpace.single a 1) :=
    fun a => uniformContDiffBound_mono hU (hv a) (Nat.le_succ d)
  have hdv : ∀ a : Fin 4, UniformContDiffBound ⊤ V d fun n => fderiv ℝ fun x => (e n) x (EuclideanSpace.single a 1) :=
    fun a => ((uniformContDiffBound_succ_iff hU).1 (hv a)).2
  have hlb := uniformContDiffBound_sub hU (uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) (hdv j) (hv0 i))
    (uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) (hdv i) (hv0 j))
  have h := uniformContDiffBound_clm_apply hU (EuclideanSpace.proj m) (uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) hco hlb)
  refine uniformContDiffBound_congr hU h fun n x _ => ?_
  simp [Frame.structureCoeff, VectorField.lieBracket, Frame.basisVector]
  rfl
end

end UniformChartBounds
end MonopoleEquations
