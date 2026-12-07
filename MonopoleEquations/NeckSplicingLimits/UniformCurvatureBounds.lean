import MonopoleEquations.NeckSplicingLimits.CovariantDerivativeIdentities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckDecayBound
section
variable {ι : Type} {l : Filter ι} {V : ι → Set RealFourSpace}
variable {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

theorem uniformBound_add [Fact UniformContDiffBoundClosure] {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k (fun n x => f n x + g n x) := ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.1 k f g hf hg
theorem uniformContDiffBound_clm_apply [Fact UniformContDiffBoundClosure] {k : ℕ} (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k (fun n x => L (f n x)) := ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W l V).2.2.2.1 k L f hf
theorem uniformContDiffBound_bilinear_apply [Fact UniformContDiffBoundClosure] {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => B (f n x) (g n x)) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' l V).2.2.2.2.1 k B f g hf hg
theorem uniformContDiffBound_fderiv [Fact UniformContDiffBoundClosure] {k : ℕ} {f : ι → RealFourSpace → W} (hf : UniformContDiffBound l V (k + 1) f) :
    UniformContDiffBound l V k (fun n => fderiv ℝ (f n)) :=
  ((((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.1 k f).1 hf).2
theorem uniformContDiffBound_sum [Fact UniformContDiffBoundClosure] {k : ℕ} {κ : Type} [Fintype κ] (f : κ → ι → RealFourSpace → W)
    (hV : ∀ᶠ n in l, IsOpen (V n)) (hf : ∀ a, UniformContDiffBound l V k (f a)) : UniformContDiffBound l V k (fun n x => ∑ a, f a n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.2.1 k κ Finset.univ f hV (fun a _ => hf a)
theorem uniformContDiffBound_of_eq {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (h : f = g) : UniformContDiffBound l V k g := h ▸ hf
theorem uniformContDiffBound_sub [Fact UniformContDiffBoundClosure] {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k (fun n x => f n x - g n x) :=
  uniformContDiffBound_of_eq (uniformBound_add hf (uniformContDiffBound_clm_apply (-ContinuousLinearMap.id ℝ W) hg)) (by funext n x; simp [sub_eq_add_neg])
theorem exists_norm_le_of_uniformContDiffBound_zero {f : ι → RealFourSpace → W} (hf : UniformContDiffBound l V 0 f) : ∃ C, ∀ᶠ n in l, ∀ y ∈ V n, ‖f n y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, hC.mono fun n h y hy => by simpa [norm_iteratedFDeriv_zero] using h.2.2 0 le_rfl y hy⟩
end

def connectionCoeffMap (m k : Fin 4) : RealFourSpace →L[ℝ] RealFourSpace :=
  -((EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (EuclideanSpace.single m (1 : ℝ)))

theorem torsionFreeMetricConnection_eq_sum (e : Frame) (x : RealFourSpace) (j : Fin 4) : e.torsionFreeMetricConnection x j = ∑ m, ∑ k, e.connectionCoeff j m k x • connectionCoeffMap m k := by
  ext w m'
  simp [Frame.torsionFreeMetricConnection, Connection.cotangentTensor, connectionCoeffMap, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Pi.single_apply]

section
variable {ι : Type} {l : Filter ι} {V : ι → Set RealFourSpace} {e : ι → Frame}

theorem uniformContDiffBound_connectionCoeff [Fact UniformContDiffBoundClosure] (hc : ∀ k i j m, UniformContDiffBound l V k fun n => (e n).structureCoeff i j m) (k : ℕ) (i j m : Fin 4) :
    UniformContDiffBound l V k fun n => (e n).connectionCoeff i j m := by
  have h := uniformBound_add (uniformBound_add (uniformContDiffBound_clm_apply ((1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (hc k i j m))
    (uniformContDiffBound_clm_apply ((-1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (hc k i m j)))
    (uniformContDiffBound_clm_apply ((-1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (hc k j m i))
  refine uniformContDiffBound_of_eq h ?_
  funext n x; simp [Frame.connectionCoeff]; ring

theorem uniformContDiffBound_torsionFreeMetricConnection [Fact UniformContDiffBoundClosure] (hc : ∀ k i j m, UniformContDiffBound l V k fun n => (e n).structureCoeff i j m)
    (hV : ∀ᶠ n in l, IsOpen (V n)) (k : ℕ) (j : Fin 4) : UniformContDiffBound l V k fun n x => (e n).torsionFreeMetricConnection x j := by
  refine uniformContDiffBound_of_eq (uniformContDiffBound_sum _ hV fun m => uniformContDiffBound_sum _ hV fun k' =>
    uniformContDiffBound_clm_apply (ContinuousLinearMap.toSpanSingleton ℝ (connectionCoeffMap m k')) (uniformContDiffBound_connectionCoeff hc k j m k')) ?_
  funext n x; rw [torsionFreeMetricConnection_eq_sum]; simp

theorem uniformContDiffBound_curvature_torsionFreeMetricConnection [Fact UniformContDiffBoundClosure] (hc : ∀ k i j m, UniformContDiffBound l V k fun n => (e n).structureCoeff i j m) (he : UniformContDiffBound l V 0 e)
    (hV : ∀ᶠ n in l, IsOpen (V n)) (i j : Fin 4) :
    UniformContDiffBound l V 0 fun n x => curvature (e n) (e n).torsionFreeMetricConnection x i j := by
  have hG : ∀ j, UniformContDiffBound l V 1 fun n x => (e n).torsionFreeMetricConnection x j := uniformContDiffBound_torsionFreeMetricConnection hc hV 1
  have hG0 : ∀ j, UniformContDiffBound l V 0 fun n x => (e n).torsionFreeMetricConnection x j := uniformContDiffBound_torsionFreeMetricConnection hc hV 0
  have hd : ∀ i j, UniformContDiffBound l V 0 fun n x => (e n).directionalDeriv i (fun y => (e n).torsionFreeMetricConnection y j) x := by
    intro i j
    have := uniformContDiffBound_clm_apply (ContinuousLinearMap.apply ℝ (RealFourSpace →L[ℝ] RealFourSpace) (EuclideanSpace.single i (1:ℝ)))
      (uniformContDiffBound_bilinear_apply (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace)) (uniformContDiffBound_fderiv (k := 0) (hG j)) he)
    exact uniformContDiffBound_of_eq this (by funext n x; rfl)
  have hm := uniformContDiffBound_sub (uniformContDiffBound_bilinear_apply (ContinuousLinearMap.mul ℝ (RealFourSpace →L[ℝ] RealFourSpace)) (hG0 i) (hG0 j))
    (uniformContDiffBound_bilinear_apply (ContinuousLinearMap.mul ℝ (RealFourSpace →L[ℝ] RealFourSpace)) (hG0 j) (hG0 i))
  have hs := uniformContDiffBound_sum _ hV fun k => uniformContDiffBound_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hc 0 i j k) (hG0 k)
  refine uniformContDiffBound_of_eq (uniformContDiffBound_sub (uniformBound_add (uniformContDiffBound_sub (hd i j) (hd j i)) hm) hs) ?_
  funext n x; rfl

theorem uniformContDiffBound_scalarCurvature [Fact UniformContDiffBoundClosure] (hc : ∀ k i j m, UniformContDiffBound l V k fun n => (e n).structureCoeff i j m) (he : UniformContDiffBound l V 0 e)
    (hV : ∀ᶠ n in l, IsOpen (V n)) : UniformContDiffBound l V 0 fun n => (e n).scalarCurvature := by
  refine uniformContDiffBound_of_eq (uniformContDiffBound_sum _ hV fun j => uniformContDiffBound_sum _ hV fun i => uniformContDiffBound_clm_apply ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single j (1:ℝ)))) (uniformContDiffBound_curvature_torsionFreeMetricConnection hc he hV i j)) ?_
  funext n x; rfl

theorem exists_bound_scalarCurvature_connectionCoeff [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] (U : Set RealFourSpace) (hU : IsOpen U)
    (hfr : UniformlyBoundedFrames l (fun _ => U) e) :
    ∃ S, 0 ≤ S ∧ ∀ᶠ n in l, ∀ x ∈ U, |(e n).scalarCurvature x| ≤ S ∧ ∀ i j k, |(e n).connectionCoeff i j k x| ≤ S := by
  have hcc := (Fact.out : CovariantCoordinateBounds) ι ℝ l (fun _ => U) e hfr
  have hc : ∀ k i j m, UniformContDiffBound l (fun _ => U) k fun n => (e n).structureCoeff i j m := fun k => (hcc.1 k).2.2
  have he : UniformContDiffBound l (fun _ => U) 0 e := (hcc.1 0).1
  have hV : ∀ᶠ _n in l, IsOpen U := Eventually.of_forall fun _ => hU
  obtain ⟨S1, h1⟩ := exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_scalarCurvature hc he hV)
  have h2 : ∀ i j k, ∃ C, ∀ᶠ n in l, ∀ y ∈ U, ‖(e n).connectionCoeff i j k y‖ ≤ C :=
    fun i j k => exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_connectionCoeff hc 0 i j k)
  choose C hC using h2
  have hall : ∀ᶠ n in l, ∀ i j k, ∀ y ∈ U, ‖(e n).connectionCoeff i j k y‖ ≤ C i j k := by
    simp only [eventually_all]
    exact hC
  have hs0 : 0 ≤ ∑ i, ∑ j, ∑ k, |C i j k| := by positivity
  refine ⟨max S1 0 + ∑ i, ∑ j, ∑ k, |C i j k|, by positivity, ?_⟩
  filter_upwards [h1, hall] with n hn hn2 x hx
  refine ⟨?_, fun i j k => ?_⟩
  · have := hn x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left S1 0]
  · have t0 := hn2 i j k x hx
    rw [Real.norm_eq_abs] at t0
    have t1 := Finset.single_le_sum (f := fun k => |C i j k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
    have t2 := Finset.single_le_sum (f := fun j => ∑ k, |C i j k|) (fun _ _ => by positivity)
      (Finset.mem_univ j)
    have t3 := Finset.single_le_sum (f := fun i => ∑ j, ∑ k, |C i j k|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
    linarith [le_abs_self (C i j k), le_max_right S1 0]
end
end NeckDecayBound
end MonopoleEquations
