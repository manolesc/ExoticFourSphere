import MonopoleEquations.BubblingCompactness.RadialGaugeUniformContDiffBound
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeUniformBounds

variable {r s : ℕ} {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {q : ι → RealFourSpace} {e : ι → Frame}
  {A : ι → GaugePotential r s}

def matrixEntryL (m i : Fin 4) : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ℝ :=
  (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))

theorem uniformContDiffBound_matrixEntry [Fact UniformContDiffBoundClosure] {k : ℕ} {O : ι → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hO : UniformContDiffBound l U k O) (m i : Fin 4) :
    UniformContDiffBound l U k fun n x => matrixEntry (O n x) m i := uniformContDiffBound_continuousLinearMap_comp (matrixEntryL m i) hO

theorem uniformContDiffBound_adjointConnection [Fact UniformContDiffBoundClosure] {k : ℕ} (hA : UniformContDiffBound l U k A) : UniformContDiffBound l U k fun n => adjointConnection (A n) :=
  uniformContDiffBound_continuousLinearMap_comp (ContinuousLinearMap.pi fun i => (InfinitesimalGaugeAlgebra.bracket (r := r) (s := s)).comp (piLpProj (InfinitesimalGaugeAlgebra r s) i)) hA

theorem uniformContDiffBound_of_fieldStrength [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact RadialDerivEquationBound] [Fact FieldStrengthPullbackNaturality] {R : ℝ}
    (hFr : UniformlyBoundedFrames l U e)
    (hev : ∀ᶠ n in l, StarConvex ℝ (q n) (U n) ∧ U n ⊆ ball (q n) R ∧ ContDiffOn ℝ ∞ (A n) (U n) ∧
      IsRadialGauge (e n) (A n) (q n) (U n))
    (k : ℕ) (hF : ∀ i j, UniformContDiffBound l U k fun n y => fieldStrength (e n) (A n) y i j) : UniformContDiffBound l U k A := by
  obtain ⟨K, hK⟩ := hFr 0
  have hsm : ∀ᶠ n in l, (e n).IsSmoothOn (U n) := hK.mono fun _ h => h.1
  have hopen : ∀ᶠ n in l, IsOpen (U n) := hsm.mono fun _ h => h.isOpen
  have hcc := (Fact.out : CovariantCoordinateBounds) ι (InfinitesimalGaugeAlgebra r s) l U e hFr
  have hco : UniformContDiffBound l U k fun n => (e n).coframe := (hcc.1 k).2.1
  have he : UniformContDiffBound l U k e := (hcc.1 k).1
  have hq := uniformContDiffBound_sub_center (q := q) (R := R) (hopen.and (hev.mono fun _ h => h.2.1)) k
  have hFf : ∀ m i, UniformContDiffBound l U k fun n x => fieldStrength Frame.flat (coordinatePotential (e n) (A n)) x m i := by
    intro m i
    refine uniformContDiffBound_congr (f := fun n x => ∑ m', ∑ n', (matrixEntry ((e n).coframe x) m' m * matrixEntry ((e n).coframe x) n' i) •
      fieldStrength (e n) (A n) x m' n') ?_ ?_
    · refine uniformContDiffBound_finset_sum _ hopen fun m' _ => uniformContDiffBound_finset_sum _ hopen fun n' _ => uniformContDiffBound_smul ?_ (hF m' n')
      exact uniformContDiffBound_bilinear (ContinuousLinearMap.mul ℝ ℝ) (uniformContDiffBound_matrixEntry hco m' m) (uniformContDiffBound_matrixEntry hco n' i)
    · filter_upwards [hsm, hev] with n hs hv x hx
      exact fieldStrength_coordinatePotential hs hv.2.2.1 hx m i
  have hG : UniformContDiffBound l U k fun n x => (WithLp.toLp 2 fun i =>
      ∑ m, (x - q n) m • fieldStrength Frame.flat (coordinatePotential (e n) (A n)) x m i : CotangentTensor (InfinitesimalGaugeAlgebra r s)) := by
    refine (uniformContDiffBound_piLp_iff hopen).mp fun i => ?_
    refine uniformContDiffBound_congr (f := fun n x => ∑ m, (x - q n) m • fieldStrength Frame.flat (coordinatePotential (e n) (A n)) x m i) ?_
      (Eventually.of_forall fun _ _ _ => rfl)
    refine uniformContDiffBound_finset_sum _ hopen fun m _ => uniformContDiffBound_smul ?_ (hFf m i)
    exact uniformContDiffBound_continuousLinearMap_comp (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ) hq
  have ha : UniformContDiffBound l U k fun n => coordinatePotential (e n) (A n) := by
    refine (Fact.out : RadialDerivEquationBound) ι (CotangentTensor (InfinitesimalGaugeAlgebra r s)) l U q _ _ k 1 le_rfl ?_ hG
    filter_upwards [hsm, hev] with n hs hv
    refine ⟨hv.1, contDiffOn_coordinatePotential hs hv.2.2.1, fun x hx => ?_⟩
    exact fderiv_radial_add_eq_sum_fieldStrength hs.isOpen (contDiffOn_coordinatePotential hs hv.2.2.1) hv.2.2.2 hx
  refine uniformContDiffBound_congr (f := fun n x => (WithLp.toLp 2 fun i =>
    ∑ m, matrixEntry (e n x) m i • coordinatePotential (e n) (A n) x m : CotangentTensor (InfinitesimalGaugeAlgebra r s))) ?_ ?_
  · refine (uniformContDiffBound_piLp_iff hopen).mp fun i => ?_
    refine uniformContDiffBound_congr (f := fun n x => ∑ m, matrixEntry (e n x) m i • coordinatePotential (e n) (A n) x m) ?_
      (Eventually.of_forall fun _ _ _ => rfl)
    refine uniformContDiffBound_finset_sum _ hopen fun m _ => uniformContDiffBound_smul (uniformContDiffBound_matrixEntry he m i) ?_
    exact (uniformContDiffBound_piLp_iff hopen).mpr ha m
  · filter_upwards [hsm] with n hs x hx
    exact eq_sum_matrixEntry_smul_coordinatePotential hs hx

end RadialGaugeUniformBounds

open RadialGaugeUniformBounds in
theorem radialGaugeBound_of_uniformContDiffBoundClosure [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact RadialDerivEquationBound] [Fact FieldStrengthPullbackNaturality] : RadialGaugeBound := by
  intro r s ι l U q e A R hFr hev hF k
  obtain ⟨K, hK⟩ := hFr 0
  have hsm : ∀ᶠ n in l, (e n).IsSmoothOn (U n) := hK.mono fun _ h => h.1
  have hopen : ∀ᶠ n in l, IsOpen (U n) := hsm.mono fun _ h => h.isOpen
  have hcc := (Fact.out : CovariantCoordinateBounds) ι (InfinitesimalGaugeAlgebra r s) l U e hFr
  have hc : ∀ᶠ n in l, ∀ i j m, ContDiffOn ℝ ∞ ((e n).structureCoeff i j m) (U n) := by
    simp only [eventually_all]
    intro i j m
    obtain ⟨_, h⟩ := (hcc.1 0).2.2 i j m
    exact h.mono fun _ h => h.2.1
  have hFs : ∀ i j, ∀ᶠ n in l, ContDiffOn ℝ ∞ (fun y => fieldStrength (e n) (A n) y i j) (U n) :=
    fun i j => by
      filter_upwards [hsm, hc, hev] with n hs hcn hv
      exact contDiffOn_fieldStrength hs hcn hv.2.2.1 i j
  induction k with
  | zero =>
    apply uniformContDiffBound_of_fieldStrength hFr hev 0
    intro i j
    obtain ⟨C, hC⟩ := hF 0
    refine ⟨C, ?_⟩
    filter_upwards [hC, hopen, hFs i j] with n hn ho hs
    refine ⟨ho, hs, fun j' hj' y hy => ?_⟩
    obtain rfl : j' = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    exact hn [] (by simp) i j y hy
  | succ k ih =>
    apply uniformContDiffBound_of_fieldStrength hFr hev (k + 1)
    intro i j
    obtain ⟨C, hC⟩ := hF (k + 1)
    refine hcc.2.1 k (fun n => adjointConnection (A n)) (fun n y => fieldStrength (e n) (A n) y i j) (uniformContDiffBound_adjointConnection ih) ⟨C, ?_⟩
    filter_upwards [hC, hFs i j] with n hn hs
    exact ⟨hs, fun I hI x hx => hn I hI i j x hx⟩

instance instFactRadialGaugeBound
    [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact RadialDerivEquationBound] [Fact FieldStrengthPullbackNaturality] : Fact RadialGaugeBound :=
  ⟨radialGaugeBound_of_uniformContDiffBoundClosure⟩

end MonopoleEquations
