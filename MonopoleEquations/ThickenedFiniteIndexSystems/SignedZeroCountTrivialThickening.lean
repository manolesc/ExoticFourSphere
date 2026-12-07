import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCountInvariance
open ParametrizedGaugeSystem

def zeroMultisection {r : ℕ} {Z : Type} [TopologicalSpace Z] (K : FibredBundleSection r Z) : K.Multisection where
  branchCount := 1
  branchCount_pos := Nat.one_pos
  values := fun _ _ => {0}
  values_eq_map_transition := fun i j y _ => by simp
  exists_smooth_branches := fun i x₀ hx₀ => ⟨(K.chart i).target, fun _ _ => 0, (K.chart i).open_target, hx₀, subset_rfl,
    fun _ => contDiffOn_const, fun x _ => by simp⟩

theorem sign_eq_ite_of_ne_zero {d : ℝ} (h : d ≠ 0) : ((SignType.sign d : SignType) : ℤ) = if 0 < d then 1 else -1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [sign_neg h, not_lt.2 h.le]
  · simp [sign_pos h, h]

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem mem_trivialThickening_zeroSet_zero_iff (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X))
    {ε : ℝ} (hε : 0 < ε) (hO : O ⊆ 𝒢.domain) {S : Set ℝ} (hS : 𝒢.zeroSetOn S ⊆ O) {t : ℝ} (ht : t ∈ S) (x : X) :
    (t, x, (0 : RealCoordinateSpace N)) ∈ (𝒢.trivialThickening σ O ε).zeroSet ↔ (t, x) ∈ 𝒢.zeroSet := by
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    refine ⟨hO h1, ?_⟩
    simpa [ParametrizedGaugeSystem.trivialThickening] using h2
  · intro h
    refine ⟨⟨hS ⟨h, ht⟩, by simpa using hε⟩, ?_⟩
    simpa [ParametrizedGaugeSystem.trivialThickening] using h.2

theorem isRegularSlice_and_signedZeroCount_eq_of_trivialThickening (hQT : OrbitMapOpenSeparated) (hCS : SignedZeroCountEqSumSigns) (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hR : 𝒢.IsOrientedIndexZero R) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) {ε : ℝ} (hε : 0 < ε)
    (hO : O ⊆ 𝒢.domain) (hZO : 𝒢.zeroSetOn (Icc 0 1) ⊆ O) (hTv : (𝒢.trivialThickening σ O ε).IsAdmissible)
    (K : FibredBundleSection N (𝒢.trivialThickening σ O ε).orbitZeroSet)
    (hKz : ∀ (z : ℝ × X × RealCoordinateSpace N) (hz : z ∈ (𝒢.trivialThickening σ O ε).zeroSet),
      K.time ⟨_, z, hz, rfl⟩ = z.1 ∧ (∀ i, K.localSection i ⟨_, z, hz, rfl⟩ = z.2.2) ∧
      ∃ v : RealCoordinateSpace N →L[ℝ] X × RealCoordinateSpace N, (𝒢.trivialThickening σ O ε).IsKernelBasisModOrbit z.1 z.2 v ∧
        (𝒢.trivialThickening σ O ε).orientationSign (trivialThickeningOrientation R N) z.1 z.2 v = 1 ∧
        K.sliceDetFDeriv (K.chartIndexAt ⟨_, z, hz, rfl⟩) ⟨_, z, hz, rfl⟩ = (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det)
    (hTs : ∀ t x (v : RealCoordinateSpace N →L[ℝ] X × RealCoordinateSpace N), (t, x, (0 : RealCoordinateSpace N)) ∈ (𝒢.trivialThickening σ O ε).zeroSet →
      Function.Surjective (𝒢.linearizedEquation t x) → (𝒢.trivialThickening σ O ε).IsKernelBasisModOrbit t (x, 0) v →
      (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det ≠ 0 ∧
      (𝒢.trivialThickening σ O ε).orientationSign (trivialThickeningOrientation R N) t (x, 0) v *
        (if 0 < (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det then 1 else -1) =
        relativeSign (R t) ((𝒢.deformationOperator t x).prod 0))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hreg : 𝒢.IsRegularAt a) : K.IsRegularSlice a ∧ K.signedZeroCount a = 𝒢.signedZeroCount R a := by
  have hq𝒢 := (hQT X Y L L' G 𝒢 hR.isAdmissible).2.2.1
  have hqT := (hQT (X × RealCoordinateSpace N) Y L L' G (𝒢.trivialThickening σ O ε) hTv).2.2.1
  obtain ⟨hfin, hsurj⟩ := hreg
  set e := hfin.toFinset.equivFin.symm
  have hx : ∀ i, ∃ x : X, (a, x) ∈ 𝒢.zeroSet ∧ 𝒢.toOrbitSpace (a, x) = (e i : 𝒢.OrbitSpace) := by
    intro i
    obtain ⟨z, ⟨hz, hza⟩, hzq⟩ := hfin.mem_toFinset.1 (e i).2
    have hz' : z = (a, z.2) := Prod.ext hza rfl
    rw [hz'] at hz hzq
    exact ⟨z.2, hz, hzq⟩
  choose x hxZ hxq using hx
  have hdist : ∀ i j g, x j = 𝒢.action a g (x i) → i = j := by
    intro i j g h
    have h' : 𝒢.toOrbitSpace (a, x i) = 𝒢.toOrbitSpace (a, x j) := (hq𝒢 _ _).2 ⟨rfl, g, h⟩
    rw [hxq, hxq] at h'
    exact e.injective (Subtype.ext h')
  have hcov : ∀ y, (a, y) ∈ 𝒢.zeroSet → ∃ i g, y = 𝒢.action a g (x i) := by
    intro y hy
    have hm : 𝒢.toOrbitSpace (a, y) ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨(a, y), ⟨hy, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨_, hm⟩
    have h' : 𝒢.toOrbitSpace (a, x i) = 𝒢.toOrbitSpace (a, y) := by rw [hxq, hi]
    obtain ⟨-, g, hg⟩ := (hq𝒢 _ _).1 h'
    exact ⟨i, g, hg⟩
  obtain ⟨-, hc⟩ := (hCS X Y L L' G 𝒢 R hR a).2 _ x (fun i => ⟨hxZ i, hsurj _ (hxZ i)⟩) hdist hcov
  have hT : ∀ i, (a, x i, (0 : RealCoordinateSpace N)) ∈ (𝒢.trivialThickening σ O ε).zeroSet := fun i =>
    (mem_trivialThickening_zeroSet_zero_iff 𝒢 σ O hε hO hZO ha _).2 (hxZ i)
  let yh : Fin _ → (𝒢.trivialThickening σ O ε).orbitZeroSet := fun i => ⟨_, _, hT i, rfl⟩
  have hinj : Function.Injective yh := by
    intro i j h
    have h' : (𝒢.trivialThickening σ O ε).toOrbitSpace (a, x i, 0) = (𝒢.trivialThickening σ O ε).toOrbitSpace (a, x j, 0) := congrArg Subtype.val h
    obtain ⟨-, g, hg⟩ := (hqT _ _).1 h'
    exact hdist i j g (congrArg Prod.fst hg)
  have hzeros : K.sliceZeros a = range yh := by
    ext y
    obtain ⟨_, ⟨t, w, l⟩, hz, rfl⟩ := y
    obtain ⟨h1, h2, -⟩ := hKz _ hz
    simp only [FibredBundleSection.sliceZeros, mem_ofPred_eq, h1, h2, mem_range]
    constructor
    · rintro ⟨rfl, rfl⟩
      obtain ⟨i, g, hg⟩ := hcov w ((mem_trivialThickening_zeroSet_zero_iff 𝒢 σ O hε hO hZO ha w).1 hz)
      exact ⟨i, Subtype.ext ((hqT _ _).2 ⟨rfl, g, Prod.ext hg rfl⟩)⟩
    · rintro ⟨i, hi⟩
      obtain ⟨h1', g, h2'⟩ := (hqT _ _).1 (congrArg Subtype.val hi)
      exact ⟨h1', congrArg Prod.snd h2'⟩
  have hjac : ∀ i, K.sliceDetFDeriv (K.chartIndexAt (yh i)) (yh i) ≠ 0 ∧
      ((SignType.sign (K.sliceDetFDeriv (K.chartIndexAt (yh i)) (yh i)) : ℤ)) = relativeSign (R a) ((𝒢.deformationOperator a (x i)).prod 0) := by
    intro i
    obtain ⟨-, -, v, hv, hsg, hj⟩ := hKz _ (hT i)
    obtain ⟨hd, hs⟩ := hTs a (x i) v (hT i) (hsurj _ (hxZ i)) hv
    rw [hsg, one_mul] at hs
    refine ⟨?_, ?_⟩
    · show K.sliceDetFDeriv (K.chartIndexAt ⟨_, _, hT i, rfl⟩) ⟨_, _, hT i, rfl⟩ ≠ 0
      rw [hj]; exact hd
    · show ((SignType.sign (K.sliceDetFDeriv (K.chartIndexAt ⟨_, _, hT i, rfl⟩) ⟨_, _, hT i, rfl⟩) : ℤ)) = _
      rw [hj, sign_eq_ite_of_ne_zero hd, hs]
  refine ⟨⟨by rw [hzeros]; exact finite_range yh, ?_⟩, ?_⟩
  · intro y hy
    rw [hzeros] at hy
    obtain ⟨i, rfl⟩ := hy
    exact (hjac i).1
  · rw [hc, FibredBundleSection.signedZeroCount, hzeros, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ => (hjac i).2

end SignedZeroCountInvariance
end MonopoleEquations
