import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FiniteRankLimitConjugation
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace StabilizationPathInvariance
open InvariantOrientationSymmetryValuedGauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem conjugate_stabilization (m n : ℕ) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (T : E →L[ℝ] F) :
    conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (stabilization T m n) =
      stabilization (conjugate a b T) m n := by
  ext x <;> simp [conjugate, stabilization]

theorem stabilization_sub (m n : ℕ) (A B : E →L[ℝ] F) : stabilization A m n - stabilization B m n = stabilization (A - B) m n := by
  ext x <;> simp [stabilization]

theorem isFiniteRankLimit_stabilization [Fact ApproximableIsClosedIdeal] (m n : ℕ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (stabilization K m n) := by
  have e : stabilization K m n = (K.prod (0 : E →L[ℝ] RealCoordinateSpace n)) ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m) := by
    ext x <;> simp [stabilization]
  rw [e]; exact isFiniteRankLimit_precomp _ (isFiniteRankLimit_prod_zero_of_isFiniteRankLimit n h)

theorem isFiniteRankLimit_conjugate_stabilization_sub [Fact ApproximableIsClosedIdeal] (m n : ℕ) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) {B : E →L[ℝ] F}
    (h : IsFiniteRankLimit (conjugate a b B - B)) :
    IsFiniteRankLimit (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (stabilization B m n) -
      stabilization B m n) := by
  rw [conjugate_stabilization, stabilization_sub]; exact isFiniteRankLimit_stabilization m n h

theorem continuous_stabilization (m n : ℕ) : Continuous fun B : E →L[ℝ] F => stabilization B m n := by
  have : (fun B : E →L[ℝ] F => stabilization B m n) =
      fun B => ContinuousLinearMap.prodMapL ℝ E F (RealCoordinateSpace m) (RealCoordinateSpace n) (B, 0) := by
    funext B; rfl
  rw [this]; fun_prop

theorem continuous_conjugate (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) : Continuous fun B : E →L[ℝ] F => conjugate a b B := by
  unfold conjugate
  exact ((ContinuousLinearMap.compL ℝ E F F (b : F →L[ℝ] F)).continuous).comp
    ((ContinuousLinearMap.compL ℝ E E F).flip (a.symm : E →L[ℝ] E)).continuous

theorem apply_one_eq_apply_zero_of_locally_const (f : ℝ → ℤ) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, f t = f s) :
    f 1 = f 0 := by
  have hc : ContinuousOn f (Icc 0 1) := by
    intro s hs
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact h s hs
  exact isPreconnected_Icc.constant hc (by norm_num) (by norm_num)

theorem index_eq_index_zero_of_continuousOn [Fact IndexStability] (R : ℝ → E →L[ℝ] F) (hR : ContinuousOn R (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, IsFiniteIndex (R s)) : ∀ s ∈ Icc (0 : ℝ) 1, index (R s) = index (R 0) := by
  intro s hs
  have hmap : MapsTo (fun t : ℝ => s * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hc : ContinuousOn (fun t => R (s * t)) (Icc 0 1) :=
    hR.comp (continuous_const.mul continuous_id).continuousOn hmap
  have := ((Fact.out : IndexStability) E F (R 0) (hF 0 (by norm_num))).2.2 (fun t => R (s * t)) hc
    (fun t ht => hF _ (hmap ht))
  simpa using this

end StabilizationPathInvariance
open StabilizationPathInvariance InvariantOrientationSymmetryValuedGauge

theorem indexSignPathInvariance [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus]
    [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal] : OrientationActionSignHomotopyInvariant := by
  intro E _ _ _ F _ _ _ R a b hR hRs
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, IsFiniteIndex (R s) := fun s hs => (hRs s hs).1
  set i := index (R 0)
  set m := (-i).toNat
  set n := i.toNat
  have hind := index_eq_index_zero_of_continuousOn R hR hF
  have hR' : ContinuousOn (fun s => stabilization (R s) m n) (Icc 0 1) :=
    (continuous_stabilization m n).comp_continuousOn hR
  have hF' : ∀ t ∈ Icc (0 : ℝ) 1, IsFiniteIndex (stabilization (R t) m n) ∧ index (stabilization (R t) m n) = 0 := by
    intro t ht
    obtain ⟨h1, h2⟩ := ((Fact.out : IndexCalculus) E F (R t)).2.2.2.1 (hF t ht) m n
    refine ⟨h1, ?_⟩
    rw [h2, hind t ht]; omega
  obtain ⟨S, hSc, hS⟩ := (Fact.out : IndexZeroPathInvertibleLift) _ _ _ hR' hF'
  set a' := a.prodCongr (.refl ℝ (RealCoordinateSpace m))
  set b' := b.prodCongr (.refl ℝ (RealCoordinateSpace n))
  have hcpt : ∀ s ∈ Icc (0 : ℝ) 1, IsFiniteRankLimit (conjugate a' b' (S s) - S s) := fun s hs =>
    isFiniteRankLimit_conjugate_sub_self_of_sub a' b' (hS s hs).2 (isFiniteRankLimit_conjugate_stabilization_sub m n a b (hRs s hs).2)
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, orientationActionSign (R s) a b = relativeSign (S s) (conjugate a' b' (S s)) := fun s hs =>
    (((Fact.out : OrientationActionSignEqRelativeSign) E F (R s) (hF s hs)).2 a b (hRs s hs).2).1 m n (S s)
      (hS s hs).1 (hS s hs).2
  rw [heq 1 (by norm_num), heq 0 (by norm_num)]
  apply apply_one_eq_apply_zero_of_locally_const (fun s => relativeSign (S s) (conjugate a' b' (S s)))
  intro s hs
  have hloc := (((Fact.out : RelativeSignCalculus) _ _).2.2 (S s) (conjugate a' b' (S s)) (hS s hs).1
    (isInvertible_conjugate_of_isInvertible a' b' (hS s hs).1) (hcpt s hs)).1
  have hT : Tendsto (fun t => (S t, conjugate a' b' (S t))) (𝓝[Icc (0 : ℝ) 1] s)
      (𝓝 (S s, conjugate a' b' (S s))) :=
    ((hSc s hs).prodMk ((continuous_conjugate a' b').continuousAt.comp_continuousWithinAt (hSc s hs)))
  filter_upwards [hT.eventually hloc, self_mem_nhdsWithin] with t ht htI
  exact ht (hcpt t htI)

instance instFactAutomorphismSignPathInvariance
    [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign]
    [Fact ApproximableIsClosedIdeal] : Fact OrientationActionSignHomotopyInvariant := ⟨indexSignPathInvariance⟩

end MonopoleEquations
