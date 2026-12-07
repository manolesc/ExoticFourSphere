import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationComparison
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Set Topology Bundle
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable (n : ℕ)

def OrientationFiber : Type := Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)

instance instInvolutiveNegOrientationFiber : InvolutiveNeg (OrientationFiber n) :=
  inferInstanceAs (InvolutiveNeg (Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)))

instance instTopologicalSpaceOrientationFiber : TopologicalSpace (OrientationFiber n) := ⊥

instance instDiscreteTopologyOrientationFiber : DiscreteTopology (OrientationFiber n) := ⟨rfl⟩

def orientationTransport (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (o : OrientationFiber n) : OrientationFiber n :=
  if 0 < A.det then o else -o

lemma orientationTransport_of_det_pos {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (h : 0 < A.det) (o : OrientationFiber n) :
    orientationTransport n A o = o := if_pos h

lemma orientationTransport_of_det_neg {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (h : A.det < 0) (o : OrientationFiber n) :
    orientationTransport n A o = -o := if_neg (not_lt.2 h.le)

lemma det_one_continuousLinearMap : (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det = 1 := by
  unfold ContinuousLinearMap.det; exact LinearMap.det_id

lemma orientationTransport_one (o : OrientationFiber n) : orientationTransport n (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) o = o :=
  orientationTransport_of_det_pos n (by rw [det_one_continuousLinearMap]; exact one_pos) o

lemma orientationTransport_comp {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (o : OrientationFiber n) : orientationTransport n B (orientationTransport n A o) = orientationTransport n (B.comp A) o := by
  have hdet : (B.comp A).det = B.det * A.det := by
    unfold ContinuousLinearMap.det; exact LinearMap.det_comp _ _
  unfold orientationTransport
  rw [hdet]
  rcases hA.lt_or_gt with hA | hA <;> rcases hB.lt_or_gt with hB | hB
  · rw [if_neg (not_lt.2 hA.le), if_neg (not_lt.2 hB.le), if_pos (mul_pos_of_neg_of_neg hB hA)]; exact neg_neg o
  · rw [if_neg (not_lt.2 hA.le), if_pos hB, if_neg (not_lt.2 (mul_neg_of_pos_of_neg hB hA).le)]
  · rw [if_pos hA, if_neg (not_lt.2 hB.le), if_neg (not_lt.2 (mul_neg_of_neg_of_pos hB hA).le)]
  · rw [if_pos hA, if_pos hB, if_pos (mul_pos hB hA)]

lemma orientation_map_eq_orientationTransport (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (o : OrientationFiber n) :
    Orientation.map (Fin n) A.toLinearEquiv o = orientationTransport n (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) o := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  have hdet : LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det := rfl
  by_cases h : 0 < (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det
  · rw [orientationTransport_of_det_pos n h, (Orientation.map_eq_iff_det_pos o A.toLinearEquiv hcard).2 (hdet ▸ h)]
  · have hne : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 := by
      rw [← hdet]; exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
    have hlt : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det < 0 := lt_of_le_of_ne (not_lt.1 h) hne
    rw [orientationTransport_of_det_neg n hlt]
    exact (Orientation.map_eq_neg_iff_det_neg o A.toLinearEquiv hcard).2 (hdet ▸ hlt)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

lemma det_coordChange_ne_zero (i j : atlas (EuclideanSpace ℝ (Fin n)) M) {x : M}
    (hx : x ∈ i.1.source ∩ j.1.source) : ((tangentBundleCore (𝓡 n) M).coordChange i j x).det ≠ 0 := by
  have h1 : ((tangentBundleCore (𝓡 n) M).coordChange j i x).comp
      ((tangentBundleCore (𝓡 n) M).coordChange i j x) = 1 :=
    ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.comp_apply, (tangentBundleCore (𝓡 n) M).coordChange_comp i j i x ⟨⟨hx.1, hx.2⟩, hx.1⟩,
        (tangentBundleCore (𝓡 n) M).coordChange_self i x hx.1]
      rfl
  intro h0
  have := congrArg ContinuousLinearMap.det h1
  have hmul : (((tangentBundleCore (𝓡 n) M).coordChange j i x).comp
      ((tangentBundleCore (𝓡 n) M).coordChange i j x)).det =
      ((tangentBundleCore (𝓡 n) M).coordChange j i x).det * ((tangentBundleCore (𝓡 n) M).coordChange i j x).det := by
    unfold ContinuousLinearMap.det; exact LinearMap.det_comp _ _
  rw [hmul, h0, mul_zero, det_one_continuousLinearMap] at this
  exact zero_ne_one this

def orientationCoverBundle : FiberBundleCore (atlas (EuclideanSpace ℝ (Fin n)) M) M (OrientationFiber n) where
  baseSet i := i.1.source
  isOpen_baseSet i := i.1.open_source
  indexAt := achart (EuclideanSpace ℝ (Fin n))
  mem_baseSet_at := mem_chart_source (EuclideanSpace ℝ (Fin n))
  coordChange i j x := orientationTransport n ((tangentBundleCore (𝓡 n) M).coordChange i j x)
  coordChange_self i x hx o := by
    have : (tangentBundleCore (𝓡 n) M).coordChange i i x = 1 :=
      ContinuousLinearMap.ext fun v => (tangentBundleCore (𝓡 n) M).coordChange_self i x hx v
    rw [this]; exact orientationTransport_one n o
  continuousOn_coordChange i j := by
    have hc : ContinuousOn (fun x => ((tangentBundleCore (𝓡 n) M).coordChange i j x).det)
        (i.1.source ∩ j.1.source) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn ((tangentBundleCore (𝓡 n) M).continuousOn_coordChange i j)
    have hopen : IsOpen (i.1.source ∩ j.1.source) := i.1.open_source.inter j.1.open_source
    rw [continuousOn_prod_of_discrete_right]
    intro o
    have hS : {a : M | (a, o) ∈ (i.1.source ∩ j.1.source) ×ˢ (univ : Set (OrientationFiber n))} = i.1.source ∩ j.1.source := by
      ext a; simp
    rw [hS]
    apply continuousOn_of_locally_continuousOn
    intro x hx
    rcases (det_coordChange_ne_zero n M i j hx).lt_or_gt with hneg | hpos
    · refine ⟨(i.1.source ∩ j.1.source) ∩
        (fun x => ((tangentBundleCore (𝓡 n) M).coordChange i j x).det) ⁻¹' Iio 0,
        hc.isOpen_inter_preimage hopen isOpen_Iio, ⟨hx, hneg⟩, ?_⟩
      exact (continuousOn_const (c := -o)).congr fun y hy => orientationTransport_of_det_neg n hy.2.2 o
    · refine ⟨(i.1.source ∩ j.1.source) ∩
        (fun x => ((tangentBundleCore (𝓡 n) M).coordChange i j x).det) ⁻¹' Ioi 0,
        hc.isOpen_inter_preimage hopen isOpen_Ioi, ⟨hx, hpos⟩, ?_⟩
      exact (continuousOn_const (c := o)).congr fun y hy => orientationTransport_of_det_pos n hy.2.2 o
  coordChange_comp i j k x hx o := by
    rw [orientationTransport_comp n (det_coordChange_ne_zero n M i j ⟨hx.1.1, hx.1.2⟩)
      (det_coordChange_ne_zero n M j k ⟨hx.1.2, hx.2⟩)]
    congr 1
    exact ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.comp_apply]; exact (tangentBundleCore (𝓡 n) M).coordChange_comp i j k x hx v

abbrev OrientationDoubleCover : Type _ := (orientationCoverBundle n M).TotalSpace

theorem isCoveringMap_orientationCoverBundle : IsCoveringMap (π (OrientationFiber n) (orientationCoverBundle n M).Fiber) :=
  FiberBundle.isCoveringMap

def ContinuousTangentOrientation.ofSection (s : M → OrientationDoubleCover n M) (hs : Continuous s)
    (hπ : ∀ x, (s x).proj = x) : ContinuousTangentOrientation n M where
  toFun x := (s x).2
  eventually_eq x := by
    classical
    let Z := orientationCoverBundle n M
    have hsx : ∀ y, s y = ⟨y, (s y).2⟩ := fun y => by
      have h := hπ y
      rcases hsy : s y with ⟨b, o⟩
      rw [hsy] at h
      change b = y at h
      subst h
      rfl
    have hcont : ContinuousAt (fun y => ((Z.localTrivAt x) (s y)).2) x := by
      have h1 : ContinuousOn (Z.localTrivAt x) (Z.localTrivAt x).source := (Z.localTrivAt x).continuousOn
      have h2 : s x ∈ (Z.localTrivAt x).source := by
        rw [Z.mem_localTrivAt_source, hπ]; exact Z.mem_baseSet_at x
      exact (continuous_snd.continuousAt.comp ((h1.continuousAt ((Z.localTrivAt x).open_source.mem_nhds h2)))).comp
        hs.continuousAt
    have hloc : ∀ᶠ y in 𝓝 x, ((Z.localTrivAt x) (s y)).2 = ((Z.localTrivAt x) (s x)).2 :=
      hcont.preimage_mem_nhds ((isOpen_discrete {((Z.localTrivAt x) (s x)).2}).mem_nhds rfl)
    have hbase : ∀ᶠ y in 𝓝 x, y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source :=
      (chartAt _ x).open_source.mem_nhds (mem_chart_source _ x)
    have hval : ∀ y, ((Z.localTrivAt x) (s y)).2 =
        orientationTransport n ((tangentBundleCore (𝓡 n) M).coordChange (achart (EuclideanSpace ℝ (Fin n)) y)
          (achart (EuclideanSpace ℝ (Fin n)) x) y) (s y).2 := fun y => by
      conv_lhs => rw [hsx y]
      rfl
    have htan : ∀ y (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).baseSet) (o : OrientationFiber n),
        Orientation.map (Fin n) ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearEquivAt
          ℝ y hy).toLinearEquiv o =
        orientationTransport n ((tangentBundleCore (𝓡 n) M).coordChange (achart (EuclideanSpace ℝ (Fin n)) y)
          (achart (EuclideanSpace ℝ (Fin n)) x) y) o := by
      intro y hy o
      have hA : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearEquivAt ℝ y hy :
          TangentSpace (𝓡 n) y →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          (tangentBundleCore (𝓡 n) M).coordChange (achart (EuclideanSpace ℝ (Fin n)) y)
            (achart (EuclideanSpace ℝ (Fin n)) x) y := by
        rw [Trivialization.coe_continuousLinearEquivAt_eq' _ hy,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := 𝓡 n) hy]
      refine (orientation_map_eq_orientationTransport n _ o).trans ?_
      exact congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => orientationTransport n A o) hA
    filter_upwards [hloc, hbase] with y hy hyc
    refine ⟨hyc, ?_⟩
    exact (htan y hyc _).trans ((hval y).symm.trans (hy.trans ((hval x).trans (htan x _ _).symm)))

instance instNonemptyOrientationFiber : Nonempty (OrientationFiber n) := ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation⟩

theorem nonempty_manifoldOrientation_of_simplyConnected [SimplyConnectedSpace M] :
    Nonempty (ContinuousTangentOrientation n M) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨o₀⟩ := (inferInstance : Nonempty (OrientationFiber n))
  let e₀ : OrientationDoubleCover n M := ⟨x₀, o₀⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMap_orientationCoverBundle n M).existsUnique_continuousMap_lifts (ContinuousMap.id M) x₀ e₀ rfl
  exact ⟨ContinuousTangentOrientation.ofSection n M F F.continuous fun x => congrFun hF x⟩

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
