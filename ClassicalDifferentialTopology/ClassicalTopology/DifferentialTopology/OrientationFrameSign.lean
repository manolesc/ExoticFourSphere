import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumberSymmetry
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LevelSetSubmanifold
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormLocalFlow
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Topology
open Set Function Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

section

variable (n : ℕ)

def modelTangentBasis (x : EuclideanSpace ℝ (Fin n)) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def modelOrientation : ContinuousTangentOrientation n (EuclideanSpace ℝ (Fin n)) where
  toFun x := (modelTangentBasis n x).orientation
  eventually_eq x := by
    refine Filter.Eventually.of_forall fun y => ⟨?_, ?_⟩
    · rw [TangentBundle.trivializationAt_baseSet]; exact mem_univ _
    · have h : ∀ (z : EuclideanSpace ℝ (Fin n))
          (hz : z ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).baseSet),
          ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearEquivAt ℝ z hz
            ).toLinearEquiv = LinearEquiv.refl ℝ _ := fun z hz => by
        apply LinearEquiv.toLinearMap_injective
        apply LinearMap.ext
        intro v
        change ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearEquivAt ℝ z hz) v = v
        rw [Trivialization.coe_continuousLinearEquivAt_eq, TangentBundle.continuousLinearMapAt_model_space]
        rfl
      rw [h, h]
      rfl

@[simp] lemma modelOrientation_apply (x : EuclideanSpace ℝ (Fin n)) :
    (modelOrientation n).toFun x = (modelTangentBasis n x).orientation := rfl

end

section

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma realSign_of_pos {d : ℝ} (h : 0 < d) : realSign d = 1 := by unfold realSign; rw [if_pos h]

lemma realSign_of_neg {d : ℝ} (h : d < 0) : realSign d = -1 := by
  unfold realSign; rw [if_neg (not_lt.2 h.le), if_pos h]

@[simp] lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

lemma realSign_mul (a b : ℝ) : realSign (a * b) = realSign a * realSign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [realSign_of_pos (mul_pos_of_neg_of_neg ha hb), realSign_of_neg ha, realSign_of_neg hb]; norm_num
    · simp
    · rw [realSign_of_neg (mul_neg_of_neg_of_pos ha hb), realSign_of_neg ha, realSign_of_pos hb]; norm_num
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [realSign_of_neg (mul_neg_of_pos_of_neg ha hb), realSign_of_pos ha, realSign_of_neg hb]; norm_num
    · simp
    · rw [realSign_of_pos (mul_pos ha hb), realSign_of_pos ha, realSign_of_pos hb]; norm_num

lemma realSign_eq_one_or_neg_one_of_ne_zero {d : ℝ} (h : d ≠ 0) : realSign d = 1 ∨ realSign d = -1 := by
  rcases h.lt_or_gt with h | h
  · exact Or.inr (realSign_of_neg h)
  · exact Or.inl (realSign_of_pos h)

lemma basisSign_eq_one_or_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (o : Orientation ℝ V ι) :
    basisSign b o = 1 ∨ basisSign b o = -1 := by
  unfold basisSign; split_ifs <;> simp

lemma basisSign_orientation_eq_realSign_det (B b : Module.Basis (Fin m) ℝ V) :
    basisSign b B.orientation = realSign (B.det b) := by
  unfold basisSign
  have hprod : 0 < b.det B * B.det b := by rw [Module.Basis.det_mul_det, Module.Basis.det_self]; exact one_pos
  by_cases h : b.orientation = B.orientation
  · rw [if_pos h]
    have h1 : 0 < b.det B := (b.orientation_eq_iff_det_pos B).1 h
    rcases mul_pos_iff.1 hprod with ⟨_, h2⟩ | ⟨h2, _⟩
    · rw [realSign_of_pos h2]
    · exact absurd h1 (not_lt.2 h2.le)
  · rw [if_neg h]
    have h1 : ¬ 0 < b.det B := fun h' => h ((b.orientation_eq_iff_det_pos B).2 h')
    rcases mul_pos_iff.1 hprod with ⟨h2, _⟩ | ⟨_, h2⟩
    · exact absurd h2 h1
    · rw [realSign_of_neg h2]

variable (B : Module.Basis (Fin m) ℝ V) (o : Orientation ℝ V (Fin m))

def frameSign (f : Fin m → V) : ℤ := basisSign B o * realSign (B.det f)

lemma frameSign_basis_eq_basisSign (b : Module.Basis (Fin m) ℝ V) : frameSign B o b = basisSign b o := by
  unfold frameSign
  rcases B.orientation_eq_or_eq_neg o with h | h
  · rw [h, basisSign_orientation_eq_realSign_det B b]
    unfold basisSign; rw [if_pos rfl, one_mul]
  · rw [h, basisSign_neg, basisSign_neg, basisSign_orientation_eq_realSign_det B b]
    unfold basisSign; rw [if_pos rfl]; ring

end

section

variable {k : ℕ} {N M : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]
  (ι : N → M) (ν : (x : N) → TangentSpace (𝓡 (k + 1)) (ι x))

def transverseFrame (x : N) (w : Fin k → TangentSpace (𝓡 k) x) : Fin (k + 1) → TangentSpace (𝓡 (k + 1)) (ι x) :=
  Matrix.vecCons (ν x) (fun i => mfderiv (𝓡 k) (𝓡 (k + 1)) ι x (w i))

def transverseForm (x : N) : TangentSpace (𝓡 k) x [⋀^Fin k]→ₗ[ℝ] ℝ :=
(AlternatingMap.curryLeft (tangentBasis (n := k + 1) (ι x)).det (ν x)).compLinearMap
    (mfderiv (𝓡 k) (𝓡 (k + 1)) ι x).toLinearMap

lemma transverseForm_apply (x : N) (w : Fin k → TangentSpace (𝓡 k) x) :
    transverseForm ι ν x w = (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x w) := rfl

def transverseOrientationAt (x : N) (o : Orientation ℝ (TangentSpace (𝓡 (k + 1)) (ι x)) (Fin (k + 1))) :
    Orientation ℝ (TangentSpace (𝓡 k) x) (Fin k) :=
  if frameSign (tangentBasis (n := k + 1) (ι x)) o (transverseFrame ι ν x (tangentBasis (n := k) x)) = 1 then (tangentBasis (n := k) x).orientation
  else -(tangentBasis (n := k) x).orientation

theorem basisSign_transverseOrientationAt (x : N) (o : Orientation ℝ (TangentSpace (𝓡 (k + 1)) (ι x)) (Fin (k + 1)))
    (b : Module.Basis (Fin k) ℝ (TangentSpace (𝓡 k) x)) (hb : (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x b) ≠ 0) :
    basisSign b (transverseOrientationAt ι ν x o) = frameSign (tangentBasis (n := k + 1) (ι x)) o (transverseFrame ι ν x b) := by
  have hη : (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x b) =
      (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x (tangentBasis (n := k) x)) * (tangentBasis (n := k) x).det b := by
    rw [← transverseForm_apply, ← transverseForm_apply]
    have h := (transverseForm ι ν x).eq_smul_basis_det (tangentBasis (n := k) x)
    have h' := congrArg (fun (g : TangentSpace (𝓡 k) x [⋀^Fin k]→ₗ[ℝ] ℝ) => g b) h
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using h'
  have hA : (tangentBasis (n := k) x).det b ≠ 0 := ((tangentBasis (n := k) x).isUnit_det b).ne_zero
  have hη0 : (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x (tangentBasis (n := k) x)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hη; exact hb hη
  have hbs : basisSign b (tangentBasis (n := k) x).orientation = realSign ((tangentBasis (n := k) x).det b) := basisSign_orientation_eq_realSign_det (tangentBasis (n := k) x) b
  unfold transverseOrientationAt
  split_ifs with h1
  · rw [hbs, frameSign, hη, realSign_mul, ← mul_assoc]
    change _ = frameSign (tangentBasis (n := k + 1) (ι x)) o (transverseFrame ι ν x (tangentBasis (n := k) x)) * realSign ((tangentBasis (n := k) x).det b)
    rw [h1, one_mul]
  · have h2 : frameSign (tangentBasis (n := k + 1) (ι x)) o (transverseFrame ι ν x (tangentBasis (n := k) x)) = -1 := by
      unfold frameSign at h1 ⊢
      rcases basisSign_eq_one_or_neg_one (tangentBasis (n := k + 1) (ι x)) o with h3 | h3 <;>
        rcases realSign_eq_one_or_neg_one_of_ne_zero hη0 with h4 | h4 <;> simp only [h3, h4] at h1 ⊢ <;> omega
    rw [basisSign_neg, hbs, frameSign, hη, realSign_mul, ← mul_assoc]
    change _ = frameSign (tangentBasis (n := k + 1) (ι x)) o (transverseFrame ι ν x (tangentBasis (n := k) x)) * realSign ((tangentBasis (n := k) x).det b)
    rw [h2]; ring

end

section

variable {m : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma basisSign_map_symm (b : Module.Basis (Fin m) ℝ W) (g : V ≃ₗ[ℝ] W) (o : Orientation ℝ V (Fin m)) :
    basisSign b (Orientation.map (Fin m) g o) = basisSign (b.map g.symm) o := by
  unfold basisSign
  have key : b.orientation = Orientation.map (Fin m) g o ↔ (b.map g.symm).orientation = o := by
    rw [Module.Basis.orientation_map, ← Orientation.map_symm, Equiv.symm_apply_eq]
  by_cases h : b.orientation = Orientation.map (Fin m) g o
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]

lemma frameSign_map (B : Module.Basis (Fin m) ℝ V) (o : Orientation ℝ V (Fin m)) (g : V ≃ₗ[ℝ] W) (f : Fin m → V) :
    frameSign (B.map g) (Orientation.map (Fin m) g o) (g ∘ f) = frameSign B o f := by
  unfold frameSign
  rw [basisSign_map_symm, Module.Basis.det_map]
  have hB : (B.map g).map g.symm = B := DFunLike.ext _ _ fun i => by simp
  have hf : g.symm ∘ (g ∘ f) = f := funext fun i => g.symm_apply_apply (f i)
  rw [hB, hf]

lemma frameSign_eq_frameSign (B B' : Module.Basis (Fin m) ℝ V) (o : Orientation ℝ V (Fin m)) (f : Fin m → V) :
    frameSign B o f = frameSign B' o f := by
  have hdet : B.det f = B.det B' * B'.det f := by
    have h := congrArg (fun (g : V [⋀^Fin m]→ₗ[ℝ] ℝ) => g f) (B.det.eq_smul_basis_det B')
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using h
  unfold frameSign
  rcases B'.orientation_eq_or_eq_neg o with h | h
  · rw [h, basisSign_orientation_eq_realSign_det B' B, hdet, realSign_mul]
    unfold basisSign; rw [if_pos rfl]
    have hp : 0 < B'.det B * B.det B' := by rw [Module.Basis.det_mul_det, Module.Basis.det_self]; exact one_pos
    rcases mul_pos_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [realSign_of_pos h1, realSign_of_pos h2]; ring
    · rw [realSign_of_neg h1, realSign_of_neg h2]; ring
  · rw [h, basisSign_neg, basisSign_neg, basisSign_orientation_eq_realSign_det B' B, hdet, realSign_mul]
    unfold basisSign; rw [if_pos rfl]
    have hp : 0 < B'.det B * B.det B' := by rw [Module.Basis.det_mul_det, Module.Basis.det_self]; exact one_pos
    rcases mul_pos_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [realSign_of_pos h1, realSign_of_pos h2]; ring
    · rw [realSign_of_neg h1, realSign_of_neg h2]; ring

lemma eq_of_basisSign_eq (b : Module.Basis (Fin m) ℝ V) {o o' : Orientation ℝ V (Fin m)}
    (h : basisSign b o = basisSign b o') : o = o' := by
  unfold basisSign at h
  rcases b.orientation_eq_or_eq_neg o with h1 | h1 <;> rcases b.orientation_eq_or_eq_neg o' with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1, h2, if_pos rfl, if_neg (Module.Ray.ne_neg_self _)] at h; norm_num at h
  · exfalso
    rw [h1, h2, if_pos rfl, if_neg (Module.Ray.ne_neg_self _)] at h; norm_num at h
  · rw [h1, h2]

lemma det_ne_zero_iff_det_ne_zero (B B' : Module.Basis (Fin m) ℝ V) (f : Fin m → V) : B.det f ≠ 0 ↔ B'.det f ≠ 0 := by
  have hdet : ∀ (B B' : Module.Basis (Fin m) ℝ V), B.det f = B.det B' * B'.det f := fun B B' => by
    have h := congrArg (fun (g : V [⋀^Fin m]→ₗ[ℝ] ℝ) => g f) (B.det.eq_smul_basis_det B')
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using h
  constructor
  · intro h h0; exact h (by rw [hdet B B', h0, mul_zero])
  · intro h h0; exact h (by rw [hdet B' B, h0, mul_zero])

end

section

variable {k : ℕ} {N M : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]
  [IsManifold (𝓡 (k + 1)) ∞ M]
  (oM : ContinuousTangentOrientation (k + 1) M) (ι : N → M) (ν : (x : N) → TangentSpace (𝓡 (k + 1)) (ι x))

omit [IsManifold (𝓡 k) ∞ N] [IsManifold (𝓡 (k + 1)) ∞ M] in
lemma det_transverseFrame_ne_zero_of_tangentBasis {x : N}
    (h : (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x (tangentBasis (n := k) x)) ≠ 0)
    (b : Module.Basis (Fin k) ℝ (TangentSpace (𝓡 k) x)) :
    (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x b) ≠ 0 := by
  rw [← transverseForm_apply] at h ⊢
  have h1 := congrArg (fun (g : TangentSpace (𝓡 k) x [⋀^Fin k]→ₗ[ℝ] ℝ) => g b)
    ((transverseForm ι ν x).eq_smul_basis_det (tangentBasis (n := k) x))
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h1
  rw [h1]
  exact mul_ne_zero h ((tangentBasis (n := k) x).isUnit_det b).ne_zero

variable (hι : ContMDiff (𝓡 k) (𝓡 (k + 1)) 1 ι)
  (hν : Continuous (fun x => (⟨ι x, ν x⟩ : TangentBundle (𝓡 (k + 1)) M)))
  (htr : ∀ x, (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x (tangentBasis (n := k) x)) ≠ 0)

include hι hν htr

def ContinuousTangentOrientation.ofTransverseField : ContinuousTangentOrientation k N where
  toFun x := transverseOrientationAt ι ν x (oM.toFun (ι x))
  eventually_eq x := by
    have hxT : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hixS : ι x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).baseSet := FiberBundle.mem_baseSet_trivializationAt' (ι x)
    let eN : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    let eM : Module.Basis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
    let G : N → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) := fun y =>
      Matrix.vecCons ((trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousLinearMapAt ℝ (ι y) (ν y))
        (fun i => (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousLinearMapAt ℝ (ι y) (mfderiv (𝓡 k) (𝓡 (k + 1)) ι y ((trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).symmL ℝ y (eN i))))
    let O : Orientation ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fin (k + 1)) :=
      Orientation.map (Fin (k + 1)) ((trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousLinearEquivAt ℝ (ι x) hixS).toLinearEquiv (oM.toFun (ι x))
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).baseSet := (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).open_baseSet.mem_nhds hxT
    have h2 : ∀ᶠ y in 𝓝 x, ∃ hy : ι y ∈ (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).baseSet,
        Orientation.map (Fin (k + 1)) ((trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousLinearEquivAt ℝ (ι y) hy).toLinearEquiv (oM.toFun (ι y)) = O :=
      (hι.continuous.continuousAt (x := x)).eventually (oM.eventually_eq (ι x))
    have hbsS : ∀ z, z ∈ (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).baseSet ↔ z ∈ (chartAt (EuclideanSpace ℝ (Fin (k + 1))) (ι x)).source := fun z => by
      rw [TangentBundle.trivializationAt_baseSet]
    have hbsT : ∀ z, z ∈ (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).baseSet ↔ z ∈ (chartAt (EuclideanSpace ℝ (Fin k)) x).source := fun z => by
      rw [TangentBundle.trivializationAt_baseSet]
    have hGx : eM.det (G x) ≠ 0 := by
      have hG : G x = transverseFrame ι ν x eN := by
        have hc1 : ∀ v, (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousLinearMapAt ℝ (ι x) v = v := fun v => by
          rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source _ (ι x))]
          exact (tangentBundleCore (𝓡 (k + 1)) M).coordChange_self _ _ (mem_chart_source _ (ι x)) v
        have hc2 : ∀ v, (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).symmL ℝ x v = v := fun v => by
          rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source _ x)]
          exact (tangentBundleCore (𝓡 k) N).coordChange_self _ _ (mem_chart_source _ x) v
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [G, transverseFrame, Matrix.cons_val_zero, hc1]; try rfl
        · simp only [G, transverseFrame, Matrix.cons_val_succ, hc1, hc2]; try rfl
      rw [hG]
      exact (det_ne_zero_iff_det_ne_zero (tangentBasis (n := k + 1) (ι x)) eM _).1
        (det_transverseFrame_ne_zero_of_tangentBasis ι ν (htr x) eN)
    have hG0 : ContinuousAt (fun y => G y 0) x := by
      have hc : ContinuousAt (fun y => ((trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)) ⟨ι y, ν y⟩).2) x := by
        have hsrc : (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).source ∈ 𝓝 (⟨ι x, ν x⟩ : TangentBundle (𝓡 (k + 1)) M) :=
          (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).open_source.mem_nhds (by rw [(trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).mem_source]; exact hixS)
        have hc0 : ContinuousAt (fun y => (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x))
            (⟨ι y, ν y⟩ : TangentBundle (𝓡 (k + 1)) M)) x :=
          ContinuousAt.comp (f := fun y => (⟨ι y, ν y⟩ : TangentBundle (𝓡 (k + 1)) M))
            ((trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousOn.continuousAt
              hsrc) hν.continuousAt
        exact hc0.snd
      refine hc.congr ?_
      filter_upwards [h2] with y hy
      obtain ⟨hy', -⟩ := hy
      simp only [G, Matrix.cons_val_zero]
      rw [← Trivialization.coe_continuousLinearEquivAt_eq (trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)) hy']
      rfl
    have hGsucc : ∀ i : Fin k, ContinuousAt (fun y => G y i.succ) x := fun i => by
      have hc : ContinuousAt (fun y => inTangentCoordinates (𝓡 k) (𝓡 (k + 1)) id ι
          (fun y => mfderiv (𝓡 k) (𝓡 (k + 1)) ι y) x y (eN i)) x :=
        (ContMDiffAt.mfderiv_const (hι x) (le_of_eq (zero_add 1))).continuousAt.clm_apply continuousAt_const
      refine hc.congr ?_
      filter_upwards [h1, h2] with y hy h2y
      obtain ⟨hy', -⟩ := h2y
      simp only [G, Matrix.cons_val_succ]
      rw [inTangentCoordinates_eq (I := 𝓡 k) (I' := 𝓡 (k + 1)) id ι (fun y => mfderiv (𝓡 k) (𝓡 (k + 1)) ι y)
        (x₀ := x) (x := y) ((hbsT y).1 hy) ((hbsS (ι y)).1 hy'),
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core ((hbsS (ι y)).1 hy'),
        TangentBundle.symmL_trivializationAt_eq_core ((hbsT y).1 hy)]
      rfl
    have hGcont : ContinuousAt (fun y => eM.det (G y)) x := by
      have hmat : ContinuousAt (fun y => eM.toMatrix (G y)) x := by
        refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun j => ?_
        have hj : ContinuousAt (fun y => G y j) x := by
          refine Fin.cases ?_ (fun i => ?_) j
          · exact hG0
          · exact hGsucc i
        simp only [Module.Basis.toMatrix_apply, eM, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        exact (EuclideanSpace.proj a).continuous.continuousAt.comp hj
      simp only [Module.Basis.det_apply]
      exact (continuous_id.matrix_det.continuousAt).comp hmat
    have h3 : ∀ᶠ y in 𝓝 x, realSign (eM.det (G y)) = realSign (eM.det (G x)) := by
      rcases hGx.lt_or_gt with hlt | hgt
      · filter_upwards [hGcont.eventually (Iio_mem_nhds hlt)] with y hy
        rw [realSign_of_neg hy, realSign_of_neg hlt]
      · filter_upwards [hGcont.eventually (Ioi_mem_nhds hgt)] with y hy
        rw [realSign_of_pos hy, realSign_of_pos hgt]
    have h4 : ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).baseSet,
        basisSign (eN.map ((trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x).continuousLinearEquivAt ℝ y hy).toLinearEquiv.symm)
          (transverseOrientationAt ι ν y (oM.toFun (ι y))) = frameSign eM O (G y) := by
      filter_upwards [h1, h2] with y hy h2y
      obtain ⟨hy', hO⟩ := h2y
      refine ⟨hy, ?_⟩
      rw [basisSign_transverseOrientationAt ι ν y (oM.toFun (ι y)) _ (det_transverseFrame_ne_zero_of_tangentBasis ι ν (htr y) _),
        ← frameSign_map (tangentBasis (n := k + 1) (ι y)) (oM.toFun (ι y)) ((trivializationAt (EuclideanSpace ℝ (Fin (k + 1))) (TangentSpace (𝓡 (k + 1))) (ι x)).continuousLinearEquivAt ℝ (ι y) hy').toLinearEquiv,
        hO, frameSign_eq_frameSign _ eM]
      congr 1
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [transverseFrame, G, Trivialization.coe_linearMapAt_of_mem _ hy']
      · simp [transverseFrame, G, Trivialization.coe_linearMapAt_of_mem _ hy', eN, Trivialization.symmL_apply _ hy]
    filter_upwards [h1, h3, h4] with y hy h3y h4y
    obtain ⟨hy', h4y⟩ := h4y
    refine ⟨hy, eq_of_basisSign_eq eN ?_⟩
    rw [basisSign_map_symm, basisSign_map_symm, h4y, frameSign, h3y, ← frameSign]
    have h4x := h4.self_of_nhds
    obtain ⟨hx', h4x⟩ := h4x
    rw [← h4x]

@[simp] lemma ContinuousTangentOrientation.ofTransverseField_apply (x : N) :
    (ContinuousTangentOrientation.ofTransverseField oM ι ν hι hν htr).toFun x = transverseOrientationAt ι ν x (oM.toFun (ι x)) := rfl

theorem basisSign_ofTransverseField (x : N) (b : Module.Basis (Fin k) ℝ (TangentSpace (𝓡 k) x)) :
    basisSign b ((ContinuousTangentOrientation.ofTransverseField oM ι ν hι hν htr).toFun x) =
      frameSign (tangentBasis (n := k + 1) (ι x)) (oM.toFun (ι x)) (transverseFrame ι ν x b) :=
  basisSign_transverseOrientationAt ι ν x (oM.toFun (ι x)) b (det_transverseFrame_ne_zero_of_tangentBasis ι ν (htr x) b)

omit [IsManifold (𝓡 k) ∞ N] [IsManifold (𝓡 (k + 1)) ∞ M] hι hν htr in
lemma det_transverseFrame_neg (x : N) (w : Fin k → TangentSpace (𝓡 k) x) :
    (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι (fun y => -ν y) x w) =
      -(tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x w) := by
  rw [← transverseForm_apply, ← transverseForm_apply]
  simp only [transverseForm, map_neg, AlternatingMap.compLinearMap_apply, AlternatingMap.neg_apply]

omit [IsManifold (𝓡 k) ∞ N] [IsManifold (𝓡 (k + 1)) ∞ M] hι hν htr in
lemma transverseOrientationAt_neg_field (x : N) (o : Orientation ℝ (TangentSpace (𝓡 (k + 1)) (ι x)) (Fin (k + 1)))
    (h : (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x (tangentBasis (n := k) x)) ≠ 0) :
    transverseOrientationAt ι (fun y => -ν y) x o = -transverseOrientationAt ι ν x o := by
  unfold transverseOrientationAt frameSign
  rw [det_transverseFrame_neg, realSign_neg]
  rcases basisSign_eq_one_or_neg_one (tangentBasis (n := k + 1) (ι x)) o with h3 | h3 <;>
    rcases realSign_eq_one_or_neg_one_of_ne_zero h with h4 | h4 <;> simp only [h3, h4] <;> norm_num <;>
    exact (neg_neg ((tangentBasis (n := k) x).orientation)).symm

theorem ContinuousTangentOrientation.ofTransverseField_neg_field
    (hν' : Continuous (fun x => (⟨ι x, -ν x⟩ : TangentBundle (𝓡 (k + 1)) M)))
    (htr' : ∀ x, (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι (fun y => -ν y) x (tangentBasis (n := k) x)) ≠ 0) :
    ContinuousTangentOrientation.ofTransverseField oM ι (fun y => -ν y) hι hν' htr' =
      -ContinuousTangentOrientation.ofTransverseField oM ι ν hι hν htr :=
  ContinuousTangentOrientation.ext_of_apply_eq fun x => by
    rw [ContinuousTangentOrientation.neg_orientation_apply, ContinuousTangentOrientation.ofTransverseField_apply,
      ContinuousTangentOrientation.ofTransverseField_apply, transverseOrientationAt_neg_field ι ν x _ (htr x)]

end

section

variable {k : ℕ} {N M : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]
  (ι : N → M) (ν : (x : N) → TangentSpace (𝓡 (k + 1)) (ι x))

theorem det_transverseFrame_ne_zero_of_notMem_range (x : N)
    (hinj : Function.Injective (mfderiv (𝓡 k) (𝓡 (k + 1)) ι x))
    (hν : ν x ∉ (mfderiv (𝓡 k) (𝓡 (k + 1)) ι x).range) :
    (tangentBasis (n := k + 1) (ι x)).det (transverseFrame ι ν x (tangentBasis (n := k) x)) ≠ 0 := by
  set f := (mfderiv (𝓡 k) (𝓡 (k + 1)) ι x).toLinearMap with hf
  have htail : LinearIndependent ℝ (f ∘ tangentBasis (n := k) x) :=
    (tangentBasis (n := k) x).linearIndependent.map' f (LinearMap.ker_eq_bot.2 hinj)
  have hspan : Submodule.span ℝ (range (f ∘ tangentBasis (n := k) x)) = LinearMap.range f := by
    rw [range_comp, Submodule.span_image, (tangentBasis (n := k) x).span_eq, Submodule.map_top]
  have hli : LinearIndependent ℝ (transverseFrame ι ν x (tangentBasis (n := k) x)) := by
    change LinearIndependent ℝ (Fin.cons (ν x) (f ∘ tangentBasis (n := k) x))
    rw [linearIndependent_finCons]
    exact ⟨htail, by rw [hspan]; exact hν⟩
  have hcard : Fintype.card (Fin (k + 1)) = Module.finrank ℝ (TangentSpace (𝓡 (k + 1)) (ι x)) := by
    rw [Fintype.card_fin]; exact (finrank_euclideanSpace_fin).symm
  have hsp := hli.span_eq_top_of_card_eq_finrank' hcard
  exact (((tangentBasis (n := k + 1) (ι x)).is_basis_iff_det).1 ⟨hli, hsp⟩).ne_zero

end

section

variable (j : ℕ)

def sphereOutwardNormal (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) :
    TangentSpace (𝓡 (j + 1)) (u : EuclideanSpace ℝ (Fin (j + 1))) := (u : EuclideanSpace ℝ (Fin (j + 1)))

lemma continuous_sphereOutwardNormal :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 =>
      (⟨(u : EuclideanSpace ℝ (Fin (j + 1))), sphereOutwardNormal j u⟩ :
        TangentBundle (𝓡 (j + 1)) (EuclideanSpace ℝ (Fin (j + 1))))) := by
  have h : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 =>
      (⟨(u : EuclideanSpace ℝ (Fin (j + 1))), sphereOutwardNormal j u⟩ :
        TangentBundle (𝓡 (j + 1)) (EuclideanSpace ℝ (Fin (j + 1))))) =
      (tangentBundleModelSpaceHomeomorph (𝓡 (j + 1))).symm ∘
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 =>
          ((u : EuclideanSpace ℝ (Fin (j + 1))), (u : EuclideanSpace ℝ (Fin (j + 1)))) := by
    funext u; rfl
  rw [h]
  exact (tangentBundleModelSpaceHomeomorph (𝓡 (j + 1))).symm.continuous.comp
    (continuous_subtype_val.prodMk continuous_subtype_val)

lemma contMDiff_one_coe_sphere :
    ContMDiff (𝓡 j) (𝓡 (j + 1)) 1
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 → EuclideanSpace ℝ (Fin (j + 1))) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) := ⟨finrank_euclideanSpace_fin⟩
  (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (j + 1))) (n := j)).of_le le_top

lemma det_transverseFrame_sphereOutwardNormal_ne_zero (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) :
    (tangentBasis (n := j + 1) (u : EuclideanSpace ℝ (Fin (j + 1)))).det
      (transverseFrame Subtype.val (sphereOutwardNormal j) u (tangentBasis (n := j) u)) ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine det_transverseFrame_ne_zero_of_notMem_range Subtype.val (sphereOutwardNormal j) u
    (injective_mvfderiv_subtypeVal_sphere (E := EuclideanSpace ℝ (Fin (j + 1))) (n := j) u) ?_
  have hr := range_mvfderiv_subtypeVal (E := EuclideanSpace ℝ (Fin (j + 1))) (n := j) u
  intro hmem
  have hmem' : (u : EuclideanSpace ℝ (Fin (j + 1))) ∈ (ℝ ∙ (u : EuclideanSpace ℝ (Fin (j + 1))))ᗮ := by
    rw [← hr]; exact hmem
  have h0 := Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) hmem'
  have h1 : ‖(u : EuclideanSpace ℝ (Fin (j + 1)))‖ = 1 := by simp
  rw [real_inner_self_eq_norm_sq, h1] at h0
  norm_num at h0

def standardSphereOrientation : ContinuousTangentOrientation j (Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) :=
  ContinuousTangentOrientation.ofTransverseField (modelOrientation (j + 1)) Subtype.val (sphereOutwardNormal j)
    (contMDiff_one_coe_sphere j) (continuous_sphereOutwardNormal j) (det_transverseFrame_sphereOutwardNormal_ne_zero j)

theorem basisSign_standardSphereOrientation (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)
    (b : Module.Basis (Fin j) ℝ (TangentSpace (𝓡 j) u)) :
    basisSign b ((standardSphereOrientation j).toFun u) =
      frameSign (tangentBasis (n := j + 1) (u : EuclideanSpace ℝ (Fin (j + 1))))
        (modelTangentBasis (j + 1) (u : EuclideanSpace ℝ (Fin (j + 1)))).orientation
        (transverseFrame Subtype.val (sphereOutwardNormal j) u b) :=
  basisSign_ofTransverseField _ _ _ _ _ _ u b

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] (F : M → ℝ) (b : ℝ) [RegularValuePreimage.IsRegularValue n F b]
  (ξ : (x : M) → TangentSpace (𝓡 (n + 1)) x)
  (hξ : Continuous (fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡 (n + 1)) M)))
  (hpos : ∀ x, F x = b → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F x (ξ x) ≠ 0)
  (oW : ContinuousTangentOrientation (n + 1) M)

include hpos in
lemma det_transverseFrame_level_ne_zero (z : ↥(F ⁻¹' {b})) :
    (tangentBasis (n := n + 1) (z : M)).det
      (transverseFrame Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z) z (tangentBasis (n := n) z)) ≠ 0 := by
  refine det_transverseFrame_ne_zero_of_notMem_range Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z) z
    (RegularValuePreimage.mfderiv_subtype_val_injective z) ?_
  rw [RegularValuePreimage.range_mfderiv_subtype_val z, LinearMap.mem_ker]
  exact hpos z z.2

def levelOrientation : ContinuousTangentOrientation n ↥(F ⁻¹' {b}) :=
  ContinuousTangentOrientation.ofTransverseField oW Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z)
    ((RegularValuePreimage.contMDiff_levelSet_inclusion (n := n) (F := F) (b := b)).of_le (by exact_mod_cast le_top))
    (hξ.comp continuous_subtype_val)
    (det_transverseFrame_level_ne_zero F b ξ hpos)

theorem basisSign_levelOrientation (z : ↥(F ⁻¹' {b})) (bz : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) z)) :
    basisSign bz ((levelOrientation F b ξ hξ hpos oW).toFun z) =
      frameSign (tangentBasis (n := n + 1) (z : M)) (oW.toFun z)
        (transverseFrame Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z) z bz) :=
  basisSign_ofTransverseField _ _ _ _ _ _ z bz

theorem levelOrientation_neg_field
    (hξ' : Continuous (fun x => (⟨x, -ξ x⟩ : TangentBundle (𝓡 (n + 1)) M)))
    (hpos' : ∀ x, F x = b → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F x (-ξ x) ≠ 0) :
    levelOrientation F b (fun x => -ξ x) hξ' hpos' oW = -levelOrientation F b ξ hξ hpos oW :=
  ContinuousTangentOrientation.ofTransverseField_neg_field _ _ _ _ _ _ _ _

end

section

theorem basisSign_standardSphereOrientation_zero (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (b : Module.Basis (Fin 0) ℝ (TangentSpace (𝓡 0) u)) :
    basisSign b ((standardSphereOrientation 0).toFun u) = realSign ((u : EuclideanSpace ℝ (Fin 1)) 0) := by
  rw [basisSign_standardSphereOrientation,
    frameSign_eq_frameSign _ (modelTangentBasis 1 (u : EuclideanSpace ℝ (Fin 1))), frameSign]
  unfold basisSign
  rw [if_pos rfl, one_mul, Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
  simp [modelTangentBasis, transverseFrame, sphereOutwardNormal, EuclideanSpace.basisFun_toBasis]
  change realSign (((PiLp.basisFun 2 ℝ (Fin 1)).repr (u : EuclideanSpace ℝ (Fin 1))) 0) = _
  rw [PiLp.basisFun_repr]

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

def _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.gradientLevelOrientation (S : GradientSlabData (𝓡 (n + 1)) M)
    (oW : ContinuousTangentOrientation (n + 1) M) (b : ℝ) [RegularValuePreimage.IsRegularValue n S.heightFunction b] :
    ContinuousTangentOrientation n ↥(S.heightFunction ⁻¹' {b}) :=
  ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.levelOrientation S.heightFunction b S.vectorField S.contMDiff_vectorField.continuous
    (fun x hx h0 => by
      have hreg : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) S.heightFunction x ≠ 0 := RegularValuePreimage.IsRegularValue.mfderiv_ne_zero x hx
      have hpos := S.isGradientLike.directionalDeriv_pos x hreg
      exact (ne_of_gt hpos) h0)
    oW

variable {S : GradientSlabData (𝓡 (n + 1)) M} {p : M} {lam : ℕ}

def _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.AdaptedChart.coordinateFrame (Ψ : S.AdaptedChart p lam) :
    Fin (n + 1) → TangentSpace (𝓡 (n + 1)) p := fun i =>
  (Ψ.isInvertible_mfderiv_chart Ψ.mem_source).choose.symm
    (Pi.single (Fin.cast finrank_euclideanSpace_fin.symm i) 1)

def _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.AdaptedChart.orientationSign (Ψ : S.AdaptedChart p lam)
    (oW : ContinuousTangentOrientation (n + 1) M) : ℤˣ :=
  if frameSign (tangentBasis (n := n + 1) p) (oW.toFun p) Ψ.coordinateFrame = 1 then 1 else -1

lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.AdaptedChart.det_coordinateFrame_ne_zero (Ψ : S.AdaptedChart p lam) :
    (tangentBasis (n := n + 1) p).det Ψ.coordinateFrame ≠ 0 := by
  set L := (Ψ.isInvertible_mfderiv_chart Ψ.mem_source).choose with hL
  let e : Module.Basis (Fin (n + 1)) ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
    (Pi.basisFun ℝ _).reindex (finCongr finrank_euclideanSpace_fin)
  have hframe : Ψ.coordinateFrame = ⇑(e.map L.symm.toLinearEquiv) := by
    funext i
    simp [GradientSlabData.AdaptedChart.coordinateFrame, e, Module.Basis.map_apply, Module.Basis.reindex_apply, Pi.basisFun_apply, ← hL]
    rfl
  rw [hframe]
  exact ((tangentBasis (n := n + 1) p).isUnit_det (e.map L.symm.toLinearEquiv)).ne_zero

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.AdaptedChart.orientationSign_eq_frameSign (Ψ : S.AdaptedChart p lam)
    (oW : ContinuousTangentOrientation (n + 1) M) :
    (Ψ.orientationSign oW : ℤ) = frameSign (tangentBasis (n := n + 1) p) (oW.toFun p) Ψ.coordinateFrame := by
  unfold GradientSlabData.AdaptedChart.orientationSign frameSign
  rcases basisSign_eq_one_or_neg_one (tangentBasis (n := n + 1) p) (oW.toFun p) with h3 | h3 <;>
    rcases realSign_eq_one_or_neg_one_of_ne_zero Ψ.det_coordinateFrame_ne_zero with h4 | h4 <;> simp [h3, h4]

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
