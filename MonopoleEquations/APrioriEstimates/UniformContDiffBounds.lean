import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.UniformFrameBounds

section
variable {ι E F W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W'']

theorem uniformContDiffBound_const {l : Filter ι} {V : ι → Set E} (k : ℕ) (c : W) (hV : ∀ᶠ n in l, IsOpen (V n)) :
    UniformContDiffBound l V k (fun _ _ => c) := by
  refine ⟨‖c‖, ?_⟩
  filter_upwards [hV] with n hn
  refine ⟨hn, contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem eventually_isOpen_of_uniformContDiffBound {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} (h : UniformContDiffBound l V k f) :
    ∀ᶠ n in l, IsOpen (V n) := by
  obtain ⟨C, hC⟩ := h; filter_upwards [hC] with n hn using hn.1

variable [Fact UniformContDiffBoundClosure]

theorem uniformContDiffBound_congr {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f)
    (h : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) : UniformContDiffBound l V k g :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).1 k f g hf h

theorem uniformContDiffBound_mono {l : Filter ι} {V : ι → Set E} {k k' : ℕ} {f : ι → E → W} (hf : UniformContDiffBound l V k f)
    (h : k' ≤ k) : UniformContDiffBound l V k' f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.1 k k' V f hf h
    (by filter_upwards [eventually_isOpen_of_uniformContDiffBound hf] with n hn using ⟨hn, subset_rfl⟩)

theorem uniformContDiffBound_add {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f)
    (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x + g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.1 k f g hf hg

theorem uniformContDiffBound_continuousLinearMap {l : Filter ι} {V : ι → Set E} {k : ℕ} (L : W →L[ℝ] W') {f : ι → E → W}
    (hf : UniformContDiffBound l V k f) : UniformContDiffBound l V k (fun n x => L (f n x)) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W' W l V).2.2.2.1 k L f hf

theorem uniformContDiffBound_bilinear {l : Filter ι} {V : ι → Set E} {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → E → W}
    {g : ι → E → W'} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => B (f n x) (g n x)) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W' W'' l V).2.2.2.2.1 k B f g hf hg

theorem uniformContDiffBound_succ_iff {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} :
    UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.1 k f

theorem uniformContDiffBound_sum {l : Filter ι} {V : ι → Set E} {k : ℕ} {κ : Type} (S : Finset κ) {f : κ → ι → E → W}
    (hV : ∀ᶠ n in l, IsOpen (V n)) (h : ∀ a ∈ S, UniformContDiffBound l V k (f a)) :
    UniformContDiffBound l V k (fun n x => ∑ a ∈ S, f a n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.2.1 k κ S f hV h

theorem uniformContDiffBound_pi_iff {l : Filter ι} {V : ι → Set E} {k : ℕ} {κ : Type} [Fintype κ]
    {f : ι → E → PiLp 2 fun _ : κ => W} (hV : ∀ᶠ n in l, IsOpen (V n)) :
    (∀ a, UniformContDiffBound l V k fun n x => f n x a) ↔ UniformContDiffBound l V k f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.2.2 k κ f hV

theorem uniformContDiffBound_smul {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → ℝ} {g : ι → E → W}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x • g n x) :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem uniformContDiffBound_sub {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f)
    (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x - g n x) := by
  have := uniformContDiffBound_add hf (uniformContDiffBound_continuousLinearMap (-ContinuousLinearMap.id ℝ W) hg)
  simpa [sub_eq_add_neg] using this

theorem uniformContDiffBound_mul {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → ℝ}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x * g n x) :=
  uniformContDiffBound_smul hf hg

theorem uniformContDiffBound_fderiv_apply {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} {v : ι → E → E}
    (hf : UniformContDiffBound l V (k + 1) f) (hv : UniformContDiffBound l V k v) : UniformContDiffBound l V k (fun n x => fderiv ℝ (f n) x (v n x)) :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] W)) (uniformContDiffBound_succ_iff.1 hf).2 hv

end
end MonopoleEquations.UniformFrameBounds
namespace MonopoleEquations.UniformFrameBounds

section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame}

theorem uniformContDiffBound_of_frameBoundedOn {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) : UniformContDiffBound l U k e :=
  ⟨K, by filter_upwards [hS, hB] with n hs hb using
    ⟨hs.isOpen, hs.contDiffOn, fun j hj y hy => (hb y hy).2 j hj⟩⟩

theorem eventually_isOpen_of_isSmoothOn (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n)) :
    ∀ᶠ n in l, IsOpen (U n) := by
  filter_upwards [hS] with n hs using hs.isOpen

variable [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem uniformContDiffBound_coframe {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) : UniformContDiffBound l U k (fun n => (e n).coframe) := by
  have he : UniformContDiffBound l U k e := uniformContDiffBound_of_frameBoundedOn hS hB
  let S : Set ((RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace)) :=
    {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ K ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_fst.norm continuous_const).inter
        ((isClosed_le continuous_snd.norm continuous_const).inter
        ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace))) (r := K)).subset
        fun p hp => ?_
      simp only [mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have hKO : Prod.fst '' S ⊆ range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨ContinuousLinearEquiv.equivOfInverse' p.1 p.2 hp.2.2.1 hp.2.2.2, rfl⟩
  have hsm : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (RealFourSpace →L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)
      (range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) := by
    rintro _ ⟨M, rfl⟩
    exact (contDiffAt_map_inverse M).contDiffWithinAt
  have hmaps : ∀ᶠ n in l, MapsTo (e n) (U n) (Prod.fst '' S) := by
    filter_upwards [hS, hB] with n hs hb x hx
    obtain ⟨M, hM⟩ := hs.isInvertible x hx
    have h0 := (hb x hx).2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    refine ⟨(e n x, (e n).coframe x), ⟨h0, (hb x hx).1, ?_, ?_⟩, rfl⟩ <;>
      · simp only [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]
        ext v; simp
  exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) l U k e).2.1 _ _ _
    ContinuousLinearEquiv.isOpen (hSc.image continuous_fst) hKO hsm he hmaps

theorem uniformContDiffBound_basisVector {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) k K) (i : Fin 4) : UniformContDiffBound l U k (fun n => (e n).basisVector i) :=
  uniformContDiffBound_continuousLinearMap (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) (uniformContDiffBound_of_frameBoundedOn hS hB)

theorem uniformContDiffBound_structureCoeff {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) (i j m : Fin 4) :
    UniformContDiffBound l U k (fun n => (e n).structureCoeff i j m) := by
  have hv := uniformContDiffBound_basisVector hS hB
  have hco : UniformContDiffBound l U k (fun n => (e n).coframe) := uniformContDiffBound_mono (uniformContDiffBound_coframe hS hB) (Nat.le_succ k)
  have hbr := uniformContDiffBound_sub (uniformContDiffBound_fderiv_apply (hv j) (uniformContDiffBound_mono (hv i) (Nat.le_succ k)))
    (uniformContDiffBound_fderiv_apply (hv i) (uniformContDiffBound_mono (hv j) (Nat.le_succ k)))
  have := uniformContDiffBound_continuousLinearMap (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ)
    (uniformContDiffBound_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) hco hbr)
  exact this

end
end MonopoleEquations.UniformFrameBounds

namespace MonopoleEquations.UniformFrameBounds
section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame}
variable [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

def imIContinuousLinearMap : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun q => q.imI, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }

theorem uniformContDiffBound_connectionCoeff {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) (i j m : Fin 4) :
    UniformContDiffBound l U k (fun n => (e n).connectionCoeff i j m) := by
  have h := uniformContDiffBound_continuousLinearMap ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (uniformContDiffBound_sub (uniformContDiffBound_sub (uniformContDiffBound_structureCoeff hS hB i j m) (uniformContDiffBound_structureCoeff hS hB i m j)) (uniformContDiffBound_structureCoeff hS hB j m i))
  refine uniformContDiffBound_congr h (Eventually.of_forall fun n x _ => ?_)
  simp [Frame.connectionCoeff]; ring

theorem uniformContDiffBound_selfDualConnectionForm {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) (i : Fin 4) :
    UniformContDiffBound l U k (fun n x => (e n).selfDualConnectionForm x i) := by
  have hU := eventually_isOpen_of_isSmoothOn hS
  have h := uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hU fun j _ =>
    uniformContDiffBound_sum (Finset.univ : Finset (Fin 4)) hU fun m _ =>
      uniformContDiffBound_smul (uniformContDiffBound_mul (uniformContDiffBound_connectionCoeff hS hB i j m) (uniformContDiffBound_const k (1 / 4 : ℝ) hU))
        (uniformContDiffBound_const k (quaternionBasis m * star (quaternionBasis j)) hU)
  refine uniformContDiffBound_congr h (Eventually.of_forall fun n x _ => ?_)
  simp [Frame.selfDualConnectionForm, div_eq_mul_inv]

theorem uniformContDiffBound_connectionFormICoeff {k : ℕ} {K : ℝ} (hS : ∀ᶠ n in l, (e n).IsSmoothOn (U n))
    (hB : ∀ᶠ n in l, FrameBoundedOn (e n) (U n) (k + 1) K) :
    UniformContDiffBound l U k (fun n => (e n).connectionFormICoeff) :=
  (uniformContDiffBound_pi_iff (eventually_isOpen_of_isSmoothOn hS)).1 fun i =>
    uniformContDiffBound_congr (uniformContDiffBound_continuousLinearMap imIContinuousLinearMap (uniformContDiffBound_selfDualConnectionForm hS hB i)) (Eventually.of_forall fun n x _ => rfl)
end
end MonopoleEquations.UniformFrameBounds

namespace MonopoleEquations.UniformFrameBounds
open Metric Filter Set

theorem exists_norm_connectionFormICoeff_zero_le [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (C : ℝ) : ∃ S : ℝ, ∀ e : Frame,
    e.IsSmoothOn (ball (0 : RealFourSpace) 1) → FrameBoundedOn e (ball 0 1) 1 C → ‖e.connectionFormICoeff 0‖ ≤ S := by
  let ι := {e : Frame // e.IsSmoothOn (ball (0 : RealFourSpace) 1) ∧ FrameBoundedOn e (ball 0 1) 1 C}
  have h : UniformContDiffBound (⊤ : Filter ι) (fun _ => ball (0 : RealFourSpace) 1) 0 (fun n => (n.1 : Frame).connectionFormICoeff) :=
    uniformContDiffBound_connectionFormICoeff (l := ⊤) (U := fun _ => ball (0 : RealFourSpace) 1) (e := fun n : ι => n.1) (k := 0) (K := C)
      (Eventually.of_forall fun n => n.2.1) (Eventually.of_forall fun n => n.2.2)
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun e he hb => ?_⟩
  have := (Filter.eventually_top.1 hS) ⟨e, he, hb⟩
  have h0 := this.2.2 0 le_rfl 0 (mem_ball_self one_pos)
  simpa [norm_iteratedFDeriv_zero] using h0

end MonopoleEquations.UniformFrameBounds
