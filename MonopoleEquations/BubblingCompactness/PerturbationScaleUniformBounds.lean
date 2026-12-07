import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.WeightBilinearProductRule
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationScaleBounds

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

theorem uniformContDiffBound_neg {k : ℕ} {f : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) : UniformContDiffBound ⊤ V k fun n x => -f n x :=
  uniformContDiffBound_clm_apply hU (-ContinuousLinearMap.id ℝ W) hf

theorem uniformContDiffBound_sub {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) (hg : UniformContDiffBound ⊤ V k g) :
    UniformContDiffBound ⊤ V k fun n x => f n x - g n x :=
  uniformContDiffBound_congr hU (uniformContDiffBound_add hU hf (uniformContDiffBound_neg hU hg)) fun _ _ _ => sub_eq_add_neg _ _

theorem uniformContDiffBound_smul_const {k : ℕ} (q : W) {f : ι → E → ℝ} (hf : UniformContDiffBound ⊤ V k f) :
    UniformContDiffBound ⊤ V k fun n x => f n x • q :=
  uniformContDiffBound_clm_apply hU ((ContinuousLinearMap.id ℝ ℝ).smulRight q) hf

theorem uniformContDiffBound_const_smul {k : ℕ} (a : ℝ) {f : ι → E → W} (hf : UniformContDiffBound ⊤ V k f) :
    UniformContDiffBound ⊤ V k fun n x => a • f n x :=
  uniformContDiffBound_clm_apply hU (a • ContinuousLinearMap.id ℝ W) hf

end

theorem exists_norm_le_of_uniformContDiffBound_zero {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {V : ι → Set E} {f : ι → E → W} (hf : UniformContDiffBound ⊤ V 0 f) :
    ∃ C, ∀ n, ∀ x ∈ V n, ‖f n x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun n x hx => ?_⟩
  have := (Filter.eventually_top.1 hC n).2.2 0 le_rfl x hx
  simpa [norm_iteratedFDeriv_zero] using this

section
variable {ι : Type} {V : ι → Set RealFourSpace} {e : ι → Frame}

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

variable (hU : UniformContDiffBoundClosure)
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

theorem uniformContDiffBound_structureCoeff (hs : ∀ n, (e n).IsSmoothOn (V n)) {K : ℝ} (hK : ∀ n, ∀ x ∈ V n, ‖(e n).coframe x‖ ≤ K)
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
  simp [Frame.structureCoeff, VectorField.lieBracket]
  rfl

theorem uniformContDiffBound_antiSelfDualConnectionForm (hs : ∀ n, (e n).IsSmoothOn (V n)) {K : ℝ} (hK : ∀ n, ∀ x ∈ V n, ‖(e n).coframe x‖ ≤ K)
    {d : ℕ} (he : UniformContDiffBound ⊤ V (d + 1) e) (i : Fin 4) : UniformContDiffBound ⊤ V d fun n x => (e n).antiSelfDualConnectionForm x i := by
  have hV : ∀ n, IsOpen (V n) := fun n => (hs n).isOpen
  have hl : ∀ j k : Fin 4, UniformContDiffBound ⊤ V d fun n x => (e n).connectionCoeff i j k x / 4 := by
    intro j k
    refine uniformContDiffBound_congr hU (uniformContDiffBound_const_smul hU (1 / 8 : ℝ) (uniformContDiffBound_sub hU (uniformContDiffBound_sub hU (uniformContDiffBound_structureCoeff hU hs hK he i j k)
      (uniformContDiffBound_structureCoeff hU hs hK he i k j)) (uniformContDiffBound_structureCoeff hU hs hK he j k i))) fun n x _ => ?_
    simp only [Frame.connectionCoeff, smul_eq_mul]; ring
  have h := uniformContDiffBound_neg hU (uniformContDiffBound_sum hU Finset.univ _ hV fun j _ => uniformContDiffBound_sum hU Finset.univ _ hV fun k _ =>
    uniformContDiffBound_smul_const hU (star (quaternionBasis j) * quaternionBasis k) (hl j k))
  exact uniformContDiffBound_congr hU h fun n x _ => rfl

theorem uniformContDiffBound_iteratedCovariantDerivAlong {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (I : List (Fin 4)) :
    ∀ (m : ℕ) (u : ι → RealFourSpace → W), UniformContDiffBound ⊤ V (m + I.length) e → UniformContDiffBound ⊤ V (m + I.length) u →
    UniformContDiffBound ⊤ V m fun n => iteratedCovariantDerivAlong (e n) 0 I (u n) := by
  induction I with
  | nil => intro m u _ hu; simpa [iteratedCovariantDerivAlong] using hu
  | cons i I ih =>
    intro m u he hu
    have hI : m + 1 + I.length = m + (i :: I).length := by simp; omega
    have h1 := ih (m + 1) u (hI ▸ he) (hI ▸ hu)
    have hd := ((uniformContDiffBound_succ_iff hU).1 h1).2
    have he' : UniformContDiffBound ⊤ V m e := uniformContDiffBound_mono hU he (by simp)
    have h := uniformContDiffBound_clm_apply hU (ContinuousLinearMap.apply ℝ W (EuclideanSpace.single i 1))
      (uniformContDiffBound_bilinear hU (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace W) hd he')
    refine uniformContDiffBound_congr hU h fun n x _ => ?_
    simp [iteratedCovariantDerivAlong, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector]

end

theorem exists_uniform_bound_of_fintype {α : Type} [Fintype α] (P : α → ℝ → Prop)
    (hm : ∀ a c c', P a c → c ≤ c' → P a c') (h : ∀ a, ∃ c, P a c) : ∃ C, ∀ a, P a C := by
  choose c hc using h
  refine ⟨∑ a, |c a|, fun a => hm a _ _ (hc a) ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |c a|)
    (fun b _ => abs_nonneg _) (Finset.mem_univ a))

theorem exists_uniform_bound_of_length_le (N : ℕ) (P : List (Fin 4) → ℝ → Prop) (hm : ∀ a c c', P a c → c ≤ c' → P a c')
    (h : ∀ I : List (Fin 4), I.length ≤ N → ∃ c, P I c) :
    ∃ C, ∀ I : List (Fin 4), I.length ≤ N → P I C := by
  obtain ⟨C, hC⟩ := exists_uniform_bound_of_fintype (α := Σ l : Fin (N + 1), (Fin l → Fin 4))
    (fun a c => P (List.ofFn a.2) c) (fun a => hm _) (fun a => h _ (by simp; omega))
  refine ⟨C, fun I hI => ?_⟩
  have := hC ⟨⟨I.length, by omega⟩, I.get⟩
  simpa [List.ofFn_get] using this

theorem exists_bound_iteratedCovariantDeriv_frameData (hU : UniformContDiffBoundClosure) (d : ℕ) (K : ℝ) : ∃ C, ∀ (e : Frame) (U : Set RealFourSpace), e.IsSmoothOn U →
    FrameBoundedOn e U (d + 1) K → ∀ x ∈ U, ∀ I : List (Fin 4), I.length ≤ d →
    (∀ i j m, ‖iteratedCovariantDerivAlong e (0 : Connection ℝ) I (e.structureCoeff i j m) x‖ ≤ C) ∧
    ∀ j, ‖iteratedCovariantDerivAlong e (0 : Connection ℍ) I (fun y => e.antiSelfDualConnectionForm y j) x‖ ≤ C := by
  let ι := {p : Frame × Set RealFourSpace // p.1.IsSmoothOn p.2 ∧ FrameBoundedOn p.1 p.2 (d + 1) K}
  let V : ι → Set RealFourSpace := fun n => n.1.2
  let ef : ι → Frame := fun n => n.1.1
  have hs : ∀ n, (ef n).IsSmoothOn (V n) := fun n => n.2.1
  have hK : ∀ n, ∀ x ∈ V n, ‖(ef n).coframe x‖ ≤ K := fun n x hx => (n.2.2 x hx).1
  have he : UniformContDiffBound ⊤ V (d + 1) ef := ⟨K, Filter.Eventually.of_forall fun n =>
    ⟨n.2.1.isOpen, n.2.1.contDiffOn, fun j hj y hy => (n.2.2 y hy).2 j hj⟩⟩
  obtain ⟨C, hC⟩ := exists_uniform_bound_of_length_le d (fun I c => ∀ n, ∀ x ∈ V n,
      (∀ i j m, ‖iteratedCovariantDerivAlong (ef n) (0 : Connection ℝ) I ((ef n).structureCoeff i j m) x‖ ≤ c) ∧
      ∀ j, ‖iteratedCovariantDerivAlong (ef n) (0 : Connection ℍ) I (fun y => (ef n).antiSelfDualConnectionForm y j) x‖ ≤ c)
    (fun I c c' h hc n x hx => ⟨fun i j m => ((h n x hx).1 i j m).trans hc,
      fun j => ((h n x hx).2 j).trans hc⟩) (by
    intro I hI
    have he' : UniformContDiffBound ⊤ V (0 + I.length) ef := uniformContDiffBound_mono hU he (by omega)
    obtain ⟨C1, hC1⟩ := exists_uniform_bound_of_fintype (α := Fin 4 × Fin 4 × Fin 4)
      (fun a c => ∀ n, ∀ x ∈ V n, ‖iteratedCovariantDerivAlong (ef n) (0 : Connection ℝ) I ((ef n).structureCoeff a.1 a.2.1 a.2.2) x‖ ≤ c)
      (fun a c c' h hc n x hx => (h n x hx).trans hc) (fun a => exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_iteratedCovariantDerivAlong hU I 0 _ he'
        (uniformContDiffBound_mono hU (uniformContDiffBound_structureCoeff hU hs hK he a.1 a.2.1 a.2.2) (by omega))))
    obtain ⟨C2, hC2⟩ := exists_uniform_bound_of_fintype (α := Fin 4)
      (fun a c => ∀ n, ∀ x ∈ V n, ‖iteratedCovariantDerivAlong (ef n) (0 : Connection ℍ) I (fun y => (ef n).antiSelfDualConnectionForm y a) x‖ ≤ c)
      (fun a c c' h hc n x hx => (h n x hx).trans hc) (fun a => exists_norm_le_of_uniformContDiffBound_zero (uniformContDiffBound_iteratedCovariantDerivAlong hU I 0 _ he'
        (uniformContDiffBound_mono hU (uniformContDiffBound_antiSelfDualConnectionForm hU hs hK he a) (by omega))))
    exact ⟨max C1 C2, fun n x hx => ⟨fun i j m => (hC1 (i, j, m) n x hx).trans (le_max_left _ _),
      fun j => (hC2 j n x hx).trans (le_max_right _ _)⟩⟩)
  exact ⟨C, fun e U hsU hb x hx I hI => hC I hI ⟨(e, U), hsU, hb⟩ x hx⟩

theorem contDiffOn_antiSelfDualConnectionForm (hU : UniformContDiffBoundClosure) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {K : ℝ}
    (hb : FrameBoundedOn e U 1 K) (j : Fin 4) : ContDiffOn ℝ ∞ (fun y => e.antiSelfDualConnectionForm y j) U := by
  have hUB : UniformContDiffBound ⊤ (fun _ : Unit => U) (0 + 1) fun _ => e := ⟨K, Filter.Eventually.of_forall fun _ =>
    ⟨he.isOpen, he.contDiffOn, fun j hj y hy => (hb y hy).2 j hj⟩⟩
  obtain ⟨_, h⟩ := uniformContDiffBound_antiSelfDualConnectionForm hU (V := fun _ : Unit => U) (e := fun _ => e) (fun _ => he)
    (fun _ y hy => (hb y hy).1) hUB j
  exact (Filter.eventually_top.1 h ()).2.1

end PerturbationScaleBounds
end MonopoleEquations
