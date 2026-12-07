import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformContDiffBoundCalculus

section
variable {ι : Type} {l : Filter ι} {V : ι → Set RealFourSpace} {W W' W'' : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [Fact UniformContDiffBoundClosure]

theorem uniformContDiffBound_congr {k : ℕ} {f g : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f)
    (he : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) : UniformContDiffBound l V k g :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).1 k f g h he

theorem uniformContDiffBound_mono {k k' : ℕ} {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f) (hk : k' ≤ k)
    (ho : ∀ᶠ n in l, IsOpen (V n)) : UniformContDiffBound l V k' f :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.1 k k' V f h hk
    (ho.mono fun _ hn => ⟨hn, subset_rfl⟩)

theorem uniformContDiffBound_add {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => f n x + g n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.1 k f g hf hg

theorem uniformContDiffBound_clm_comp {k : ℕ} (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k fun n x => L (f n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W' l V).2.2.2.1 k L f h

theorem uniformContDiffBound_bilinear {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => B (f n x) (g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' l V).2.2.2.2.1 k B f g hf hg

theorem uniformContDiffBound_succ_iff {k : ℕ} {f : ι → RealFourSpace → W} :
    UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.1 k f

theorem uniformContDiffBound_finset_sum {k : ℕ} {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W}
    (ho : ∀ᶠ n in l, IsOpen (V n)) (h : ∀ a ∈ S, UniformContDiffBound l V k (f a)) :
    UniformContDiffBound l V k fun n x => ∑ a ∈ S, f a n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.2.1 k κ S f ho h

theorem uniformContDiffBound_piLp {k : ℕ} {κ : Type} [Fintype κ] {f : ι → RealFourSpace → PiLp 2 fun _ : κ => W}
    (ho : ∀ᶠ n in l, IsOpen (V n)) (h : ∀ a, UniformContDiffBound l V k fun n x => f n x a) : UniformContDiffBound l V k f :=
  (((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.2.2 k κ f ho).1 h

theorem uniformContDiffBound_sub {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => f n x - g n x := by
  have h := uniformContDiffBound_add hf (uniformContDiffBound_clm_comp (-ContinuousLinearMap.id ℝ W) hg)
  simpa [sub_eq_add_neg] using h
end

variable {r s : ℕ}

theorem norm_le_one_of_mem_unitary {a : GaugeAmbientAlgebra r s} (h : a ∈ unitary (GaugeAmbientAlgebra r s)) : ‖a‖ ≤ 1 := by
  have h1 : star a * a = 1 := (Unitary.mem_iff.1 h).1
  have hq : ∀ i, ‖a.1 i‖ ≤ 1 := fun i => by
    have h2 : star (a.1 i) * a.1 i = 1 := congrFun (congrArg Prod.fst h1) i
    have h3 := congrArg norm h2
    rw [norm_mul, norm_star, norm_one] at h3
    nlinarith [norm_nonneg (a.1 i)]
  have hc : ∀ i, ‖a.2 i‖ ≤ 1 := fun i => by
    have h2 : star (a.2 i) * a.2 i = 1 := congrFun (congrArg Prod.snd h1) i
    have h3 := congrArg norm h2
    rw [norm_mul, norm_star, norm_one] at h3
    nlinarith [norm_nonneg (a.2 i)]
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 hq)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 hc)

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

@[simp] theorem starCLM_apply (a : GaugeAmbientAlgebra r s) : starCLM r s a = star a := rfl

theorem uniformContDiffBound_zero_of_isSmoothUnitaryOn {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (ho : ∀ᶠ n in l, IsOpen (U n)) (hg : ∀ᶠ n in l, IsSmoothUnitaryOn (g n) (U n)) : UniformContDiffBound l U 0 g := by
  refine ⟨1, (ho.and hg).mono fun n hn => ⟨hn.1, hn.2.contDiffOn, fun j hj y hy => ?_⟩⟩
  obtain rfl : j = 0 := by omega
  simpa using norm_le_one_of_mem_unitary (hn.2.mem_unitary y hy)

def frameDerivCoeff (r s : ℕ) (i : Fin 4) : GaugeAmbientAlgebra r s →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s) :=
  (ContinuousLinearMap.smulRightL ℝ RealFourSpace (GaugeAmbientAlgebra r s)).flip.bilinearComp
    (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ (piLpProj ℝ i))

theorem frameDerivCoeff_apply (i : Fin 4) (a : GaugeAmbientAlgebra r s) (L : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) :
    frameDerivCoeff r s i a L v = (L v i) • a := by
  simp [frameDerivCoeff]

theorem fderiv_eq_sum_frameDerivCoeff (e : Frame) (f : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) (hx : (e x).IsInvertible) :
    fderiv ℝ f x = ∑ i, frameDerivCoeff r s i (e.directionalDeriv i f x) (e.coframe x) := by
  ext1 v
  have hv : v = ∑ i, (e.coframe x v i) • e.basisVector i x := by
    have hw : e.coframe x v = ∑ i, (e.coframe x v i) • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc v = e x (e.coframe x v) := (hx.self_apply_inverse v).symm
      _ = _ := by
        conv_lhs => rw [hw]
        simp [Frame.basisVector]
  simp only [_root_.sum_apply, frameDerivCoeff_apply, Frame.directionalDeriv]
  conv_lhs => rw [hv]
  simp

section
variable [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact CurvatureGaugeCovariant]
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame}

theorem uniformContDiffBound_basisVector {k : ℕ} (i : Fin 4) (he : UniformContDiffBound l U k e) : UniformContDiffBound l U k fun n x => (e n).basisVector i x :=
  uniformContDiffBound_clm_comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) he

theorem uniformContDiffBound_directionalDeriv {k : ℕ} (i : Fin 4) {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} (he : UniformContDiffBound l U k e)
    (hg : UniformContDiffBound l U k fun n => fderiv ℝ (g n)) : UniformContDiffBound l U k fun n => (e n).directionalDeriv i (g n) :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s)) hg (uniformContDiffBound_basisVector i he)

theorem uniformContDiffBound_toGaugeAlgebra {k : ℕ} (i : Fin 4) {A : ι → GaugePotential r s} (hA : UniformContDiffBound l U k A) :
    UniformContDiffBound l U k fun n x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (A n x i) :=
  uniformContDiffBound_clm_comp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i) hA

theorem uniformContDiffBound_mul {k : ℕ} {f g : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hf : UniformContDiffBound l U k f) (hg : UniformContDiffBound l U k g) :
    UniformContDiffBound l U k fun n x => f n x * g n x :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hf hg

theorem uniformContDiffBound_star {k : ℕ} {f : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hf : UniformContDiffBound l U k f) :
    UniformContDiffBound l U k fun n x => star (f n x) :=
  uniformContDiffBound_clm_comp (starCLM r s) hf

theorem uniformContDiffBound_gaugeTransform {k : ℕ} {A : ι → GaugePotential r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hF : UniformlyBoundedFrames l U e)
    (hA : UniformContDiffBound l U k A) (hg : UniformContDiffBound l U (k + 1) g) :
    UniformContDiffBound l U k fun n => gaugeTransform (e n) (g n) (A n) := by
  have ho : ∀ᶠ n in l, IsOpen (U n) := by
    obtain ⟨C, hC⟩ := hA
    exact hC.mono fun n hn => hn.1
  have he : UniformContDiffBound l U k e := (((Fact.out : CovariantCoordinateBounds) ι ℝ l U e hF).1 k).1
  have hgk : UniformContDiffBound l U k g := uniformContDiffBound_mono hg (Nat.le_succ k) ho
  have hd := fun i => uniformContDiffBound_directionalDeriv i he (uniformContDiffBound_succ_iff.1 hg).2
  refine uniformContDiffBound_piLp ho fun i => ?_
  have h1 := uniformContDiffBound_clm_comp (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (r := r) (s := s))
    (uniformContDiffBound_mul (uniformContDiffBound_mul hgk (uniformContDiffBound_toGaugeAlgebra i hA)) (uniformContDiffBound_star hgk))
  have h2 := uniformContDiffBound_clm_comp (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (r := r) (s := s)) (uniformContDiffBound_mul (hd i) (uniformContDiffBound_star hgk))
  refine uniformContDiffBound_congr (uniformContDiffBound_sub h1 h2) (Eventually.of_forall fun n x _ => ?_)
  simp [gaugeTransform, InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ContinuousLinearMap.mulLeftRight_apply]

theorem uniformContDiffBound_succ_of_gaugeTransform {k : ℕ} {A : ι → GaugePotential r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hF : UniformlyBoundedFrames l U e)
    (hu : ∀ᶠ n in l, IsSmoothUnitaryOn (g n) (U n)) (hA : UniformContDiffBound l U k A)
    (hA' : UniformContDiffBound l U k fun n => gaugeTransform (e n) (g n) (A n)) : UniformContDiffBound l U (k + 1) g := by
  have hsm : ∀ᶠ n in l, (e n).IsSmoothOn (U n) := by
    obtain ⟨K, hK⟩ := hF 0
    exact hK.mono fun n hn => hn.1
  have ho : ∀ᶠ n in l, IsOpen (U n) := hsm.mono fun n hn => hn.isOpen
  have hAs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (A n) (U n) := by
    obtain ⟨C, hC⟩ := hA
    exact hC.mono fun n hn => hn.2.1
  have hfr := (Fact.out : CovariantCoordinateBounds) ι ℝ l U e hF
  have key : ∀ j, j ≤ k + 1 → UniformContDiffBound l U j g := by
    intro j
    induction j with
    | zero => exact fun _ => uniformContDiffBound_zero_of_isSmoothUnitaryOn ho hu
    | succ j ih =>
      intro hj
      have hjk : j ≤ k := by omega
      have hgj := ih (by omega)
      have hco : UniformContDiffBound l U j fun n => (e n).coframe := (hfr.1 j).2.1
      have hAj := uniformContDiffBound_mono hA hjk ho
      have hAj' := uniformContDiffBound_mono hA' hjk ho
      refine uniformContDiffBound_succ_iff.2 ⟨uniformContDiffBound_zero_of_isSmoothUnitaryOn ho hu, ?_⟩
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 4)), UniformContDiffBound l U j fun n x =>
          frameDerivCoeff r s i (g n x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A n x i) -
            InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform (e n) (g n) (A n) x i) * g n x) ((e n).coframe x) := fun i _ =>
        uniformContDiffBound_bilinear (frameDerivCoeff r s i) (uniformContDiffBound_sub (uniformContDiffBound_mul hgj (uniformContDiffBound_toGaugeAlgebra i hAj)) (uniformContDiffBound_mul (uniformContDiffBound_toGaugeAlgebra i hAj') hgj)) hco
      refine uniformContDiffBound_congr (uniformContDiffBound_finset_sum Finset.univ ho hterm) ?_
      filter_upwards [hsm, hAs, hu] with n h1 h2 h3 x hx
      have hc := ((Fact.out : CurvatureGaugeCovariant) r s (e n) (U n) (A n) (g n) h1 h2 h3).2.2.1 x hx
      rw [fderiv_eq_sum_frameDerivCoeff (e n) (g n) x (h1.isInvertible x hx)]
      exact Finset.sum_congr rfl fun i _ => by rw [hc i]
  exact key (k + 1) le_rfl
end

end UniformContDiffBoundCalculus

theorem gaugeTransformBoundIff_holds [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact CurvatureGaugeCovariant] : GaugeTransformBoundIff :=
  fun _ _ _ _ _ _ _ _ _ hF hu hA =>
    ⟨UniformContDiffBoundCalculus.uniformContDiffBound_succ_of_gaugeTransform hF hu hA, UniformContDiffBoundCalculus.uniformContDiffBound_gaugeTransform hF hA⟩

instance instFactGaugeTransformBoundIff [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds]
    [Fact CurvatureGaugeCovariant] : Fact GaugeTransformBoundIff := ⟨gaugeTransformBoundIff_holds⟩

end MonopoleEquations
