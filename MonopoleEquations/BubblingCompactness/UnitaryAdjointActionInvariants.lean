import MonopoleEquations.BubblingCompactness.SmoothLocalConvergence
open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeInvariantConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem star_mul_self_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : star g * g = 1 :=
  Unitary.star_mul_self_of_mem hg

theorem norm_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  have h1 : ⟪P.groupAction g v, P.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, star_mul_self_of_mem_unitary hg, hP.groupAction_one]
    rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem adjointAction_inl (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (Sum.inl (a, k)) = imCoords (g.1 a * imaginaryQuaternion (fun k => ξ (Sum.inl (a, k))) * star (g.1 a)) k := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem adjointAction_inr (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (Sum.inr b) = (g.2 b * ⟨0, ξ (Sum.inr b)⟩ * star (g.2 b)).im := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem factorInner_inl (a : Fin r) (ξ η : InfinitesimalGaugeAlgebra r s) :
    factorInner (Sum.inl a : GaugeFactor r s) ξ η = ∑ k : Fin 3, ξ (Sum.inl (a, k)) * η (Sum.inl (a, k)) := by
  simp only [factorInner, Fintype.sum_sum_type, Fintype.sum_prod_type, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, id]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem factorInner_inr (b : Fin s) (ξ η : InfinitesimalGaugeAlgebra r s) :
    factorInner (Sum.inr b : GaugeFactor r s) ξ η = ξ (Sum.inr b) * η (Sum.inr b) := by
  simp [factorInner, Fintype.sum_sum_type, Fintype.sum_prod_type, GaugeAlgebraBasisIndex.factor]

theorem sum_imCoords_conj_mul_self_quaternion (q : ℍ) (hq : star q * q = 1) (x : Fin 3 → ℝ) :
    ∑ k : Fin 3, imCoords (q * imaginaryQuaternion x * star q) k * imCoords (q * imaginaryQuaternion x * star q) k = ∑ k : Fin 3, x k * x k := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have := congrArg (fun p : ℍ => p.re) hq
    simp [Quaternion.re_mul] at this
    linarith
  simp only [Fin.sum_univ_three, imCoords, imaginaryQuaternion]
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  linear_combination ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) *
    (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) * h

theorem im_conj_mul_complex_of_star_mul_self_eq_one (z : ℂ) (hz : star z * z = 1) (t : ℝ) : (z * ⟨0, t⟩ * star z).im = t := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg Complex.re hz
    simp [Complex.mul_re] at this
    linarith
  simp [Complex.mul_im, Complex.mul_re]
  linear_combination t * h

theorem factorInner_adjointAction_self (f : GaugeFactor r s) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    factorInner f (InfinitesimalGaugeAlgebra.adjointAction g ξ) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = factorInner f ξ ξ := by
  have hu := star_mul_self_of_mem_unitary hg
  rcases f with a | b
  · rw [factorInner_inl, factorInner_inl]
    simp only [adjointAction_inl]
    exact sum_imCoords_conj_mul_self_quaternion _ (congrArg (fun x => x.1 a) hu) _
  · rw [factorInner_inr, factorInner_inr, adjointAction_inr, im_conj_mul_complex_of_star_mul_self_eq_one _ (congrArg (fun x => x.2 b) hu)]

theorem factorNormSq_adjointAction (f : GaugeFactor r s) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (w w' : SelfDualTensor (InfinitesimalGaugeAlgebra r s))
    (h : ∀ a, w' a = InfinitesimalGaugeAlgebra.adjointAction g (w a)) : factorNormSq f w' = factorNormSq f w := by
  simp only [factorNormSq, h, factorInner_adjointAction_self f hg]

theorem selfDualPart_adjointAction (g : GaugeAmbientAlgebra r s) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction g (F i j))
    (a : Fin 3) : selfDualComponents _ F' a = InfinitesimalGaugeAlgebra.adjointAction g (selfDualComponents _ F a) := by
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry, h, map_add]

theorem antiSelfDualPart_adjointAction (g : GaugeAmbientAlgebra r s) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction g (F i j))
    (a : Fin 3) : antiSelfDualComponents _ F' a = InfinitesimalGaugeAlgebra.adjointAction g (antiSelfDualComponents _ F a) := by
  fin_cases a <;> simp [antiSelfDualComponents, cotangentTensorEntry, h, map_sub]

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem starCLM_apply (g : GaugeAmbientAlgebra r s) : starCLM g = star g := rfl

theorem contDiffOn_adjointAction {U : Set RealFourSpace} {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.adjointAction (h x)) U := by
  have hs : ContDiffOn ℝ ∞ (fun x => star (h x)) U :=
    (starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hh
  have hm : ContDiffOn ℝ ∞
      (fun x => ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) (h x) (star (h x))) U :=
    (contDiffOn_const.clm_apply hh).clm_apply hs
  exact contDiffOn_const.clm_comp (hm.clm_comp contDiffOn_const)

theorem contDiffOn_star {U : Set RealFourSpace} {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun x => star (h x)) U :=
  (starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hh

theorem isSmoothUnitaryOn_mul {U : Set RealFourSpace} {h g : RealFourSpace → GaugeAmbientAlgebra r s} (hh : IsSmoothUnitaryOn h U) (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => h x * g x) U :=
  ⟨hh.contDiffOn.mul hg.contDiffOn, fun x hx => Submonoid.mul_mem _ (hh.mem_unitary x hx) (hg.mem_unitary x hx)⟩

theorem isSmoothUnitaryOn_mono {U U' : Set RealFourSpace} {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : IsSmoothUnitaryOn h U) (hU : U' ⊆ U) : IsSmoothUnitaryOn h U' :=
  ⟨hh.contDiffOn.mono hU, fun x hx => hh.mem_unitary x (hU hx)⟩

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : U' ⊆ U) (ho : IsOpen U') :
    e.IsSmoothOn U' :=
  ⟨ho, h.contDiffOn.mono hU', fun x hx => h.isInvertible x (hU' hx)⟩

theorem isSmooth_restrict_of_subset {D : LocalConfiguration r s V} {S S' : Set RealFourSpace} (h : (D.restrict S).IsSmooth) (hS : S' ⊆ S) (ho : IsOpen S') :
    (D.restrict S').IsSmooth :=
  ⟨isSmoothOn_mono h.frame_isSmoothOn hS ho, h.potential_contDiffOn.mono hS, h.spinor_contDiffOn.mono hS⟩

theorem backgroundJetBound_restrict_iff (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (S : Set RealFourSpace) (d : ℕ) (x : RealFourSpace)
    (t : ℝ) : (D.restrict S).BackgroundJetBound P τ d x t ↔ D.BackgroundJetBound P τ d x t :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_iteratedCovariantDerivAlong_sq_le (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (I : List (Fin 4)) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
    (fun J _ => sq_nonneg _) (Finset.mem_univ I.get)
  simpa [List.ofFn_get] using this
end

theorem norm_deriv_fieldStrength_sq_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i j : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (norm_iteratedCovariantDerivAlong_sq_le _ _ _ _ _).trans ?_
  unfold LocalConfiguration.jetNormSq
  have h1 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j) x ≤ ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h2 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  have h3 := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (I.length + 1) D.spinor x
  linarith

theorem norm_deriv_spinor_sq_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (I : List (Fin 4)) (x : RealFourSpace) (k : ℕ)
    (hI : I.length = k + 1) : ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I D.spinor x‖ ^ 2 ≤ D.jetNormSq P k x := by
  refine (norm_iteratedCovariantDerivAlong_sq_le _ _ _ _ _).trans ?_
  rw [hI]
  unfold LocalConfiguration.jetNormSq
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    iteratedCovariantDerivNormSq_nonneg D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x
  linarith

theorem iteratedCovariantDerivNormSq_one_eq_jetNormSq_sub (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x = D.jetNormSq P 0 x - ∑ i, ∑ j, ‖D.fieldStrengthComponent i j x‖ ^ 2 := by
  simp [LocalConfiguration.jetNormSq, iteratedCovariantDerivNormSq_zero]

section
variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]

theorem tendstoSmoothLocally_factorNormSq (f : GaugeFactor r s) {w : ι → RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {w' : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)}
    (h : TendstoSmoothLocally (l : Filter ι) U w w') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => factorNormSq f (w n x)) (fun x => factorNormSq f (w' x)) := by
  have hc : ∀ a α, TendstoSmoothLocally (l : Filter ι) U (fun n x => w n x a α) (fun x => w' x a α) := fun a α =>
    tendstoSmoothLocally_congr (tendstoSmoothLocally_continuousLinearMap ((EuclideanSpace.proj α : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ) ∘L piLpProj (InfinitesimalGaugeAlgebra r s) a) h)
      (fun _ _ => by simp) (fun _ => by simp)
  unfold factorNormSq factorInner
  refine tendstoSmoothLocally_sum _ h.isOpen fun a _ => tendstoSmoothLocally_sum _ h.isOpen fun α _ => ?_
  by_cases hα : α.factor = f
  · simp only [hα, if_true]
    exact tendstoSmoothLocally_bilinear (ContinuousLinearMap.mul ℝ ℝ) (hc a α) (hc a α)
  · simp only [hα, if_false]
    exact tendstoSmoothLocally_const h.isOpen contDiffOn_const
end

end GaugeInvariantConvergence
end MonopoleEquations
