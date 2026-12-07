import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothComponentPositiveForms

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure IsPosSemidefOn (K : Submodule ℝ E) (β : E → E → ℝ) : Prop where
  symm : ∀ u ∈ K, ∀ v ∈ K, β u v = β v u
  add_smul_left : ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, ∀ c : ℝ, β (u + c • v) w = β u w + c * β v w
  nonneg : ∀ u ∈ K, 0 ≤ β u u

variable {K : Submodule ℝ E} {β : E → E → ℝ}

lemma IsPosSemidefOn.sub_left (h : IsPosSemidefOn K β) {u v w : E} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) :
    β (u - v) w = β u w - β v w := by
  have e := h.add_smul_left u hu v hv w hw (-1)
  rw [neg_smul, one_smul, ← sub_eq_add_neg] at e
  rw [e]; ring

lemma IsPosSemidefOn.sq_apply_le_mul (h : IsPosSemidefOn K β) {a b : E} (ha : a ∈ K) (hb : b ∈ K) :
    β a b ^ 2 ≤ β a a * β b b := by
  have key : ∀ t : ℝ, 0 ≤ β b b * (t * t) + (2 * β a b) * t + β a a := by
    intro t
    have hm : a + t • b ∈ K := K.add_mem ha (K.smul_mem t hb)
    have h0 := h.nonneg _ hm
    rw [h.add_smul_left a ha b hb _ hm t, h.symm a ha _ hm, h.symm b hb _ hm, h.add_smul_left a ha b hb a ha t,
      h.add_smul_left a ha b hb b hb t, h.symm b hb a ha] at h0
    nlinarith [h0]
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

lemma IsPosSemidefOn.abs_apply_le_mul_of_le_sq (h : IsPosSemidefOn K β) {a b : E} (ha : a ∈ K) (hb : b ∈ K) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hax : β a a ≤ x ^ 2) (hby : β b b ≤ y ^ 2) : |β a b| ≤ x * y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg hx hy)
  calc β a b ^ 2 ≤ β a a * β b b := h.sq_apply_le_mul ha hb
    _ ≤ x ^ 2 * y ^ 2 := mul_le_mul hax hby (h.nonneg b hb) (sq_nonneg x)
    _ = (x * y) ^ 2 := by ring

lemma IsPosSemidefOn.abs_apply_sub_apply_le (h : IsPosSemidefOn K β) {u u₀ v v₀ : E} (hu : u ∈ K) (hu₀ : u₀ ∈ K) (hv : v ∈ K)
    (hv₀ : v₀ ∈ K) {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (h1 : β (u - u₀) (u - u₀) ≤ d ^ 2)
    (h2 : β (v - v₀) (v - v₀) ≤ d ^ 2) (h3 : β u u ≤ R ^ 2) (h4 : β v v ≤ R ^ 2) :
    |β u₀ v₀ - β u v| ≤ 2 * d * R + d ^ 2 := by
  have hδ : u - u₀ ∈ K := K.sub_mem hu hu₀
  have hε : v - v₀ ∈ K := K.sub_mem hv hv₀
  have e1 : u₀ = u - (u - u₀) := by abel
  have e2 : v₀ = v - (v - v₀) := by abel
  have i1 : β u₀ v₀ = β u v₀ - β (u - u₀) v₀ := by
    conv_lhs => rw [e1]
    exact h.sub_left hu hδ hv₀
  have i2 : β u v₀ = β u v - β u (v - v₀) := by
    rw [h.symm u hu _ hv₀, h.symm u hu _ hv, h.symm u hu _ hε]
    conv_lhs => rw [e2]
    exact h.sub_left hv hε hu
  have i3 : β (u - u₀) v₀ = β (u - u₀) v - β (u - u₀) (v - v₀) := by
    rw [h.symm _ hδ _ hv₀, h.symm _ hδ _ hv, h.symm _ hδ _ hε]
    conv_lhs => rw [e2]
    exact h.sub_left hv hε hδ
  have b1 := abs_le.1 (h.abs_apply_le_mul_of_le_sq hδ hv hd hR h1 h4)
  have b2 := abs_le.1 (h.abs_apply_le_mul_of_le_sq hu hε hR hd h3 h2)
  have b3 := abs_le.1 (h.abs_apply_le_mul_of_le_sq hδ hε hd hd h1 h2)
  rw [i1, i2, i3, abs_le]
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma IsPosSemidefOn.abs_apply_sub_le_of_perturb (h : IsPosSemidefOn K β) {J : Type} (w w₀ : J → E) (hw : ∀ j, w j ∈ K)
    (hw₀ : ∀ j, w₀ j ∈ K) (G : J → J → ℝ) {R D e η : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D) (he0 : 0 < e)
    (he1 : e ≤ 1) (heη : e * (2 * D * R + D ^ 2 + 1) ≤ η) (hG : ∀ i, |G i i| + 1 ≤ R)
    (hg : ∀ i j, |β (w i) (w j) - G i j| ≤ e)
    (hd : ∀ j, β (w j - w₀ j) (w j - w₀ j) ≤ (D * e) ^ 2) (i j : J) :
    |β (w₀ i) (w₀ j) - G i j| ≤ η := by
  have hb : ∀ j, β (w j) (w j) ≤ R ^ 2 := by
    intro j
    have a1 := (abs_le.1 (hg j j)).2
    have a2 := le_abs_self (G j j)
    have a3 := hG j
    nlinarith
  have c := h.abs_apply_sub_apply_le (hw i) (hw₀ i) (hw j) (hw₀ j) (mul_nonneg hD he0.le) (by linarith) (hd i) (hd j)
    (hb i) (hb j)
  have t : |β (w₀ i) (w₀ j) - G i j| ≤ |β (w₀ i) (w₀ j) - β (w i) (w j)| + |β (w i) (w j) - G i j| :=
    abs_sub_le _ _ _
  have hs : (D * e) ^ 2 ≤ D ^ 2 * e := by
    have : e ^ 2 ≤ e := by nlinarith
    calc (D * e) ^ 2 = D ^ 2 * e ^ 2 := by ring
      _ ≤ D ^ 2 * e := mul_le_mul_of_nonneg_left this (sq_nonneg D)
  have := hg i j
  nlinarith
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

lemma isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

lemma l2Inner_add_smul_left [hc : Fact HasSmoothSectionCalculus] [hm : Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}
    (hκ : κ.IsOrthogonalCocycle) {f g h : 𝒜.LocalFamily W} (hf : κ.IsSmoothSection f) (hg : κ.IsSmoothSection g) (hh : κ.IsSmoothSection h) (c : ℝ) :
    M.l2Inner (fun a x => f a x + c • g a x) h = M.l2Inner f h + c * M.l2Inner g h := by
  have hA : TransitionCocycle.SmoothSectionCalculus M.frameGeometry κ κ := hc.out M.frameGeometry κ κ
  have hG : M.frameGeometry.IntegralProperties := hm.out M.frameGeometry
  have e : (fun a x => ⟪f a x + c • g a x, h a x⟫) = fun a x => ⟪f a x, h a x⟫ + c * ⟪g a x, h a x⟫ := by
    funext a x
    rw [inner_add_left, real_inner_smul_left]
  have i := hG.integral_add (hA.isSmooth_inner hκ hf hh).1 (isContinuous_const_mul c (hA.isSmooth_inner hκ hg hh).1)
  unfold CompatibleMetric.l2Inner
  rw [e, i, hG.integral_const_mul]

def smoothFstSubmodule (B : LiftedPrincipalBundle P 𝒜) (N : ℕ) : Submodule ℝ (ThickenedDeformationTargetSpace 𝒜 r s V N) :=
  (B.negativeFieldCocycle.smoothSections).comap (LinearMap.fst ℝ _ _)

lemma spinorBlockInner_isPosSemidefOn [Fact HasSmoothSectionCalculus] [hm : Fact IntegralPropertiesHold] [hd : Fact DeformationOperatorGlobalProperties] [hb : Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary)
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (N : ℕ) : IsPosSemidefOn (smoothFstSubmodule B N) (M.spinorBlockInner (N := N)) := by
  obtain ⟨-, -, -, -, -, hmemW, -⟩ := hd.out r s V X P 𝒜 B M hP
  have hκ : B.negativeActionCocycle.IsOrthogonalCocycle := (hb.out B.negativeActionCocycle hP : LiftedPrincipalBundle.HasOrthogonalAssociatedCocycles B B.negativeActionCocycle).negativeActionCocycle_isOrthogonalCocycle
  have hs : ∀ u ∈ smoothFstSubmodule B N, B.negativeActionCocycle.IsSmoothSection fun a x => (u.1 a x).fst := fun u hu => ((hmemW u.1).1 hu.1).1
  refine ⟨fun u _ v _ => ?_, fun u hu v hv w hw c => ?_, fun u _ => ?_⟩
  · simp only [CompatibleMetric.spinorBlockInner, CompatibleMetric.l2Inner, real_inner_comm]
  · have e : (fun a x => ((u + c • v).1 a x).fst) = fun a x => (u.1 a x).fst + c • (v.1 a x).fst := by
      funext a x; rfl
    have i := l2Inner_add_smul_left M hκ (hs u hu) (hs v hv) (hs w hw) c
    simp only [CompatibleMetric.spinorBlockInner]
    rw [e, i]
    simp [inner_add_left, real_inner_smul_left]
    ring
  · refine add_nonneg ((hm.out M.frameGeometry).integral_nonneg fun _ _ _ => real_inner_self_nonneg) real_inner_self_nonneg

lemma formBlockInner_isPosSemidefOn [Fact HasSmoothSectionCalculus] [hm : Fact IntegralPropertiesHold] [hd : Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary)
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (N : ℕ) : IsPosSemidefOn (smoothFstSubmodule B N) (M.formBlockInner (N := N)) := by
  obtain ⟨-, -, hκ, -, -, hmemW, -⟩ := hd.out r s V X P 𝒜 B M hP
  have hs : ∀ u ∈ smoothFstSubmodule B N, B.cotangentAdjointCocycle.IsSmoothSection fun a x => (u.1 a x).snd := fun u hu => ((hmemW u.1).1 hu.1).2
  refine ⟨fun u _ v _ => ?_, fun u hu v hv w hw c => ?_, fun u _ => ?_⟩
  · simp only [CompatibleMetric.formBlockInner, CompatibleMetric.l2Inner, real_inner_comm]
  · have e : (fun a x => ((u + c • v).1 a x).snd) = fun a x => (u.1 a x).snd + c • (v.1 a x).snd := by
      funext a x; rfl
    have i := l2Inner_add_smul_left M hκ (hs u hu) (hs v hv) (hs w hw) c
    simp only [CompatibleMetric.formBlockInner]
    rw [e, i]
    simp [inner_add_left, real_inner_smul_left]
    ring
  · refine add_nonneg ((hm.out M.frameGeometry).integral_nonneg fun _ _ _ => real_inner_self_nonneg) real_inner_self_nonneg
end
end SmoothComponentPositiveForms

open SmoothComponentPositiveForms in
theorem limitKernelApproximatedByKernel_of_gluing [hs : Fact ApproxKernelGluingExists] [hk : Fact ApproxKernelNearKernel] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : LimitKernelApproximatedByKernel := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ hT J _ ϖ' ψ hϖ hψ η hη
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  obtain ⟨C, hC⟩ := hk.out r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ hT
  let G1 : J → J → ℝ := fun i j => (T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j) +
    ∑ v, ∫ y, ⟪(ψ i v y).fst, (ψ j v y).fst⟫
  let G2 : J → J → ℝ := fun i j => (T.bundle.metric 𝒟.metric T.configuration.time).formBlockInner (ϖ' i) (ϖ' j) +
    ∑ v, ∫ y, ⟪(ψ i v y).snd, (ψ j v y).snd⟫
  obtain ⟨R, hR, hR1, hR2⟩ : ∃ R : ℝ, 1 ≤ R ∧ (∀ i, |G1 i i| + 1 ≤ R) ∧ ∀ i, |G2 i i| + 1 ≤ R := by
    refine ⟨1 + ∑ j, (|G1 j j| + |G2 j j|), ?_, fun i => ?_, fun i => ?_⟩
    · have : 0 ≤ ∑ j, (|G1 j j| + |G2 j j|) := Finset.sum_nonneg fun j _ => by positivity
      linarith
    · have := Finset.single_le_sum (f := fun j => |G1 j j| + |G2 j j|)
        (fun j _ => by positivity) (Finset.mem_univ i)
      have h2 := abs_nonneg (G2 i i)
      linarith
    · have := Finset.single_le_sum (f := fun j => |G1 j j| + |G2 j j|)
        (fun j _ => by positivity) (Finset.mem_univ i)
      have h2 := abs_nonneg (G1 i i)
      linarith
  set D : ℝ := √(|C| + 1) with hDdef
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = |C| + 1 := Real.sq_sqrt (by positivity)
  have hL : 0 < 2 * D * R + D ^ 2 + 1 := by positivity
  set e : ℝ := min 1 (η / (2 * D * R + D ^ 2 + 1)) with hedef
  have he0 : 0 < e := lt_min one_pos (div_pos hη hL)
  have he1 : e ≤ 1 := min_le_left _ _
  have heη : e * (2 * D * R + D ^ 2 + 1) ≤ η := by
    have := min_le_right 1 (η / (2 * D * R + D ^ 2 + 1))
    rwa [← hedef, le_div_iff₀ hL] at this
  have hsp := hs.out r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ hT J ϖ' ψ hϖ hψ e he0
  filter_upwards [hC, hsp] with n hCn hn
  obtain ⟨ϖ, hAK, hgr⟩ := hn
  choose ϖ₀ hmem hle using fun j => hCn e (ϖ j) (hAK j)
  have f1 := spinorBlockInner_isPosSemidefOn hP (𝒟.metric (z n).time) p.numWords
  have f2 := formBlockInner_isPosSemidefOn hP (𝒟.metric (z n).time) p.numWords
  have hw : ∀ j, ϖ j ∈ smoothFstSubmodule B p.numWords := fun j => (hAK j).1
  have hw₀ : ∀ j, ϖ₀ j ∈ smoothFstSubmodule B p.numWords := fun j => (hmem j).1
  have hCe : C * e ^ 2 ≤ (D * e) ^ 2 := by
    have : C ≤ D ^ 2 := by rw [hD2]; linarith [le_abs_self C]
    calc C * e ^ 2 ≤ D ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg e)
      _ = (D * e) ^ 2 := by ring
  have hd1 : ∀ j, (𝒟.metric (z n).time).spinorBlockInner (ϖ j - ϖ₀ j) (ϖ j - ϖ₀ j) ≤ (D * e) ^ 2 := fun j => by
    have := f2.nonneg _ ((smoothFstSubmodule B p.numWords).sub_mem (hw j) (hw₀ j))
    linarith [hle j]
  have hd2 : ∀ j, (𝒟.metric (z n).time).formBlockInner (ϖ j - ϖ₀ j) (ϖ j - ϖ₀ j) ≤ (D * e) ^ 2 := fun j => by
    have := f1.nonneg _ ((smoothFstSubmodule B p.numWords).sub_mem (hw j) (hw₀ j))
    linarith [hle j]
  exact ⟨ϖ₀, hmem, fun i j =>
    ⟨f1.abs_apply_sub_le_of_perturb ϖ ϖ₀ hw hw₀ G1 hR hD he0 he1 heη hR1 (fun i j => (hgr i j).1) hd1 i j,
     f2.abs_apply_sub_le_of_perturb ϖ ϖ₀ hw hw₀ G2 hR hD he0 he1 heη hR2 (fun i j => (hgr i j).2) hd2 i j⟩⟩

instance instFactLimitKernelApproximatedByKernel
    [Fact ApproxKernelGluingExists] [Fact ApproxKernelNearKernel] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] :
    Fact LimitKernelApproximatedByKernel := ⟨limitKernelApproximatedByKernel_of_gluing⟩

end MonopoleEquations
