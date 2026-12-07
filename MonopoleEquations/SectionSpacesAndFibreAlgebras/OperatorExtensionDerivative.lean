import MonopoleEquations.SectionSpacesAndFibreAlgebras.TimeDerivativeOperatorFamily
open scoped Topology ContDiff Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace OperatorPathDifferentiability

theorem levelInner_self_nonneg {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) :
    0 ≤ σ.innerForm k u u :=
  (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isBoundedLinear_of_isFirstOrderRepresentedBy (hC : CoordinateScaleDifferentialBounds) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') {Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    {A0 : 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')} {B0 : 𝒜.LocalFamily (W →L[ℝ] W')} (hA0 : 𝒜.IsSmooth A0)
    (hB0 : 𝒜.IsSmooth B0) (hR : IsFirstOrderRepresentedBy Q A0 B0) {k l : ℕ} (hl : l = k + 1 ∨ (l = k ∧ A0 = 0)) :
    σ.IsBoundedLinear σ' l k Q := by
  have h := hC X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' Q k
  rcases hl with hl | ⟨hl, h0⟩ <;> rw [hl]
  · exact h.1 ⟨A0, B0, hA0, hB0, hR⟩
  · exact h.2.1 ⟨B0, hB0, fun u a x hx => by rw [hR u a x hx]; simp [firstOrderOp, h0]⟩

theorem hasDerivAt_continuousExtension (hS : AtlasShrinkingExists) (hE : ContinuousExtensionProperties) (hC : CoordinateScaleDifferentialBounds) {κ : TransitionCocycle 𝒜 W}
    {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') {P P' : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    {A : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')} {B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W')}
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hB : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hR : ∀ t, IsFirstOrderRepresentedBy (P t) (A t) (B t)) (hR' : ∀ t, IsFirstOrderRepresentedBy (P' t) (timeDerivFamily A t) (timeDerivFamily B t))
    {k l : ℕ} (hl : l = k + 1 ∨ (l = k ∧ ∀ t, A t = 0)) (t : ℝ) :
    HasDerivAt (fun s => σ.continuousExtension σ' l k (P s)) (σ.continuousExtension σ' l k (P' t)) t := by
  have hbP : ∀ s, σ.IsBoundedLinear σ' l k (P s) := fun s => isBoundedLinear_of_isFirstOrderRepresentedBy hC hκ hκ' hσ hσ' (isSmooth_apply_of_contDiffOn hA s)
    (isSmooth_apply_of_contDiffOn hB s) (hR s) (hl.imp_right fun h => ⟨h.1, h.2 s⟩)
  have hbP' : σ.IsBoundedLinear σ' l k (P' t) := isBoundedLinear_of_isFirstOrderRepresentedBy hC hκ hκ' hσ hσ' (isSmooth_apply_of_contDiffOn (contDiffOn_timeDerivFamily hA) t)
    (isSmooth_apply_of_contDiffOn (contDiffOn_timeDerivFamily hB) t) (hR' t) (hl.imp_right fun h => ⟨h.1, timeDerivFamily_eq_zero h.2 t⟩)
  obtain ⟨-, -, -, -, -, -, -, -, hnorm, -, hlin, -⟩ := hE κ.smoothSections σ κ'.smoothSections σ' l k
  obtain ⟨K⟩ := (hS X 𝒜).2.1
  obtain ⟨C1, hC1, hc1⟩ := hσ K l
  obtain ⟨C2, hC2, hc2⟩ := hσ' K k
  set Q : ℝ := C2 * (((k : ℝ) + 1) * (2 ^ k * 2) ^ 2) * C1 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  set ε := c / (Q + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεQ : ε ^ 2 * Q ≤ c ^ 2 := by
    rw [hεdef, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg c) (by positivity : 0 ≤ Q ^ 2 + Q + 1)]
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ a,
      (∀ j ≤ k, ∀ x ∈ K.compactPiece a,
        ‖iteratedFDeriv ℝ j (timeIncrementError (fun z : ℝ × RealFourSpace => A z.1 a z.2) t h) x‖ ≤ ε * |h|) ∧
      (∀ j ≤ k, ∀ x ∈ K.compactPiece a,
        ‖iteratedFDeriv ℝ j (timeIncrementError (fun z : ℝ × RealFourSpace => B z.1 a z.2) t h) x‖ ≤ ε * |h|) :=
    Filter.eventually_all.2 fun a =>
      (eventually_forall_iteratedFDeriv_timeIncrementError_le (isOpen_chartTarget a) (K.isCompact a) (K.subset_chartTarget a) (hA a) t hε k).and
        (eventually_forall_iteratedFDeriv_timeIncrementError_le (isOpen_chartTarget a) (K.isCompact a) (K.subset_chartTarget a) (hB a) t hε k)
  filter_upwards [hev] with h hh
  set R := P (t + h) + (-1 : ℝ) • P t + (-h) • P' t with hRdef
  obtain ⟨hb1, he1⟩ := hlin (P (t + h)) (P t) (-1) (hbP _) (hbP t)
  obtain ⟨-, he2⟩ := hlin (P (t + h) + (-1 : ℝ) • P t) (P' t) (-h) hb1 hbP'
  have hext : σ.continuousExtension σ' l k (P (t + h)) - σ.continuousExtension σ' l k (P t) - h • σ.continuousExtension σ' l k (P' t) =
      σ.continuousExtension σ' l k R := by
    rw [hRdef, he2, he1]; module
  have hRu : ∀ (u : κ.smoothSections) a, ∀ y ∈ 𝒜.chartTarget a, (R u).1 a y = firstOrderOp (timeIncrementError (fun z : ℝ × RealFourSpace => A z.1 a z.2) t h)
      (timeIncrementError (fun z : ℝ × RealFourSpace => B z.1 a z.2) t h) (u.1 a) y := by
    intro u a y hy
    simp only [hRdef, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
    rw [hR (t + h) u a y hy, hR t u a y hy, hR' t u a y hy]
    simp only [firstOrderOp, timeIncrementError, timeDerivFamily, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    module
  have hF : 0 ≤ ((k : ℝ) + 1) * (2 ^ k * (ε * |h| + ε * |h|)) ^ 2 := by positivity
  have hcn : ∀ u : κ.smoothSections, K.jetNormSq k (R u).1 ≤
      (((k : ℝ) + 1) * (2 ^ k * (ε * |h| + ε * |h|)) ^ 2) * K.jetNormSq l u.1 := by
    intro u
    unfold CompactShrinking.jetNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine integralJetNormSq_le_of_jetNormSq_le (K.isCompact a) ((continuousOn_jetNormSq (isOpen_chartTarget a) ((R u).2.1.1 a) k).mono (K.subset_chartTarget a))
      ((continuousOn_jetNormSq (isOpen_chartTarget a) (u.2.1.1 a) l).mono (K.subset_chartTarget a)) fun x hx => ?_
    rw [jetNormSq_congr (isOpen_chartTarget a) (hRu u a) (K.subset_chartTarget a hx) k]
    exact jetNormSq_firstOrderOp_le_of_level k (isOpen_chartTarget a) (K.subset_chartTarget a hx) (contDiffOn_timeIncrementError (isOpen_chartTarget a) (hA a) t h)
      (contDiffOn_timeIncrementError (isOpen_chartTarget a) (hB a) t h) (u.2.1.1 a) (by positivity)
      (fun j hj => (hh a).1 j hj x hx) (fun j hj => (hh a).2 j hj x hx)
      (hl.imp_right fun h' => ⟨h'.1, fun y => timeIncrementError_eq_zero h'.2 a t h y⟩)
  have hip : ∀ u : κ.smoothSections, σ'.innerForm k (R u) (R u) ≤ (c * |h|) ^ 2 * σ.innerForm l u u := by
    intro u
    have hip0 := levelInner_self_nonneg σ l u
    calc σ'.innerForm k (R u) (R u) ≤ C2 * K.jetNormSq k (R u).1 := (hc2 (R u)).1
      _ ≤ C2 * ((((k : ℝ) + 1) * (2 ^ k * (ε * |h| + ε * |h|)) ^ 2) * (C1 * σ.innerForm l u u)) :=
          mul_le_mul_of_nonneg_left ((hcn u).trans (mul_le_mul_of_nonneg_left (hc1 u).2 hF))
            hC2.le
      _ = (ε ^ 2 * Q) * (|h| ^ 2 * σ.innerForm l u u) := by rw [hQ]; ring
      _ ≤ c ^ 2 * (|h| ^ 2 * σ.innerForm l u u) := by gcongr
      _ = (c * |h|) ^ 2 * σ.innerForm l u u := by ring
  have hnr : ∀ u, σ'.levelNorm k (R u) ≤ c * |h| * σ.levelNorm l u := by
    intro u
    unfold InnerProductScale.levelNorm
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c * |h|), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hip u)
  rw [hext, Real.norm_eq_abs]
  exact hnorm R (c * |h|) (by positivity) hnr

end OperatorPathDifferentiability
end MonopoleEquations
