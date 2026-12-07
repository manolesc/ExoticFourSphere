import MonopoleEquations.SectionSpacesAndFibreAlgebras.BilinearLevelNormBound
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionAndBilinearPaths

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem norm_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  (hE S σ S σ k k).1 u
theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hE S σ S σ k k).2.2.1
theorem bilinearExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hQ : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hQ u v
theorem norm_bilinearExtension_le (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u v, σ''.levelNorm k (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v) : ‖σ.bilinearExtension σ' σ'' i j k Q‖ ≤ C :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.2 Q C hC h

theorem bilinear_ext_toCompletedLevel (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    (T1 T2 : σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel k)
    (h : ∀ u v, T1 (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = T2 (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v)) : T1 = T2 := by
  have h1 : ∀ u, T1 (σ.toCompletedLevel i u) = T2 (σ.toCompletedLevel i u) := fun u => by
    have := (denseRange_toCompletedLevel hE σ' j).equalizer (T1 (σ.toCompletedLevel i u)).continuous (T2 (σ.toCompletedLevel i u)).continuous
      (funext fun v => h u v)
    exact DFunLike.coe_injective this
  have := (denseRange_toCompletedLevel hE σ i).equalizer T1.continuous T2.continuous (funext fun u => h1 u)
  exact DFunLike.coe_injective this

theorem bilinearExtension_sub_sub_smul (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q1 Q2 Q3 : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (c : ℝ) (h1 : σ.IsBoundedBilinear σ' σ'' i j k Q1)
    (h2 : σ.IsBoundedBilinear σ' σ'' i j k Q2) (h3 : σ.IsBoundedBilinear σ' σ'' i j k Q3)
    (h4 : σ.IsBoundedBilinear σ' σ'' i j k (Q1 - Q2 - c • Q3)) :
    σ.bilinearExtension σ' σ'' i j k Q1 - σ.bilinearExtension σ' σ'' i j k Q2 - c • σ.bilinearExtension σ' σ'' i j k Q3 =
      σ.bilinearExtension σ' σ'' i j k (Q1 - Q2 - c • Q3) := by
  refine bilinear_ext_toCompletedLevel hE _ _ fun u v => ?_
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h1 u v, bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h2 u v,
    bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h3 u v, bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h4 u v]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
end

theorem contDiff_of_hasDerivAt_succ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℕ → ℝ → F)
    (h : ∀ n t, HasDerivAt (g n) (g (n + 1) t) t) : ContDiff ℝ ∞ (g 0) := by
  have key : ∀ N : ℕ, ∀ n, ContDiff ℝ N (g n) := by
    intro N
    induction N with
    | zero => intro n; exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (h n t).continuousAt)
    | succ N ih =>
      intro n
      have hd : deriv (g n) = g (n + 1) := funext fun t => (h n t).deriv
      rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv, hd]
      exact ⟨fun t => (h n t).differentiableAt, fun h' => absurd h' (by simp), ih (n + 1)⟩
  exact contDiff_infty.mpr fun N => key N 0

theorem hasDerivAt_of_norm_sub_le_sq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (f' : F)
    (t C : ℝ) (hb : ∀ h : ℝ, |h| ≤ 1 → ‖f (t + h) - f t - h • f'‖ ≤ C * h ^ 2) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
  have hh' : |h| ≤ 1 := by simpa [Real.dist_eq] using hh
  rw [norm_pow, Real.norm_eq_abs, sq_abs]
  exact hb h hh'

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem hasDerivAt_bilinearExtension_bilinearSectionMap (hE : ContinuousExtensionProperties) (hJ : LocalJetEstimates) (hC : ChartJetNormBound) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    (hσ'' : IsEquivalentToCoordinateNorm σ'') (K : CompactShrinking 𝒜) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m)
    {Bc : ℝ → 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')} (hB : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc)
    (hBdd : ∀ s, σ.IsBoundedBilinear σ' σ'' m j j (bilinearSectionMap hB hg s))
    (hBdd' : ∀ s, σ.IsBoundedBilinear σ' σ'' m j j (bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) s)) (t : ℝ) :
    HasDerivAt (fun s => σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hB hg s))
      (σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t)) t := by
  obtain ⟨C0, hC00, hkey⟩ := exists_levelNorm_bilinear_le (κ'' := κ'') hJ hC hκ hκ' hσ hσ' hσ'' K hm hj
  obtain ⟨c0, hc00, hjet⟩ := exists_norm_iteratedFDeriv_sub_timeDeriv_le_sq hB K t j
  refine hasDerivAt_of_norm_sub_le_sq _ _ t (C0 * c0) fun h hh => ?_
  have hR : IsPointwiseBilinearRepresentedBy (bilinearSectionMap hB hg (t + h) - bilinearSectionMap hB hg t - h • bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t) (fun a y => Bc (t + h) a y - Bc t a y - h • timeDeriv Bc t a y) := by
    intro u v a x hx
    simp [bilinearSectionMap_apply_of_mem hB hg _ u v hx, bilinearSectionMap_apply_of_mem hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t u v hx]
  have hD : ∀ a, ContDiffOn ℝ ∞ (fun y => Bc (t + h) a y - Bc t a y - h • timeDeriv Bc t a y) (𝒜.chartTarget a) :=
    fun a => ((hB.contDiffOn_timeSlice (t + h) a).sub (hB.contDiffOn_timeSlice t a)).sub ((hB.isJointlySmooth_timeDeriv.contDiffOn_timeSlice t a).const_smul h)
  have hRb := hkey (bilinearSectionMap hB hg (t + h) - bilinearSectionMap hB hg t - h • bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t) _ (c0 * h ^ 2) hD hR (by positivity) fun a x hx i hi => hjet h hh a x hx i hi
  have hRB : σ.IsBoundedBilinear σ' σ'' m j j (bilinearSectionMap hB hg (t + h) - bilinearSectionMap hB hg t - h • bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t) := ⟨C0 * (c0 * h ^ 2), hRb⟩
  have heq : σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hB hg (t + h)) - σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hB hg t) -
      h • σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t) = σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hB hg (t + h) - bilinearSectionMap hB hg t - h • bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t) := by
    exact bilinearExtension_sub_sub_smul hE σ σ' σ'' m j j _ _ _ h (hBdd (t + h)) (hBdd t) (hBdd' t) hRB
  rw [heq]
  exact (norm_bilinearExtension_le hE σ σ' σ'' m j j (bilinearSectionMap hB hg (t + h) - bilinearSectionMap hB hg t - h • bilinearSectionMap hB.isJointlySmooth_timeDeriv (bilinearPreservesSections_timeDeriv hB hg) t) _ (by positivity) hRb).trans_eq (by ring)

theorem hasDerivAt_toCompletedLevel_sectionPath (hE : ContinuousExtensionProperties) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜) (k : ℕ)
    {F : ℝ → 𝒜.LocalFamily W} (hF : IsJointlySmooth F) (hg : IsSectionAtEachTime κ F) (t : ℝ) :
    HasDerivAt (fun s => σ.toCompletedLevel k (sectionPath hF hg s)) (σ.toCompletedLevel k (sectionPath hF.isJointlySmooth_timeDeriv (isSectionAtEachTime_timeDeriv hF hg) t)) t := by
  obtain ⟨C0, hC00, hks⟩ := exists_levelNorm_le_of_iteratedFDeriv_le hσ K k
  obtain ⟨c0, hc00, hjet⟩ := exists_norm_iteratedFDeriv_sub_timeDeriv_le_sq hF K t k
  refine hasDerivAt_of_norm_sub_le_sq _ _ t (C0 * c0) fun h hh => ?_
  set w := sectionPath hF hg (t + h) - sectionPath hF hg t - h • sectionPath hF.isJointlySmooth_timeDeriv (isSectionAtEachTime_timeDeriv hF hg) t with hw
  have hw' : ∀ a, ∀ x ∈ K.compactPiece a, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (w.1 a) x‖ ≤ c0 * h ^ 2 := by
    intro a x hx i hi
    have heq : w.1 a =ᶠ[𝓝 x] fun y => F (t + h) a y - F t a y - h • timeDeriv F t a y :=
      Filter.eventually_of_mem ((isOpen_chartTarget a).mem_nhds (K.subset_chartTarget a hx)) fun y hy => by
        simp [w, sectionPath_apply_of_mem hF hg _ hy, sectionPath_apply_of_mem hF.isJointlySmooth_timeDeriv (isSectionAtEachTime_timeDeriv hF hg) t hy]
    rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hjet h hh a x hx i hi
  have e : σ.toCompletedLevel k (sectionPath hF hg (t + h)) - σ.toCompletedLevel k (sectionPath hF hg t) -
      h • σ.toCompletedLevel k (sectionPath hF.isJointlySmooth_timeDeriv (isSectionAtEachTime_timeDeriv hF hg) t) = σ.toCompletedLevel k w := by
    simp only [w, map_sub, map_smul]
  rw [e, norm_toCompletedLevel hE]
  exact (hks w _ (by positivity) hw').trans_eq (by ring)
end

end SectionAndBilinearPaths
end MonopoleEquations
