import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace ClutchingConstruction
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ}

theorem chartTarget_eq_univ (T : InversionChartPair X) (a : Fin 2) : T.toFiniteAtlas.chartTarget a = Set.univ := T.chart_target_eq_univ a

theorem chart_symm_mem_source (T : InversionChartPair X) (a : Fin 2) (y : RealFourSpace) : (T.chart a).symm y ∈ (T.chart a).source :=
  (T.chart a).map_target (by rw [T.chart_target_eq_univ a]; trivial)

theorem overlap_eq_compl_zero_of_ne (T : InversionChartPair X) {a b : Fin 2} (h : a ≠ b) : T.toFiniteAtlas.overlap a b = {0}ᶜ := by
  ext y
  show y ∈ (T.chart a).target ∩ (T.chart a).symm ⁻¹' (T.chart b).source ↔ _
  rw [T.chart_target_eq_univ a, Set.mem_inter_iff, Set.mem_preimage, T.symm_mem_source_iff_ne_zero a b h]
  simp

theorem overlap_self (T : InversionChartPair X) (a : Fin 2) : T.toFiniteAtlas.overlap a a = Set.univ := by
  ext y
  show y ∈ (T.chart a).target ∩ (T.chart a).symm ⁻¹' (T.chart a).source ↔ _
  rw [T.chart_target_eq_univ a]
  simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage, true_and, iff_true]
  exact chart_symm_mem_source T a y

theorem transition_self (T : InversionChartPair X) (a : Fin 2) : T.toFiniteAtlas.transition a a = id := by
  funext y
  show (T.chart a) ((T.chart a).symm y) = y
  exact (T.chart a).right_inv (by rw [T.chart_target_eq_univ a]; trivial)

theorem transition_apply_of_ne (T : InversionChartPair X) {a b : Fin 2} (h : a ≠ b) {y : RealFourSpace} (hy : y ≠ 0) :
    T.toFiniteAtlas.transition a b y = quaternionNegInv y := T.transition_eq_quaternionNegInv a b h y hy

theorem isOpen_overlap (T : InversionChartPair X) (a b : Fin 2) : IsOpen (T.toFiniteAtlas.overlap a b) := by
  by_cases h : a = b
  · subst h; rw [overlap_self]; exact isOpen_univ
  · rw [overlap_eq_compl_zero_of_ne T h]; exact isOpen_compl_singleton

theorem single_zero_one_ne_zero : (EuclideanSpace.single 0 1 : RealFourSpace) ≠ 0 := by
  intro h
  have := congrArg (fun v : RealFourSpace => v 0) h
  simp at this

theorem connectedSpace (T : InversionChartPair X) : ConnectedSpace X := by
  have hS : ∀ a, IsPreconnected (T.chart a).source := fun a => by
    have h1 : (T.chart a).source = (T.chart a).symm '' Set.univ := by
      rw [← T.chart_target_eq_univ a, (T.chart a).symm_image_target_eq_source]
    rw [h1]
    exact isPreconnected_univ.image _ (by rw [← T.chart_target_eq_univ a]; exact (T.chart a).continuousOn_symm)
  have hU : (Set.univ : Set X) = (T.chart 0).source ∪ (T.chart 1).source := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, true_iff]
    obtain ⟨a, ha⟩ := T.exists_mem_chart_source p
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr ha
  set p := (T.chart 0).symm (EuclideanSpace.single 0 1)
  have hp0 : p ∈ (T.chart 0).source := chart_symm_mem_source T 0 _
  have hp1 : p ∈ (T.chart 1).source := (T.symm_mem_source_iff_ne_zero 0 1 (by decide) _).2 single_zero_one_ne_zero
  exact { isPreconnected_univ := by rw [hU]; exact (hS 0).union p hp0 hp1 (hS 1)
          toNonempty := ⟨p⟩ }

theorem toQuaternion_quaternionNegInv (hM : ConstantCurvatureModels) (y : RealFourSpace) : toQuaternion (quaternionNegInv y) = -(toQuaternion y)⁻¹ := hM.toQuaternion_ofQuaternion.1 _

theorem toQuaternion_ne_zero (hM : ConstantCurvatureModels) {y : RealFourSpace} (hy : y ≠ 0) : toQuaternion y ≠ 0 := by
  intro h; apply hy
  rw [← norm_eq_zero, ← hM.toQuaternion_ofQuaternion.2.2.1, h, norm_zero]

theorem norm_quaternionNegInv (hM : ConstantCurvatureModels) (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := by
  rw [← hM.toQuaternion_ofQuaternion.2.2.1, toQuaternion_quaternionNegInv hM, norm_neg, norm_inv, hM.toQuaternion_ofQuaternion.2.2.1]

theorem quaternionNegInv_ne_zero (hM : ConstantCurvatureModels) {y : RealFourSpace} (hy : y ≠ 0) : quaternionNegInv y ≠ 0 := by
  intro h
  have := norm_quaternionNegInv hM y
  rw [h, norm_zero] at this
  exact hy (norm_eq_zero.1 (inv_eq_zero.1 this.symm))

theorem quaternionNegInv_quaternionNegInv (hM : ConstantCurvatureModels) (y : RealFourSpace) : quaternionNegInv (quaternionNegInv y) = y := by
  unfold quaternionNegInv
  rw [hM.toQuaternion_ofQuaternion.1, neg_inv, neg_neg, inv_inv, hM.toQuaternion_ofQuaternion.2.1]

theorem contDiffOn_quaternionNegInv (hM : ConstantCurvatureModels) : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ :=
  (hM.isTransition_inversion (r := 0) (s := 0) (g := fun _ => 1) contDiffOn_const
    (fun _ _ => one_mem _)).isLocalIsometry.contDiffOn

theorem leftRightMulCLM_neg_neg (hM : ConstantCurvatureModels) (p q : ℍ) : leftRightMulCLM (-p) (-q) = leftRightMulCLM p q := by
  ext1 y
  rw [← hM.toQuaternion_ofQuaternion.2.1 (leftRightMulCLM (-p) (-q) y), ← hM.toQuaternion_ofQuaternion.2.1 (leftRightMulCLM p q y), hM.toQuaternion_ofQuaternion.2.2.2.1,
    hM.toQuaternion_ofQuaternion.2.2.2.1, star_neg, neg_mul, mul_neg, neg_mul, neg_neg]

theorem leftRightMulCLM_one_one (hM : ConstantCurvatureModels) : leftRightMulCLM 1 1 = 1 := by
  ext1 y
  rw [← hM.toQuaternion_ofQuaternion.2.1 (leftRightMulCLM 1 1 y), hM.toQuaternion_ofQuaternion.2.2.2.1, star_one, one_mul, mul_one,
    hM.toQuaternion_ofQuaternion.2.1]
  rfl

theorem quaternion_star_smul (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨quaternion_star_smul⟩

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s) :=
  (starL' ℝ : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s).contDiff

theorem eq_zero_one_or_eq_one_zero_of_ne {a b : Fin 2} (h : a ≠ b) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem isTransition_congr {e e' : Frame} {U U' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} {k k' : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (hU : IsOpen U) (hψ : Set.EqOn ψ' ψ U)
    (hO : ∀ x ∈ U, SpinGaugeMonoid.frameChange k' x = SpinGaugeMonoid.frameChange k x) (hk : ContDiffOn ℝ ∞ k' U)
    (hu : ∀ x ∈ U, k' x ∈ unitary (SpinGaugeMonoid r s)) : IsTransition e U e' U' ψ' k' where
  isLocalIsometry :=
    { source_smoothOn := h.isLocalIsometry.source_smoothOn
      target_smoothOn := h.isLocalIsometry.target_smoothOn
      contDiffOn := h.isLocalIsometry.contDiffOn.congr hψ
      mapsTo := fun x hx => by rw [hψ hx]; exact h.isLocalIsometry.mapsTo hx
      norm_frameChange_apply := fun x hx v => by rw [hO x hx]; exact h.isLocalIsometry.norm_frameChange_apply x hx v
      fderiv_comp_frame_eq := fun x hx => by
        have hev : ψ' =ᶠ[𝓝 x] ψ := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hψ
        rw [hev.fderiv_eq, hψ hx, hO x hx]; exact h.isLocalIsometry.fderiv_comp_frame_eq x hx }
  contDiffOn := hk
  mem_unitary := hu

theorem isTransition_id (hM : ConstantCurvatureModels) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) :
    IsTransition (r := r) (s := s) e U e U id (fun _ => 1) where
  isLocalIsometry :=
    { source_smoothOn := he
      target_smoothOn := he
      contDiffOn := contDiffOn_id
      mapsTo := fun _ hx => hx
      norm_frameChange_apply := fun x _ v => by simp [SpinGaugeMonoid.frameChange, leftRightMulCLM_one_one hM]
      fderiv_comp_frame_eq := fun x _ => by
        rw [fderiv_id]
        ext v
        simp [SpinGaugeMonoid.frameChange, leftRightMulCLM_one_one hM] }
  contDiffOn := contDiffOn_const
  mem_unitary := fun _ _ => one_mem _

def inversionTransition (h : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) : SpinGaugeMonoid r s := (‖y‖⁻¹ • toQuaternion y, ‖y‖⁻¹ • star (toQuaternion y), h y)
def kernelSign : SpinGaugeMonoid r s := (-1, -1, 1)

theorem clutchingTransition_self (g : RealFourSpace → GaugeAmbientAlgebra r s) (a : Fin 2) : clutchingCocycle g a a = fun _ => 1 := by
  fin_cases a <;> rfl

theorem clutchingTransition_one_zero (g : RealFourSpace → GaugeAmbientAlgebra r s) :
    clutchingCocycle g 1 0 = fun y => kernelSign * inversionTransition (fun y => star (g (quaternionNegInv y))) y := by
  funext y
  simp [clutchingCocycle, inversionTransition, kernelSign]

theorem frameChange_kernelSign_mul (hM : ConstantCurvatureModels) (k : RealFourSpace → SpinGaugeMonoid r s) (x : RealFourSpace) :
    SpinGaugeMonoid.frameChange (fun y => kernelSign * k y) x = SpinGaugeMonoid.frameChange k x := by
  simp only [SpinGaugeMonoid.frameChange, kernelSign, Prod.fst_mul, Prod.snd_mul, neg_one_mul, star_neg]
  exact leftRightMulCLM_neg_neg hM _ _

theorem kernelSign_mem_unitary : (kernelSign : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff]
  simp [kernelSign, Prod.ext_iff]

variable {g : RealFourSpace → GaugeAmbientAlgebra r s}

theorem isTransition_clutchingTransition (hM : ConstantCurvatureModels) (hg : IsClutchingMap g) (T : InversionChartPair X) (a b : Fin 2) :
    IsTransition Frame.stereographicSphere (T.toFiniteAtlas.overlap a b) Frame.stereographicSphere (T.toFiniteAtlas.chartTarget b) (T.toFiniteAtlas.transition a b) (clutchingCocycle g a b) := by
  rw [chartTarget_eq_univ T]
  by_cases h : a = b
  · subst h
    rw [overlap_self, transition_self, clutchingTransition_self]
    exact isTransition_id hM hM.stereographicSphere_hasConstSectionalCurvature_one.1
  · rw [overlap_eq_compl_zero_of_ne T h]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := eq_zero_one_or_eq_one_zero_of_ne h
    · have h1 := hM.isTransition_inversion hg.1 hg.2
      exact isTransition_congr h1 isOpen_compl_singleton (fun y hy => transition_apply_of_ne T h hy) (fun _ _ => rfl)
        h1.contDiffOn h1.mem_unitary
    · have hg' : ContDiffOn ℝ ∞ (fun y => star (g (quaternionNegInv y))) {0}ᶜ :=
        contDiff_star.comp_contDiffOn (hg.1.comp (contDiffOn_quaternionNegInv hM) (fun y hy => quaternionNegInv_ne_zero hM hy))
      have h1 := hM.isTransition_inversion hg' (fun y hy => Unitary.star_mem (hg.2 _ (quaternionNegInv_ne_zero hM hy)))
      rw [clutchingTransition_one_zero]
      exact isTransition_congr h1 isOpen_compl_singleton (fun y hy => transition_apply_of_ne T h hy)
        (fun x _ => frameChange_kernelSign_mul hM _ x) (contDiffOn_const.mul h1.contDiffOn)
        (fun x hx => mul_mem kernelSign_mem_unitary (h1.mem_unitary x hx))

theorem inv_smul_mul_smul_eq_one_of_mul_eq_one {n : ℝ} (hn : n ≠ 0) {A B : ℍ} (h : A * B = 1) : (n⁻¹ • A) * (n • B) = 1 := by
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hn, h, one_smul]

theorem clutchingTransition_mul_quaternionNegInv_eq_one (hM : ConstantCurvatureModels) (hg : IsClutchingMap g) {a b : Fin 2} (h : a ≠ b) {x : RealFourSpace} (hx : x ≠ 0) :
    clutchingCocycle g a b x * clutchingCocycle g b a (quaternionNegInv x) = 1 := by
  have hQ := toQuaternion_ne_zero hM hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : toQuaternion x * (toQuaternion x)⁻¹ = 1 := mul_inv_cancel₀ hQ
  have h2 : star (toQuaternion x) * star (toQuaternion x)⁻¹ = 1 := by
    rw [← star_mul, inv_mul_cancel₀ hQ, star_one]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := eq_zero_one_or_eq_one_zero_of_ne h
  · simp only [clutchingCocycle, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_quaternionNegInv hM, toQuaternion_quaternionNegInv hM, quaternionNegInv_quaternionNegInv hM, Prod.mk_mul_mk, Prod.ext_iff, Prod.fst_one,
      Prod.snd_one, inv_inv, smul_neg, neg_neg, star_neg]
    exact ⟨inv_smul_mul_smul_eq_one_of_mul_eq_one hn h1, inv_smul_mul_smul_eq_one_of_mul_eq_one hn h2, Prod.ext_iff.1 (Unitary.mul_star_self_of_mem (hg.2 x hx))⟩
  · simp only [clutchingCocycle, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_quaternionNegInv hM, toQuaternion_quaternionNegInv hM, Prod.mk_mul_mk, Prod.ext_iff, Prod.fst_one,
      Prod.snd_one, inv_inv, smul_neg, neg_mul_neg, star_neg]
    exact ⟨inv_smul_mul_smul_eq_one_of_mul_eq_one hn h1, inv_smul_mul_smul_eq_one_of_mul_eq_one hn h2, Prod.ext_iff.1 (Unitary.star_mul_self_of_mem (hg.2 _ (quaternionNegInv_ne_zero hM hx)))⟩

theorem clutchingTransition_cocycle (hM : ConstantCurvatureModels) (hg : IsClutchingMap g) (T : InversionChartPair X) (a b c : Fin 2) (x : RealFourSpace)
    (hx : x ∈ T.toFiniteAtlas.overlap a b ∩ T.toFiniteAtlas.overlap a c) :
    clutchingCocycle g a b x * clutchingCocycle g b c (T.toFiniteAtlas.transition a b x) = clutchingCocycle g a c x := by
  by_cases hab : a = b
  · subst hab; rw [transition_self, clutchingTransition_self]; simp
  by_cases hbc : b = c
  · subst hbc; rw [clutchingTransition_self]; simp
  have hca : c = a := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  subst hca
  have hx0 : x ≠ 0 := by have := hx.1; rw [overlap_eq_compl_zero_of_ne T hab] at this; exact this
  rw [transition_apply_of_ne T hab hx0, clutchingTransition_mul_quaternionNegInv_eq_one hM hg hab hx0, clutchingTransition_self]

def clutchedBundle {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hM : ConstantCurvatureModels)
    (hT : TransitionGroupoidLaws) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (T : InversionChartPair X) (hg : IsClutchingMap g) :
    LiftedPrincipalBundle P T.toFiniteAtlas where
  liftedTransition := clutchingCocycle g
  contDiffOn_liftedTransition a b := (isTransition_clutchingTransition hM hg T a b).contDiffOn
  liftedTransition_mem_unitary a b := (isTransition_clutchingTransition hM hg T a b).mem_unitary
  exists_isIneffectiveCentral_mul_eq a b c x hx := ⟨1, (hT.isIneffectiveCentral_group hP).1,
    Filter.eventually_of_mem (((isOpen_overlap T a b).inter (isOpen_overlap T a c)).mem_nhds hx) fun y hy => by
      rw [one_mul]; exact clutchingTransition_cocycle hM hg T a b c y hy⟩

end ClutchingConstruction

open ClutchingConstruction in
theorem clutchedBundleHasRoundMetric [Fact ConstantCurvatureModels] [Fact TransitionGroupoidLaws] : ClutchedBundleHasRoundMetric := by
  intro X _ _ r s V _ _ P T g hP hg
  have hM : ConstantCurvatureModels := Fact.out
  have hT : TransitionGroupoidLaws := Fact.out
  refine ⟨fun a => chartTarget_eq_univ T a, fun a b h => overlap_eq_compl_zero_of_ne T h, connectedSpace T, clutchedBundle hM hT P hP T hg, rfl, ?_,
    ⟨fun _ => Frame.stereographicSphere, fun a => by convert hM.stereographicSphere_hasConstSectionalCurvature_one.1; exact chartTarget_eq_univ T a,
      fun a b => isTransition_clutchingTransition hM hg T a b⟩, fun a => rfl⟩
  intro a b c x hx
  exact ⟨1, rfl, by rw [one_mul]; exact clutchingTransition_cocycle hM hg T a b c x hx⟩

instance instFactClutchedBundleHasRoundMetric [Fact ConstantCurvatureModels] [Fact TransitionGroupoidLaws] :
    Fact ClutchedBundleHasRoundMetric := ⟨clutchedBundleHasRoundMetric⟩

end MonopoleEquations
