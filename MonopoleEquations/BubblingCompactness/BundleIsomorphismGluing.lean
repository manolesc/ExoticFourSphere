import MonopoleEquations.BubblingCompactness.BundleTransitionCocycleDefect
open scoped ContDiff Topology Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BundleIsomorphismGluing

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem contDiffOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (h : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => star (g x)) U :=
  (starCLM r s).contDiff.comp_contDiffOn h

theorem isSmoothUnitaryOn_gaugePart_liftedTransition (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) (𝒜.overlap a b) :=
  ⟨(B.contDiffOn_liftedTransition a b).snd.snd, fun x hx => gaugePart_mem_unitary (B.liftedTransition_mem_unitary a b x hx)⟩

theorem isIsoOver_comp {B₁ B₂ B₃ : LiftedPrincipalBundle P 𝒜} {Ω Ω' : Set X} {g h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hg : IsIsoOver B₁ B₂ Ω g) (hh : IsIsoOver B₂ B₃ Ω' h) :
    IsIsoOver B₁ B₃ (Ω ∩ Ω') fun a x => h a x * g a x := by
  refine ⟨fun a => ⟨?_, fun x hx => ?_⟩, fun a b x hx => ?_⟩
  · exact ((hh.isSmoothUnitaryOn a).contDiffOn.mono (chartTargetOver_mono inter_subset_right a)).mul
      ((hg.isSmoothUnitaryOn a).contDiffOn.mono (chartTargetOver_mono inter_subset_left a))
  · exact mul_mem ((hh.isSmoothUnitaryOn a).mem_unitary x (chartTargetOver_mono inter_subset_right a hx))
      ((hg.isSmoothUnitaryOn a).mem_unitary x (chartTargetOver_mono inter_subset_left a hx))
  · have h1 := hg.intertwines_transition a b x ⟨hx.1, chartTargetOver_mono inter_subset_left a hx.2⟩
    have h2 := hh.intertwines_transition a b x ⟨hx.1, chartTargetOver_mono inter_subset_right a hx.2⟩
    show h a x * g a x * _ = _ * (h b _ * g b _)
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

theorem isIsoOver_star {B₁ B₂ : LiftedPrincipalBundle P 𝒜} {Ω : Set X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : IsIsoOver B₁ B₂ Ω g) :
    IsIsoOver B₂ B₁ Ω fun a x => star (g a x) := by
  refine ⟨fun a => ⟨contDiffOn_star (hg.isSmoothUnitaryOn a).contDiffOn, fun x hx => Unitary.star_mem ((hg.isSmoothUnitaryOn a).mem_unitary x hx)⟩,
    fun a b x hx => ?_⟩
  have h := hg.intertwines_transition a b x hx
  have ua := (hg.isSmoothUnitaryOn a).mem_unitary x hx.2
  have ub := (hg.isSmoothUnitaryOn b).mem_unitary _ (transition_mem_chartTargetOver hx.1 hx.2.2)
  show star (g a x) * _ = _ * star (g b _)
  calc star (g a x) * SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x
      = star (g a x) * SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * (g b (𝒜.transition a b x) * star (g b (𝒜.transition a b x))) := by
        rw [Unitary.mul_star_self_of_mem ub, mul_one]
    _ = star (g a x) * (SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * g b (𝒜.transition a b x)) * star (g b (𝒜.transition a b x)) := by
        simp only [mul_assoc]
    _ = star (g a x) * (g a x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x) * star (g b (𝒜.transition a b x)) := by rw [h]
    _ = SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x * star (g b (𝒜.transition a b x)) := by
        rw [← mul_assoc (star (g a x)), Unitary.star_mul_self_of_mem ua, one_mul]

theorem hasSameSpinAndCocycleDefect_of_isIsoOver_compl_finite (hA : 𝒜.IsAdmissible) {B₁ B₂ : LiftedPrincipalBundle P 𝒜} {S : Set X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hS : S.Finite) (hs : ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B₂.liftedTransition a b x).1 = (B₁.liftedTransition a b x).1 ∧
      (B₂.liftedTransition a b x).2.1 = (B₁.liftedTransition a b x).2.1) (hg : IsIsoOver B₁ B₂ Sᶜ g) : HasSameSpinAndCocycleDefect B₁ B₂ := by
  refine ⟨hs, fun a b c x hx => ?_⟩
  obtain ⟨z1, hz1, e1⟩ := B₁.exists_isIneffectiveCentral_mul_eq a b c x hx
  obtain ⟨z2, hz2, e2⟩ := B₂.exists_isIneffectiveCentral_mul_eq a b c x hx
  have d1 : B₁.liftedTransition a b x * B₁.liftedTransition b c (𝒜.transition a b x) * star (B₁.liftedTransition a c x) = z1 := by
    rw [e1.self_of_nhds, mul_assoc, Unitary.mul_star_self_of_mem (B₁.liftedTransition_mem_unitary a c x hx.2), mul_one]
  have d2 : B₂.liftedTransition a b x * B₂.liftedTransition b c (𝒜.transition a b x) * star (B₂.liftedTransition a c x) = z2 := by
    rw [e2.self_of_nhds, mul_assoc, Unitary.mul_star_self_of_mem (B₂.liftedTransition_mem_unitary a c x hx.2), mul_one]
  rw [d1, d2]
  have hdense : Dense (((𝒜.chart a) '' S)ᶜ) := (hS.image _).countable.dense_compl ℝ
  have n1 : ∀ᶠ y in 𝓝 x, y ∈ 𝒜.overlap a b := (hA.isOpen_overlap a b).mem_nhds hx.1
  have n2 : ∀ᶠ y in 𝓝 x, y ∈ 𝒜.overlap a c := (hA.isOpen_overlap a c).mem_nhds hx.2
  obtain ⟨y, hyS, hy1, hy2, f1, f2⟩ := hdense.inter_nhds_nonempty (n1.and (n2.and (e1.and e2)))
  have hyΩ : (𝒜.chart a).symm y ∈ Sᶜ := fun h => hyS ⟨_, h, (𝒜.chart a).right_inv hy1.1⟩
  have ia := gaugeOnlyElement_mul_eq_mul_gaugeOnlyElement (hs a b y hy1).1 (hs a b y hy1).2 (hg.intertwines_transition a b y ⟨hy1, hy1.1, hyΩ⟩)
  have hw : 𝒜.transition a b y ∈ 𝒜.chartTargetOver Sᶜ b := transition_mem_chartTargetOver hy1 hyΩ
  have hwo : 𝒜.transition a b y ∈ 𝒜.overlap b c := transition_mem_overlap hy1 hy2
  have ib := gaugeOnlyElement_mul_eq_mul_gaugeOnlyElement (hs b c _ hwo).1 (hs b c _ hwo).2 (hg.intertwines_transition b c _ ⟨hwo, hw⟩)
  rw [transition_transition hy1] at ib
  have ic := gaugeOnlyElement_mul_eq_mul_gaugeOnlyElement (hs a c y hy2).1 (hs a c y hy2).2 (hg.intertwines_transition a c y ⟨hy2, hy2.1, hyΩ⟩)
  exact (central_defect_eq_of_intertwining hz1.2.1 (gaugeOnlyElement_mem_unitary ((hg.isSmoothUnitaryOn c).mem_unitary _ (transition_mem_chartTargetOver hy2 hyΩ))) (B₂.liftedTransition_mem_unitary a c y hy2)
    f1 f2 ia ib ic).symm

section
variable (B₁ B₂ : LiftedPrincipalBundle P 𝒜) {J : Type} (a : J → Fin 𝒜.numCharts) (O : J → Set X) (u : J → RealFourSpace → GaugeAmbientAlgebra r s)

def localGluingPiece (j : J) (b : Fin 𝒜.numCharts) (x : RealFourSpace) : GaugeAmbientAlgebra r s :=
  SpinGaugeMonoid.gaugePart (B₂.liftedTransition b (a j)) x * u j (𝒜.transition b (a j) x) * star (SpinGaugeMonoid.gaugePart (B₁.liftedTransition b (a j)) x)

open Classical in
def gluedIsomorphism (b : Fin 𝒜.numCharts) (x : RealFourSpace) : GaugeAmbientAlgebra r s :=
  if h : ∃ j, (𝒜.chart b).symm x ∈ O j then localGluingPiece B₁ B₂ a u h.choose b x else 0

structure GluingData : Prop where
  hasSameSpinAndCocycleDefect : HasSameSpinAndCocycleDefect B₁ B₂
  subset_chart_source : ∀ j, O j ⊆ (𝒜.chart (a j)).source
  mul_transition_eq : ∀ i j, ∀ x ∈ 𝒜.chartTargetOver (O i ∩ O j) (a i), u i x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition (a i) (a j)) x =
    SpinGaugeMonoid.gaugePart (B₂.liftedTransition (a i) (a j)) x * u j (𝒜.transition (a i) (a j) x)

variable {B₁ B₂ a O u}

theorem localGluingPiece_eq_of_mem (D : GluingData B₁ B₂ a O u) {i j : J} {b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b)
    (hi : (𝒜.chart b).symm x ∈ O i) (hj : (𝒜.chart b).symm x ∈ O j) :
    localGluingPiece B₁ B₂ a u i b x = localGluingPiece B₁ B₂ a u j b x := by
  have ho : x ∈ 𝒜.overlap b (a i) := ⟨hx, D.subset_chart_source i hi⟩
  have ho' : x ∈ 𝒜.overlap b (a j) := ⟨hx, D.subset_chart_source j hj⟩
  obtain ⟨z, hz, e1, e2⟩ := exists_common_cocycleDefect D.hasSameSpinAndCocycleDefect ho ho'
  have hc := D.mul_transition_eq i j _ (transition_mem_chartTargetOver ho ⟨hi, hj⟩)
  rw [transition_transition ho] at hc
  have e1' : SpinGaugeMonoid.gaugePart (B₁.liftedTransition b (a i)) x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition (a i) (a j)) (𝒜.transition b (a i) x) =
      z.2.2 * SpinGaugeMonoid.gaugePart (B₁.liftedTransition b (a j)) x := congrArg (fun w : SpinGaugeMonoid r s => w.2.2) e1
  have e2' : SpinGaugeMonoid.gaugePart (B₂.liftedTransition b (a i)) x * SpinGaugeMonoid.gaugePart (B₂.liftedTransition (a i) (a j)) (𝒜.transition b (a i) x) =
      z.2.2 * SpinGaugeMonoid.gaugePart (B₂.liftedTransition b (a j)) x := congrArg (fun w : SpinGaugeMonoid r s => w.2.2) e2
  unfold localGluingPiece
  exact mul_mul_star_eq_of_cocycle_of_intertwining (gaugePart_mem_unitary hz.1) (gaugePart_mul_comm_of_central hz.2.1) (gaugePart_mem_unitary (B₁.liftedTransition_mem_unitary _ _ _ (transition_mem_overlap ho ho'))) e1' e2' hc

theorem gluedIsomorphism_eq_localGluingPiece (D : GluingData B₁ B₂ a O u) {j : J} {b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b)
    (hj : (𝒜.chart b).symm x ∈ O j) : gluedIsomorphism B₁ B₂ a O u b x = localGluingPiece B₁ B₂ a u j b x := by
  have h : ∃ j, (𝒜.chart b).symm x ∈ O j := ⟨j, hj⟩
  rw [gluedIsomorphism, dif_pos h]
  exact localGluingPiece_eq_of_mem D hx h.choose_spec hj

theorem isSmoothUnitaryOn_localGluingPiece (hA : 𝒜.IsAdmissible) (D : GluingData B₁ B₂ a O u) (hu : ∀ j, IsSmoothUnitaryOn (u j) (𝒜.chartTargetOver (O j) (a j)))
    (j : J) (b : Fin 𝒜.numCharts) : IsSmoothUnitaryOn (localGluingPiece B₁ B₂ a u j b) (𝒜.chartTargetOver (O j) b) := by
  have hsub : 𝒜.chartTargetOver (O j) b ⊆ 𝒜.overlap b (a j) := fun x hx => ⟨hx.1, D.subset_chart_source j hx.2⟩
  have hmap : MapsTo (𝒜.transition b (a j)) (𝒜.chartTargetOver (O j) b) (𝒜.chartTargetOver (O j) (a j)) :=
    fun x hx => transition_mem_chartTargetOver (hsub hx) hx.2
  refine ⟨?_, fun x hx => ?_⟩
  · exact (((isSmoothUnitaryOn_gaugePart_liftedTransition B₂ b (a j)).contDiffOn.mono hsub).mul
      ((hu j).contDiffOn.comp ((hA.contDiffOn_transition b (a j)).mono hsub) hmap)).mul
      (contDiffOn_star ((isSmoothUnitaryOn_gaugePart_liftedTransition B₁ b (a j)).contDiffOn.mono hsub))
  · exact mul_mem (mul_mem ((isSmoothUnitaryOn_gaugePart_liftedTransition B₂ b (a j)).mem_unitary x (hsub hx)) ((hu j).mem_unitary _ (hmap hx)))
      (Unitary.star_mem ((isSmoothUnitaryOn_gaugePart_liftedTransition B₁ b (a j)).mem_unitary x (hsub hx)))

theorem isIsoOver_gluedIsomorphism (hA : 𝒜.IsAdmissible) (D : GluingData B₁ B₂ a O u) (hO : ∀ j, IsOpen (O j))
    (hu : ∀ j, IsSmoothUnitaryOn (u j) (𝒜.chartTargetOver (O j) (a j))) :
    IsIsoOver B₁ B₂ (⋃ j, O j) (gluedIsomorphism B₁ B₂ a O u) := by
  refine ⟨fun b => ⟨?_, fun x hx => ?_⟩, fun b c x hx => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
    refine ⟨𝒜.chartTargetOver (O j) b, hA.isOpen_chartImage _ (hO j) b, ⟨hx.1, hj⟩, ?_⟩
    exact ((isSmoothUnitaryOn_localGluingPiece hA D hu j b).contDiffOn.mono inter_subset_right).congr
      fun y hy => gluedIsomorphism_eq_localGluingPiece D hy.2.1 hy.2.2
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
    rw [gluedIsomorphism_eq_localGluingPiece D hx.1 hj]
    exact (isSmoothUnitaryOn_localGluingPiece hA D hu j b).mem_unitary x ⟨hx.1, hj⟩
  · obtain ⟨hov, hxU⟩ := hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxU.2
    have ho : x ∈ 𝒜.overlap b (a j) := ⟨hxU.1, D.subset_chart_source j hj⟩
    have hyj : (𝒜.chart c).symm (𝒜.transition b c x) ∈ O j := by rw [chart_symm_transition hov]; exact hj
    rw [gluedIsomorphism_eq_localGluingPiece D hxU.1 hj, gluedIsomorphism_eq_localGluingPiece D (transition_mem_chartTarget hov) hyj]
    obtain ⟨z, hz, e1, e2⟩ := exists_common_cocycleDefect D.hasSameSpinAndCocycleDefect hov ho
    have e1' : SpinGaugeMonoid.gaugePart (B₁.liftedTransition b c) x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition c (a j)) (𝒜.transition b c x) =
        z.2.2 * SpinGaugeMonoid.gaugePart (B₁.liftedTransition b (a j)) x := congrArg (fun w : SpinGaugeMonoid r s => w.2.2) e1
    have e2' : SpinGaugeMonoid.gaugePart (B₂.liftedTransition b c) x * SpinGaugeMonoid.gaugePart (B₂.liftedTransition c (a j)) (𝒜.transition b c x) =
        z.2.2 * SpinGaugeMonoid.gaugePart (B₂.liftedTransition b (a j)) x := congrArg (fun w : SpinGaugeMonoid r s => w.2.2) e2
    unfold localGluingPiece
    rw [transition_transition hov]
    exact mul_mul_star_mul_eq_of_cocycle (gaugePart_mem_unitary hz.1) (gaugePart_mul_comm_of_central hz.2.1) (gaugePart_mem_unitary (B₁.liftedTransition_mem_unitary b c x hov)) e1' e2'

theorem gluedIsomorphism_eqOn (D : GluingData B₁ B₂ a O u) (j : J) :
    EqOn (gluedIsomorphism B₁ B₂ a O u (a j)) (u j) (𝒜.chartTargetOver (O j) (a j)) := by
  intro x hx
  rw [gluedIsomorphism_eq_localGluingPiece D hx.1 hx.2]
  obtain ⟨z, hz, e1, e2⟩ := exists_common_self_transition D.hasSameSpinAndCocycleDefect hx.1
  unfold localGluingPiece
  rw [transition_self hx.1]
  have f1 : SpinGaugeMonoid.gaugePart (B₁.liftedTransition (a j) (a j)) x = z.2.2 := congrArg (fun w : SpinGaugeMonoid r s => w.2.2) e1
  have f2 : SpinGaugeMonoid.gaugePart (B₂.liftedTransition (a j) (a j)) x = z.2.2 := congrArg (fun w : SpinGaugeMonoid r s => w.2.2) e2
  rw [f1, f2]
  exact mul_mul_star_eq_self_of_central_unitary (gaugePart_mem_unitary hz.1) (gaugePart_mul_comm_of_central hz.2.1)
end

end BundleIsomorphismGluing

open BundleIsomorphismGluing in
theorem isoOverProperties [Fact AtlasPropertiesHold] : IsoOverProperties := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B₁ B₂ B₃ _
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  refine ⟨hasSameSpinAndCocycleDefect_refl B₁, hasSameSpinAndCocycleDefect_symm, hasSameSpinAndCocycleDefect_trans, fun _ _ _ _ => isIsoOver_comp, fun _ _ => isIsoOver_star,
    fun S g hS hs hg => hasSameSpinAndCocycleDefect_of_isIsoOver_compl_finite hA hS hs hg, ?_⟩
  intro hs Ω J a O u hj hΩ hc
  subst hΩ
  have D : GluingData B₁ B₂ a O u := ⟨hs, fun j => (hj j).2.1, hc⟩
  exact ⟨gluedIsomorphism B₁ B₂ a O u, isIsoOver_gluedIsomorphism hA D (fun j => (hj j).1) (fun j => (hj j).2.2), gluedIsomorphism_eqOn D⟩

instance instFactIsoOverProperties [Fact AtlasPropertiesHold] : Fact IsoOverProperties := ⟨isoOverProperties⟩

end MonopoleEquations
