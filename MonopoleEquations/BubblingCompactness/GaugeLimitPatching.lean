import MonopoleEquations.BubblingCompactness.GaugeTransformProductConvergence
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSmoothConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem isSmooth_restrict_of_subset {D : LocalConfiguration r s V} {S T : Set RealFourSpace} (h : (D.restrict S).IsSmooth) (hT : IsOpen T) (hTS : T ⊆ S) :
    (D.restrict T).IsSmooth :=
  ⟨⟨hT, h.frame_isSmoothOn.contDiffOn.mono hTS, fun x hx => h.frame_isSmoothOn.isInvertible x (hTS hx)⟩, h.potential_contDiffOn.mono hTS, h.spinor_contDiffOn.mono hTS⟩

theorem isSmoothUnitaryOn_mono {g : RealFourSpace → GaugeAmbientAlgebra r s} {S T : Set RealFourSpace} (h : IsSmoothUnitaryOn g S) (hTS : T ⊆ S) : IsSmoothUnitaryOn g T :=
  ⟨h.contDiffOn.mono hTS, fun x hx => h.mem_unitary x (hTS hx)⟩
end LocalSmoothConvergence

open LocalSmoothConvergence

theorem gaugeLimitPatching [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] :
    GaugeLimitPatching := by
  intro r s V _ _ _ P τ hP ι l D g g' U U' e' A Φ hg hg' hk
  have hUo : IsOpen U := hg.frame_isSmoothOn.isOpen
  have hU'o : IsOpen U' := hg'.frame_isSmoothOn.isOpen
  have hW : IsOpen (U ∪ U') := hUo.union hU'o
  obtain ⟨φ, hφ, hφ1, hφ0⟩ := exists_smooth_cutoff_one_zero_near_diff hUo hU'o
  obtain ⟨-, hN1, hNo, hNs, hNmaps, hNmul, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  set u : ι → RealFourSpace → GaugeAmbientAlgebra r s := fun n x => GaugeAmbientAlgebra.factorwiseNormalize (φ x • g n x + (1 - φ x) • g' n x) with hu
  have key : ∀ x ∈ U ∪ U', ∃ B : Set RealFourSpace, IsOpen B ∧ x ∈ B ∧
      (∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (u n) B) ∧
      TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (u n)).potential) A ∧
      TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (u n)).spinor) Φ := by
    intro x hx
    by_cases hxU : x ∈ U
    · by_cases hxU' : x ∈ U'
      · have hxI : x ∈ U ∩ U' := ⟨hxU, hxU'⟩
        have hIo : IsOpen (U ∩ U') := hUo.inter hU'o
        have hk' : TendstoSmoothLocally (l : Filter ι) (U ∩ U') (fun n y => g' n y * star (g n y)) (fun _ => 1) :=
          (hk.continuousLinearMap (starCLM r s)).congr_of_forall_eq (fun n y => by simp) (fun y => by simp)
        have hφs : TendstoSmoothLocally (l : Filter ι) (U ∩ U') (fun _ => φ) φ :=
          tendstoSmoothLocally_const hIo (hφ.mono (inter_subset_left.trans subset_union_left))
        have ha : TendstoSmoothLocally (l : Filter ι) (U ∩ U')
            (fun n y => φ y • (1 : GaugeAmbientAlgebra r s) + (1 - φ y) • (g' n y * star (g n y))) (fun _ => 1) :=
          ((hφs.smul (TendstoSmoothLocally.const hIo (1 : GaugeAmbientAlgebra r s))).add
            (((TendstoSmoothLocally.const hIo (1 : ℝ)).sub hφs).smul hk')).congr_of_forall_eq (fun _ _ => rfl)
            (fun y => by rw [← add_smul]; simp)
        obtain ⟨ρ1, h1, hc1⟩ := ha.tendsto_iteratedFDeriv x hxI 0
        have hev1 := hc1 (1 / 2) (by norm_num)
        obtain ⟨ρ2, h2, hun⟩ := hg.eventuallyUnitaryLocally x hxU
        obtain ⟨ρ3, h3, hok⟩ := hg.eventuallySmoothLocally x hxU
        obtain ⟨ρ4, h4, h4U⟩ := Metric.isOpen_iff.1 hIo x hxI
        have hρ : 0 < min (min ρ1 ρ2) (min ρ3 ρ4) := lt_min (lt_min h1 h2) (lt_min h3 h4)
        have s1 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ1 :=
          ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
        have s2 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ2 :=
          ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
        have s3 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ3 :=
          ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
        have s4 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ4 :=
          ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
        have hnb : (1 : GaugeAmbientAlgebra r s) ∈ GaugeAmbientAlgebra.unitaryThickening r s 1 := ⟨1, one_mem _, by simp⟩
        have hhs : TendstoSmoothLocally (l : Filter ι) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4)))
            (fun n y => GaugeAmbientAlgebra.factorwiseNormalize (φ y • (1 : GaugeAmbientAlgebra r s) + (1 - φ y) • (g' n y * star (g n y))))
            (fun _ => 1) :=
          ((tendstoSmoothLocally_mono ha isOpen_ball (s4.trans h4U)).comp_contDiffOn (hNo 1) hNs
            (fun _ _ => hnb)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => (hN1 1 (one_mem _)).2.1)
        have hev : ∀ᶠ n in (l : Filter ι), ((D n).restrict (ball x (min (min ρ1 ρ2) (min ρ3 ρ4)))).IsSmooth ∧
            IsSmoothUnitaryOn (g n) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) ∧
            IsSmoothUnitaryOn (fun y => GaugeAmbientAlgebra.factorwiseNormalize (φ y • (1 : GaugeAmbientAlgebra r s) + (1 - φ y) • (g' n y * star (g n y))))
              (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) ∧
            EqOn (u n) (fun y => GaugeAmbientAlgebra.factorwiseNormalize (φ y • (1 : GaugeAmbientAlgebra r s) + (1 - φ y) • (g' n y * star (g n y))) *
              g n y) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) := by
          filter_upwards [hev1, hun, hok] with n hn1 hn2 hn3
          obtain ⟨hsm, hb⟩ := hn1
          have hmap : MapsTo (fun y => φ y • (1 : GaugeAmbientAlgebra r s) + (1 - φ y) • (g' n y * star (g n y)))
              (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) (GaugeAmbientAlgebra.unitaryThickening r s 1) := fun y hy => by
            refine ⟨1, one_mem _, ?_⟩
            have := hb 0 le_rfl y (s1 hy)
            rw [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq] at this
            exact lt_of_le_of_lt this (by norm_num)
          refine ⟨isSmooth_restrict_of_subset hn3 isOpen_ball s3, isSmoothUnitaryOn_mono hn2 s2,
            ⟨hNs.comp (hsm.mono s1) hmap, fun y hy => hNmaps _ (hmap hy)⟩, fun y hy => ?_⟩
          have hgu : g n y ∈ unitary (GaugeAmbientAlgebra r s) := hn2.mem_unitary y (s2 hy)
          show GaugeAmbientAlgebra.factorwiseNormalize (φ y • g n y + (1 - φ y) • g' n y) =
            GaugeAmbientAlgebra.factorwiseNormalize (φ y • 1 + (1 - φ y) • (g' n y * star (g n y))) * g n y
          have e1 : φ y • g n y + (1 - φ y) • g' n y =
              1 * (φ y • 1 + (1 - φ y) • (g' n y * star (g n y))) * g n y := by
            rw [one_mul, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc,
              Unitary.star_mul_self_of_mem hgu, mul_one]
          rw [e1, hNmul 1 (one_mem _) (g n y) hgu, one_mul]
        exact ⟨_, isOpen_ball, mem_ball_self hρ, tendstoSmoothLocally_gaugeTransform_mul_of_tendsto_one (u := u) hP hg
          isOpen_ball ((s4.trans h4U).trans inter_subset_left) hev hhs⟩
      · obtain ⟨ρ1, h1, hφx⟩ := hφ1 x hxU hxU'
        obtain ⟨ρ2, h2, hun⟩ := hg.eventuallyUnitaryLocally x hxU
        obtain ⟨ρ3, h3, hok⟩ := hg.eventuallySmoothLocally x hxU
        obtain ⟨ρ4, h4, h4U⟩ := Metric.isOpen_iff.1 hUo x hxU
        have hρ : 0 < min (min ρ1 ρ2) (min ρ3 ρ4) := lt_min (lt_min h1 h2) (lt_min h3 h4)
        have s1 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ1 :=
          ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
        have s2 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ2 :=
          ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
        have s3 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ3 :=
          ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
        have s4 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ4 :=
          ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
        have hev : ∀ᶠ n in (l : Filter ι), ((D n).restrict (ball x (min (min ρ1 ρ2) (min ρ3 ρ4)))).IsSmooth ∧
            IsSmoothUnitaryOn (g n) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) ∧
            IsSmoothUnitaryOn (fun _ => (1 : GaugeAmbientAlgebra r s)) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) ∧
            EqOn (u n) (fun y => (fun _ => (1 : GaugeAmbientAlgebra r s)) y * g n y)
              (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) := by
          filter_upwards [hun, hok] with n hn2 hn3
          refine ⟨isSmooth_restrict_of_subset hn3 isOpen_ball s3, isSmoothUnitaryOn_mono hn2 s2,
            ⟨contDiffOn_const, fun _ _ => one_mem _⟩, fun y hy => ?_⟩
          have hgu : g n y ∈ unitary (GaugeAmbientAlgebra r s) := hn2.mem_unitary y (s2 hy)
          show GaugeAmbientAlgebra.factorwiseNormalize (φ y • g n y + (1 - φ y) • g' n y) = 1 * g n y
          rw [hφx y (s1 hy), one_smul, sub_self, zero_smul, add_zero, one_mul, (hN1 _ hgu).2.1]
        exact ⟨_, isOpen_ball, mem_ball_self hρ, tendstoSmoothLocally_gaugeTransform_mul_of_tendsto_one (u := u) (h := fun _ _ => 1) hP hg
          isOpen_ball (s4.trans h4U) hev (TendstoSmoothLocally.const isOpen_ball 1)⟩
    · have hxU' : x ∈ U' := hx.resolve_left hxU
      obtain ⟨ρ1, h1, hφx⟩ := hφ0 x hxU' hxU
      obtain ⟨ρ2, h2, hun⟩ := hg'.eventuallyUnitaryLocally x hxU'
      obtain ⟨ρ3, h3, hok⟩ := hg'.eventuallySmoothLocally x hxU'
      obtain ⟨ρ4, h4, h4U⟩ := Metric.isOpen_iff.1 hU'o x hxU'
      have hρ : 0 < min (min ρ1 ρ2) (min ρ3 ρ4) := lt_min (lt_min h1 h2) (lt_min h3 h4)
      have s1 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ1 :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
      have s2 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ2 :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
      have s3 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ3 :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
      have s4 : ball x (min (min ρ1 ρ2) (min ρ3 ρ4)) ⊆ ball x ρ4 :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
      have hev : ∀ᶠ n in (l : Filter ι), ((D n).restrict (ball x (min (min ρ1 ρ2) (min ρ3 ρ4)))).IsSmooth ∧
          IsSmoothUnitaryOn (g' n) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) ∧
          IsSmoothUnitaryOn (fun _ => (1 : GaugeAmbientAlgebra r s)) (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) ∧
          EqOn (u n) (fun y => (fun _ => (1 : GaugeAmbientAlgebra r s)) y * g' n y)
            (ball x (min (min ρ1 ρ2) (min ρ3 ρ4))) := by
        filter_upwards [hun, hok] with n hn2 hn3
        refine ⟨isSmooth_restrict_of_subset hn3 isOpen_ball s3, isSmoothUnitaryOn_mono hn2 s2,
          ⟨contDiffOn_const, fun _ _ => one_mem _⟩, fun y hy => ?_⟩
        have hgu : g' n y ∈ unitary (GaugeAmbientAlgebra r s) := hn2.mem_unitary y (s2 hy)
        show GaugeAmbientAlgebra.factorwiseNormalize (φ y • g n y + (1 - φ y) • g' n y) = 1 * g' n y
        rw [hφx y (s1 hy), zero_smul, zero_add, sub_zero, one_smul, one_mul, (hN1 _ hgu).2.1]
      exact ⟨_, isOpen_ball, mem_ball_self hρ, tendstoSmoothLocally_gaugeTransform_mul_of_tendsto_one (u := u) (h := fun _ _ => 1) hP hg'
        isOpen_ball (s4.trans h4U) hev (TendstoSmoothLocally.const isOpen_ball 1)⟩
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hW, contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩
    · rcases (hx : x ∈ U ∪ U') with hx | hx
      · exact ⟨U, hUo, hx, hg.frame_isSmoothOn.contDiffOn.mono inter_subset_right⟩
      · exact ⟨U', hU'o, hx, hg'.frame_isSmoothOn.contDiffOn.mono inter_subset_right⟩
    · rcases (hx : x ∈ U ∪ U') with hx | hx
      · exact hg.frame_isSmoothOn.isInvertible x hx
      · exact hg'.frame_isSmoothOn.isInvertible x hx
  · intro x hx
    rcases (hx : x ∈ U ∪ U') with hx | hx
    exacts [hg.eventuallySmoothLocally x hx, hg'.eventuallySmoothLocally x hx]
  · intro x hx
    obtain ⟨B, hB, hxB, hun, -, -⟩ := key x hx
    obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB x hxB
    exact ⟨ρ, hρ, hun.mono fun n hn => isSmoothUnitaryOn_mono hn hρB⟩
  · refine tendstoSmoothLocally_of_forall_mem_nhds hW fun x hx => ?_
    rcases (hx : x ∈ U ∪ U') with hx | hx
    · exact ⟨U, hUo, hx, _, hg.tendsto_frame, Eventually.of_forall fun _ _ _ => rfl⟩
    · exact ⟨U', hU'o, hx, _, hg'.tendsto_frame, Eventually.of_forall fun _ _ _ => rfl⟩
  · refine tendstoSmoothLocally_of_forall_mem_nhds hW fun x hx => ?_
    obtain ⟨B, hB, hxB, -, hA, -⟩ := key x hx
    exact ⟨B, hB, hxB, _, hA, Eventually.of_forall fun _ _ _ => rfl⟩
  · refine tendstoSmoothLocally_of_forall_mem_nhds hW fun x hx => ?_
    obtain ⟨B, hB, hxB, -, -, hΦ⟩ := key x hx
    exact ⟨B, hB, hxB, _, hΦ, Eventually.of_forall fun _ _ _ => rfl⟩

instance instFactGaugeLimitPatching
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] :
    Fact GaugeLimitPatching := ⟨gaugeLimitPatching⟩

end MonopoleEquations
