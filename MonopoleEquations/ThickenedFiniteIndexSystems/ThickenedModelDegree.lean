import MonopoleEquations.ThickenedFiniteIndexSystems.SmoothCutoffExistence
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem EquivariantKernelBundle SmoothCutoffExistence

theorem thickenedModelDegreeEq_holds [Fact ThickenedModelZerosCorrespond] [Fact KernelSectionsSpanCokernel] [Fact KernelSectionCalculus] [Fact SmallPerturbationRegularWithCompactZeros] [Fact CutoffSectionCompactSupport]
    [Fact SignedZeroCountsAgree] [Fact ExistsSmoothPartitionOfUnity] [Fact SliceDegreeWellDefined] [Fact DegreeWellDefined] [Fact OrbitMapOpenSeparated] [Fact ThickeningIsAdmissible] :
    ThickenedModelDegreeEq := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR D W K cen ψ fr hK
    hAdm a hΩ n hn
  have hEV := ((Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).1
  have hQT := (Fact.out : OrbitMapOpenSeparated) (X × Λ) (Y × H) L L' G (Θ.toGaugeSystem 𝒢) hEV
  have hKZ := (Fact.out : ThickenedModelZerosCorrespond) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR D W K cen ψ fr hK
  have : T2Space (Θ.toGaugeSystem 𝒢).orbitZeroSet := hKZ.1
  obtain ⟨hzer, hZ, hcptq⟩ := hKZ.2 a
  have hKc : IsCompact (K.sliceZeros a) := hn.1
  have hZq : IsCompact (𝒢.orbitZeroSetOn {a}) := hcptq hΩ hKc
  obtain ⟨M, τ, O, hOinv, hOsub, hZO, hτ, hspan⟩ :=
    (Fact.out : KernelSectionsSpanCokernel) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ hAdm a hZq hΩ
  have hXA := (Fact.out : KernelSectionCalculus) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ O
  have hpert : ∀ i, 𝒢.IsEquivariantPerturbation O (fun t x => Θ.perturbation t x (τ i t x)) := fun i => (hXA.1 (τ i) (hτ i)).1
  obtain ⟨O', ε₀, C, hO'o, hO'inv, hO'O, hZO', hε₀, hCc, hCmem, hCcov, hgen⟩ :=
    (Fact.out : SmallPerturbationRegularWithCompactZeros) X Y L L' G 𝒢 h𝒢 R hR a M (fun i t x => Θ.perturbation t x (τ i t x)) O hZq hOinv
      (hOsub.trans hΘ.domain_subset) hZO hpert hspan
  set Vt : Set (ℝ × X × Λ) := {w | (w.1, w.2.1) ∈ O ∧ (w.1 ≠ a ∨ w.2.1 ∈ O')} with hVt_def
  have hVto : IsOpen Vt :=
    (hOinv.1.preimage (by fun_prop : Continuous fun w : ℝ × X × Λ => (w.1, w.2.1))).inter
      ((isOpen_ne_fun continuous_fst continuous_const).union
        (hO'o.preimage (by fun_prop : Continuous fun w : ℝ × X × Λ => w.2.1)))
  have hVtinv : ∀ w g, w ∈ Vt → (w.1, (Θ.toGaugeSystem 𝒢).action w.1 g w.2) ∈ Vt := by
    rintro ⟨t, x, ξ⟩ g ⟨h1, h2⟩
    refine ⟨hOinv.2 t x g h1, ?_⟩
    show t ≠ a ∨ 𝒢.action t g x ∈ O'
    rcases h2 with h | h
    · exact Or.inl h
    · by_cases ht : t = a
      · subst ht
        exact Or.inr (hO'inv x g h)
      · exact Or.inl ht
  set V : Set (Θ.toGaugeSystem 𝒢).orbitZeroSet := {y | y.1 ∈ (Θ.toGaugeSystem 𝒢).toOrbitSpace '' Vt} with hV_def
  have hVo : IsOpen V := (hQT.1 _ hVto).preimage continuous_subtype_val
  have hVlift : ∀ y ∈ V, ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → w ∈ Vt := by
    rintro y ⟨w', hw', hyw'⟩ w hw
    obtain ⟨h1, g, hg⟩ := (hQT.2.2.1 w' w).1 (hyw'.trans hw)
    rw [show w = (w'.1, (Θ.toGaugeSystem 𝒢).action w'.1 g w'.2) from Prod.ext h1 hg]
    exact hVtinv w' g hw'
  have hCV : K.sliceZeros a ⊆ V := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (hzer y).1 hy
    exact ⟨(a, x, 0), ⟨hZO ⟨hZ x hx, rfl⟩, Or.inr (hZO' x (hZ x hx))⟩, hyx.symm⟩
  obtain ⟨χ, U, hχsm, hχc, hχV, hχ01, hUo, hCU, hU1⟩ := exists_smooth_cutoff K (K.sliceZeros a) V hKc hVo hCV
  obtain ⟨U', hU'o, hU'⟩ := isOpen_induced_iff.1 hUo
  set Qs : Set (X × RealCoordinateSpace M) := {p | (a, p.1) ∈ O ∧ (a, p.1, ∑ i, p.2 i • τ i a p.1) ∈ (Θ.toGaugeSystem 𝒢).domain ∧
    (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, p.1, ∑ i, p.2 i • τ i a p.1) ∈ U'} with hQs_def
  have hQo : IsOpen Qs := by
    have hcont : ContinuousOn (fun p : X × RealCoordinateSpace M => (a, p.1, ∑ i, p.2 i • τ i a p.1))
        {p | (a, p.1) ∈ O} := by
      refine continuousOn_const.prodMk (continuousOn_fst.prodMk ?_)
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine ContinuousOn.smul (by fun_prop : Continuous fun p : X × RealCoordinateSpace M => p.2 i).continuousOn ?_
      exact (hτ i).contDiffOn.continuousOn.comp (continuous_const.prodMk continuous_fst).continuousOn
        (fun p hp => hp)
    exact hcont.isOpen_inter_preimage (hOinv.1.preimage (by fun_prop))
      (hEV.isOpen_domain.inter (hU'o.preimage hQT.2.1))
  have hQ0 : ∀ p ∈ C, p.2 = 0 → p ∈ Qs := by
    rintro ⟨x, m⟩ hp hm
    simp only at hm
    subst hm
    obtain ⟨hxO', hF⟩ := hCmem _ hp
    simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero] at hF
    have hxO := hO'O x hxO'
    have hxZ : (a, x) ∈ 𝒢.zeroSet := ⟨hΘ.domain_subset (hOsub hxO), hF⟩
    have hw : (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet := by
      refine ⟨hΩ x hxZ, ?_⟩
      change Θ.fieldEquation 𝒢 a (x, 0) = 0
      simp [EquivariantKernelBundle.fieldEquation, hF]
    have hy : (⟨(Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, 0), _, hw, rfl⟩ : (Θ.toGaugeSystem 𝒢).orbitZeroSet) ∈ U :=
      hCU ((hzer _).2 ⟨x, hw, rfl⟩)
    rw [← hU'] at hy
    have h0 : ∑ i, (0 : RealCoordinateSpace M) i • τ i a x = 0 := by simp
    refine ⟨hxO, ?_, ?_⟩
    · simp only [h0]; exact hΩ x hxZ
    · simp only [h0]; exact hy
  obtain ⟨ε₁, hε₁, hε₁Q⟩ := exists_pos_mem_of_norm_snd_le C Qs hCc hQo hQ0
  have key : ∀ (x : X) (m : RealCoordinateSpace M), x ∈ O' → ‖m‖ ≤ ε₀ → ‖m‖ ≤ ε₁ →
      𝒢.fieldEquation a x = ∑ i, m i • Θ.perturbation a x (τ i a x) →
      (a, x, ∑ i, m i • τ i a x) ∈ (Θ.toGaugeSystem 𝒢).domain ∧ (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, ∑ i, m i • τ i a x) ∈ U' := by
    intro x m hx hm0 hm1 hF
    obtain ⟨g, hg⟩ := hCcov x hx m hm0 hF
    obtain ⟨_, hΩ1, hU1'⟩ := hε₁Q _ hg hm1
    have heq : ∑ i, m i • τ i a (𝒢.action a g x) = Θ.extensionAction g (∑ i, m i • τ i a x) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, (hτ i).map_action a x g (hO'O x hx)]
    have hπ : (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, 𝒢.action a g x, ∑ i, m i • τ i a (𝒢.action a g x)) =
        (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, ∑ i, m i • τ i a x) := by
      rw [heq]
      exact (Quot.sound ⟨rfl, g, rfl⟩).symm
    simp only at hΩ1 hU1'
    obtain ⟨h1, g', hg'⟩ := (hQT.2.2.1 _ _).1 hπ
    have := hEV.act_mem_domain _ _ g' hΩ1
    refine ⟨?_, hπ ▸ hU1'⟩
    rw [show ((a, x, ∑ i, m i • τ i a x) : ℝ × X × Λ) = (a, (Θ.toGaugeSystem 𝒢).action a g'
      (𝒢.action a g x, ∑ i, m i • τ i a (𝒢.action a g x))) from Prod.ext h1 hg']
    exact this
  obtain ⟨l, hl, hcpt, hreg⟩ := hgen (min ε₀ ε₁) (lt_min hε₀ hε₁)
  set τl : ℝ → X → Λ := fun t x => ∑ i, l i • τ i t x with hτl_def
  have hτl : Θ.IsEquivariantKernelSection 𝒢 O τl := hXA.2 M τ l hOinv hOsub hτ
  have hfun : (fun x => -∑ i, l i • Θ.perturbation a x (τ i a x)) = fun x => -Θ.perturbation a x (τl a x) := by
    funext x
    simp only [hτl_def, map_sum, map_smul]
  rw [hfun] at hcpt hreg
  have hχO : ∀ y ∈ tsupport χ, ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → (w.1, w.2.1) ∈ O :=
    fun y hy w hw => (hVlift y (hχV hy) w hw).1
  obtain ⟨σ, hσ, hcut, hσz⟩ :=
    (Fact.out : CutoffSectionCompactSupport) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR D W K cen ψ fr hK O τl χ hτl hχsm hχc hχO
  have H1 : ∀ y ∈ (K.perturb σ hσ).sliceZeros a, (∀ᶠ y' in 𝓝 y, χ y' = 1) ∧
      ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → w.2.1 ∈ O' := by
    rintro y ⟨hta, hs⟩
    have hta' : K.time y = a := hta
    have hyU : y ∈ U := by
      obtain ⟨w, hw, hwy⟩ := y.2
      have ht : K.time y = w.1 := hK.time_eq y w hwy.symm
      have hξ := ((hσz y w hw hwy.symm).1).1 hs
      obtain ⟨t, x, ξ⟩ := w
      simp only at ht hξ
      have : t = a := ht.symm.trans hta'
      subst this
      by_cases hχ0 : χ y = 0
      · rw [hχ0, zero_smul] at hξ
        subst hξ
        exact hCU ((hzer y).2 ⟨x, hw, hwy.symm⟩)
      · have hyV : y ∈ V := hχV (subset_tsupport _ hχ0)
        have hwV := hVlift y hyV (t, x, ξ) hwy.symm
        have hxO' : x ∈ O' := hwV.2.resolve_left (fun h => h rfl)
        have hnorm : ‖χ y • l‖ ≤ ‖l‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 y).1]
          nlinarith [norm_nonneg l, (hχ01 y).2]
        have hsum : ∑ i, (χ y • l) i • τ i t x = ξ := by
          rw [hξ]
          simp only [hτl_def, PiLp.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
        have hF : 𝒢.fieldEquation t x = ∑ i, (χ y • l) i • Θ.perturbation t x (τ i t x) := by
          have h2 := hw.2
          change Θ.fieldEquation 𝒢 t (x, ξ) = 0 at h2
          have h3 : 𝒢.fieldEquation t x - Θ.perturbation t x ξ = 0 := congrArg Prod.fst h2
          rw [sub_eq_zero.1 h3, ← hsum, map_sum]
          simp only [map_smul]
        obtain ⟨_, hU'x⟩ := key x (χ y • l) hxO' (hnorm.trans (hl.le.trans (min_le_left _ _)))
          (hnorm.trans (hl.le.trans (min_le_right _ _))) hF
        rw [← hU']
        show y.1 ∈ U'
        rw [← hwy, ← hsum]
        exact hU'x
    refine ⟨Filter.eventually_of_mem (hUo.mem_nhds hyU) hU1, fun w hw => ?_⟩
    have hyV : y ∈ V := hχV (subset_tsupport _ (by rw [Function.mem_support, hU1 y hyU]; exact one_ne_zero))
    have h1 := hVlift y hyV w hw
    have ht : w.1 = a := (hK.time_eq y w hw).symm.trans hta'
    exact h1.2.resolve_left (not_not.2 ht)
  have H2 : ∀ x ∈ O', 𝒢.fieldEquation a x = Θ.perturbation a x (τl a x) → (a, x, τl a x) ∈ (Θ.toGaugeSystem 𝒢).domain ∧
      ∀ y : (Θ.toGaugeSystem 𝒢).orbitZeroSet, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, τl a x) → χ y = 1 := by
    intro x hx hF
    have hF' : 𝒢.fieldEquation a x = ∑ i, l i • Θ.perturbation a x (τ i a x) := by
      rw [hF]; simp only [hτl_def, map_sum, map_smul]
    obtain ⟨hΩx, hUx⟩ := key x l hx (hl.le.trans (min_le_left _ _)) (hl.le.trans (min_le_right _ _)) hF'
    refine ⟨hΩx, fun y hy => hU1 y ?_⟩
    rw [← hU']
    show y.1 ∈ U'
    rw [hy]
    exact hUx
  obtain ⟨hRegK, hcntK⟩ := (Fact.out : SignedZeroCountsAgree) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR D W K cen ψ fr hK
    hAdm O τl χ σ hσ a O' hτl hcut hO'o hO'inv hO'O H1 H2 hreg
  have hHD : K.HasDegree a ((K.perturb σ hσ).signedZeroCount a) := ⟨hKc, σ, hσ, hRegK, rfl⟩
  have hneq : n = (K.perturb σ hσ).signedZeroCount a := ((Fact.out : SliceDegreeWellDefined) r _ K a).2.1 n _ hn hHD
  rw [hneq, hcntK]
  have hDB := ((Fact.out : DegreeWellDefined) X Y L L' G 𝒢 R ⟨h𝒢, hAdm, hR⟩ a).2.2.2.2.2
  have hPl := (hXA.1 τl hτl).2.1
  exact hDB _ O' hO'o hO'inv (fun x hx => hΘ.domain_subset (hOsub (hO'O x hx))) hZO'
    (hPl.contDiffOn.comp (by fun_prop) (fun x hx => hO'O x hx))
    (fun x g hx => hPl.apply_action_eq a x g (hO'O x hx)) (fun x hx => hPl.isFiniteRankLimit_fderiv a x (hO'O x hx)) hcpt hreg

instance instFactLocalModelHasDegree
    [Fact ThickenedModelZerosCorrespond] [Fact KernelSectionsSpanCokernel] [Fact KernelSectionCalculus] [Fact SmallPerturbationRegularWithCompactZeros] [Fact CutoffSectionCompactSupport]
    [Fact SignedZeroCountsAgree] [Fact ExistsSmoothPartitionOfUnity] [Fact SliceDegreeWellDefined] [Fact DegreeWellDefined] [Fact OrbitMapOpenSeparated] [Fact ThickeningIsAdmissible] :
    Fact ThickenedModelDegreeEq := ⟨thickenedModelDegreeEq_holds⟩

end MonopoleEquations
