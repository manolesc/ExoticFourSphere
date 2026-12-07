import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrbitSpaceTopology

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

def orbitRel (𝒢 : ParametrizedGaugeSystem X Y L L' G) (z z' : ℝ × X) : Prop := z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2

variable {𝒢 : ParametrizedGaugeSystem X Y L L' G}

lemma orbitRel_equivalence (h : 𝒢.IsAdmissible) : Equivalence (orbitRel 𝒢) where
  refl z := ⟨rfl, 1, (h.act_one _ _).symm⟩
  symm := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨h1, g, h2⟩
    simp only at h1 h2 ⊢
    subst h1
    refine ⟨rfl, g⁻¹, ?_⟩
    rw [h2, ← h.act_mul, inv_mul_cancel, h.act_one]
  trans := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨t'', x''⟩ ⟨h1, g, h2⟩ ⟨h3, g', h4⟩
    simp only at h1 h2 h3 h4 ⊢
    subst h1; subst h3
    exact ⟨rfl, g' * g, by rw [h4, h2, h.act_mul]⟩

lemma toOrbitSpace_eq_iff (h : 𝒢.IsAdmissible) (z z' : ℝ × X) : 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ orbitRel 𝒢 z z' :=
  (orbitRel_equivalence h).quot_mk_eq_iff z z'

lemma action_eq_action_zero_add (h : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) :
    𝒢.action t g x = 𝒢.action t g 0 + 𝒢.configurationAction g x := by
  have := h.act_sub_act t g x 0
  rw [sub_zero] at this
  rw [← this]; abel

lemma continuous_action (h : 𝒢.IsAdmissible) (g : G) : Continuous fun z : ℝ × X => 𝒢.action z.1 g z.2 := by
  have e : (fun z : ℝ × X => 𝒢.action z.1 g z.2) = fun z => 𝒢.action z.1 g 0 + 𝒢.configurationAction g z.2 :=
    funext fun z => action_eq_action_zero_add h _ _ _
  rw [e]
  exact ((h.contDiff_act_zero g).continuous.comp continuous_fst).add ((𝒢.configurationAction g).continuous.comp continuous_snd)

lemma preimage_image_toOrbitSpace (h : 𝒢.IsAdmissible) (U : Set (ℝ × X)) :
    𝒢.toOrbitSpace ⁻¹' (𝒢.toOrbitSpace '' U) = ⋃ g : G, (fun z : ℝ × X => (z.1, 𝒢.action z.1 g z.2)) ⁻¹' U := by
  ext z'
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨h1, g, h2⟩ := (toOrbitSpace_eq_iff h z z').1 e
    refine ⟨g⁻¹, ?_⟩
    have : (z'.1, 𝒢.action z'.1 g⁻¹ z'.2) = z := by
      rw [h1, h2, ← h.act_mul, inv_mul_cancel, h.act_one]
    rw [this]; exact hz
  · rintro ⟨g, hg⟩
    refine ⟨(z'.1, 𝒢.action z'.1 g z'.2), hg, (toOrbitSpace_eq_iff h _ _).2 ⟨rfl, g⁻¹, ?_⟩⟩
    show z'.2 = 𝒢.action z'.1 g⁻¹ (𝒢.action z'.1 g z'.2)
    rw [← h.act_mul, inv_mul_cancel, h.act_one]

lemma isOpenMap_toOrbitSpace (h : 𝒢.IsAdmissible) : IsOpenMap 𝒢.toOrbitSpace := by
  intro U hU
  refine (isQuotientMap_quot_mk (r := orbitRel 𝒢)).isOpen_preimage.1 ?_
  show IsOpen (𝒢.toOrbitSpace ⁻¹' (𝒢.toOrbitSpace '' U))
  rw [preimage_image_toOrbitSpace h]
  exact isOpen_iUnion fun g => hU.preimage (continuous_fst.prodMk (continuous_action h g))

lemma eventually_not_orbitRel (h : 𝒢.IsAdmissible) (a b : ℝ × X) (ha : a ∈ 𝒢.domain) (hab : ¬ orbitRel 𝒢 a b) :
    ∀ᶠ p in 𝓝 (a, b), ¬ orbitRel 𝒢 p.1 p.2 := by
  by_contra hc
  rw [Filter.not_eventually] at hc
  simp only [not_not] at hc
  obtain ⟨p, hp, hr⟩ := exists_seq_forall_of_frequently hc
  choose g hg using fun n => (hr n).2
  have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 a) := (continuous_fst.tendsto (a, b)).comp hp
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 b) := (continuous_snd.tendsto (a, b)).comp hp
  have h2' : Tendsto (fun n => 𝒢.action (p n).1.1 (g n) (p n).1.2) atTop (𝓝 b.2) := by
    have : Tendsto (fun n => (p n).2.2) atTop (𝓝 b.2) := (continuous_snd.tendsto b).comp h2
    exact this.congr fun n => hg n
  obtain ⟨φ, g₀, ξ, hφ, hξ, hgφ⟩ := h.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => (p n).1) g a b.2 ha h1 h2'
  apply hab
  refine ⟨?_, g₀, ?_⟩
  · have A : Tendsto (fun n => (p n).2.1) atTop (𝓝 b.1) := (continuous_fst.tendsto b).comp h2
    have B : Tendsto (fun n => (p n).2.1) atTop (𝓝 a.1) := by
      have : Tendsto (fun n => (p n).1.1) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp h1
      exact this.congr fun n => ((hr n).1).symm
    exact tendsto_nhds_unique A B
  · have T1 : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 a) := h1.comp hφ.tendsto_atTop
    have T2 : Tendsto (fun n => (ξ n, (p (φ n)).1)) atTop (𝓝 ((0 : L), a)) := hξ.prodMk_nhds T1
    have T3 : Tendsto (fun n => 𝒢.action (p (φ n)).1.1 (𝒢.expMap (ξ n)) (p (φ n)).1.2) atTop
        (𝓝 (𝒢.action a.1 (𝒢.expMap 0) a.2)) := (h.contDiff_act_exp.continuous.tendsto ((0 : L), a)).comp T2
    rw [h.exp_zero, h.act_one] at T3
    have hseqLim : Tendsto (fun n => ((p (φ n)).1.1, 𝒢.action (p (φ n)).1.1 (𝒢.expMap (ξ n)) (p (φ n)).1.2))
        atTop (𝓝 (a.1, a.2)) := ((continuous_fst.tendsto a).comp T1).prodMk_nhds T3
    have T5 : Tendsto (fun n => 𝒢.action (p (φ n)).1.1 g₀
        (𝒢.action (p (φ n)).1.1 (𝒢.expMap (ξ n)) (p (φ n)).1.2)) atTop (𝓝 (𝒢.action a.1 g₀ a.2)) :=
      ((continuous_action h g₀).tendsto (a.1, a.2)).comp hseqLim
    have T6 : Tendsto (fun n => 𝒢.action (p (φ n)).1.1 (g (φ n)) (p (φ n)).1.2) atTop (𝓝 b.2) :=
      h2'.comp hφ.tendsto_atTop
    have T5' : Tendsto (fun n => 𝒢.action (p (φ n)).1.1 (g (φ n)) (p (φ n)).1.2) atTop
        (𝓝 (𝒢.action a.1 g₀ a.2)) := T5.congr fun n => by rw [hgφ n, h.act_mul]
    exact tendsto_nhds_unique T6 T5'

lemma t2Space_image_domain (h : 𝒢.IsAdmissible) : T2Space (𝒢.toOrbitSpace '' 𝒢.domain) := by
  refine ⟨fun q1 q2 hne => ?_⟩
  obtain ⟨a, ha, ea⟩ := q1.2
  obtain ⟨b, hb, eb⟩ := q2.2
  have hab : ¬ orbitRel 𝒢 a b := fun hr =>
    hne (Subtype.ext (by rw [← ea, ← eb]; exact (toOrbitSpace_eq_iff h a b).2 hr))
  have hk := eventually_not_orbitRel h a b ha hab
  rw [nhds_prod_eq, eventually_prod_iff] at hk
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := hk
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 hpa
  obtain ⟨V, hV, hVo, hbV⟩ := eventually_nhds_iff.1 hpb
  refine ⟨Subtype.val ⁻¹' (𝒢.toOrbitSpace '' U), Subtype.val ⁻¹' (𝒢.toOrbitSpace '' V),
    continuous_subtype_val.isOpen_preimage _ (isOpenMap_toOrbitSpace h U hUo),
    continuous_subtype_val.isOpen_preimage _ (isOpenMap_toOrbitSpace h V hVo),
    ⟨a, haU, ea⟩, ⟨b, hbV, eb⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
  exact hp (hU u hu) (hV v hv) ((toOrbitSpace_eq_iff h u v).1 (eu.trans ev.symm))

end OrbitSpaceTopology
open OrbitSpaceTopology

theorem orbitMapOpenSeparated : OrbitMapOpenSeparated := by
  unfold OrbitMapOpenSeparated
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h
  refine ⟨isOpenMap_toOrbitSpace h, continuous_quot_mk, fun z z' => toOrbitSpace_eq_iff h z z', t2Space_image_domain h, ?_, ?_⟩
  · intro hX
    have := hX
    exact (isQuotientMap_quot_mk (r := orbitRel 𝒢)).secondCountableTopology (isOpenMap_toOrbitSpace h)
  · refine ⟨fun q => Quot.lift (r := orbitRel 𝒢) Prod.fst (fun a b hab => hab.1.symm) q,
      continuous_quot_lift _ continuous_fst, fun z => rfl⟩

instance instFactOrbitMapOpenSeparated : Fact OrbitMapOpenSeparated := ⟨orbitMapOpenSeparated⟩

end MonopoleEquations
