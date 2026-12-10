module

public import CollisionNoncollision.FormQuasiContinuous

/-! Algebra and exceptional-set stability of actual form quasi-continuity. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

theorem IsNest.of_cofinal_superset {μ : Law} {F G : ℕ → Set Configuration}
    (hF : IsNest μ F) (hmono : Monotone G) (hclosed : ∀ n, IsClosed (G n))
    (hsub : ∀ n, ∃ m, F n ⊆ G m) : IsNest μ G := by
  refine ⟨hmono, hclosed, ?_⟩
  intro f hf ε hε
  obtain ⟨g, ⟨n, hgn⟩, hgd, hcost⟩ := hF.2.2 f hf ε hε
  obtain ⟨m, hnm⟩ := hsub n
  refine ⟨g, ⟨m, ?_⟩, hgd, hcost⟩
  exact hgn.mono fun θ hθ hθG => hθ (fun hθF => hθG (hnm hθF))

/-- The finite diagonal intersection of two actual form nests is a nest. -/
theorem IsNest.inter {μ : Law} (hcl : Closable μ) {F G : ℕ → Set Configuration}
    (hF : IsNest μ F) (hG : IsNest μ G) : IsNest μ (fun n => F n ∩ G n) := by
  have hδ (n : ℕ) : 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by positivity
  choose a ha had hac using fun n => hF.2.2 (fun _ => 1) (closedDomain_const μ 1) _ (hδ n)
  choose b hb hbd hbc using fun n => hG.2.2 (fun _ => 1) (closedDomain_const μ 1) _ (hδ n)
  choose k hk using ha
  choose l hl using hb
  let m : ℕ → ℕ := Nat.rec (max (k 0) (l 0)) (fun n j => max j (max (k (n + 1)) (l (n + 1))))
  have hmstep (n : ℕ) : m n ≤ m (n + 1) := le_max_left _ _
  have hm : Monotone m := monotone_nat_of_le_succ hmstep
  have hkm (n : ℕ) : k n ≤ m n := by
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact (le_max_left _ _).trans (le_max_right _ _)
  have hlm (n : ℕ) : l n ≤ m n := by
    cases n with
    | zero => exact le_max_right _ _
    | succ n => exact (le_max_right _ _).trans (le_max_right _ _)
  let H (n : ℕ) := F (m n) ∩ G (m n)
  let p (n : ℕ) := unitClip ∘ ((fun _ : Configuration => (1 : ℝ)) - a n)
  let q (n : ℕ) := unitClip ∘ ((fun _ : Configuration => (1 : ℝ)) - b n)
  let u (n : ℕ) := unitClip ∘ (p n + q n)
  have hpd (n : ℕ) : ClosedDomain μ (p n) := ((closedDomain_const μ 1).sub (had n)).unitClip
  have hqd (n : ℕ) : ClosedDomain μ (q n) := ((closedDomain_const μ 1).sub (hbd n)).unitClip
  have hud (n : ℕ) : ClosedDomain μ (u n) := ((hpd n).add (hqd n)).unitClip
  have hcost (n : ℕ) : formNormSq μ (u n) ≤ 4 * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    have hp := (formNormSq_unitClip_le hcl ((closedDomain_const μ 1).sub (had n))).trans (hac n).le
    have hq := (formNormSq_unitClip_le hcl ((closedDomain_const μ 1).sub (hbd n))).trans (hbc n).le
    exact (formNormSq_unitClip_le hcl ((hpd n).add (hqd n))).trans
      ((formNormSq_add_le hcl (hpd n) (hqd n)).trans
        ((add_le_add (mul_le_mul' le_rfl hp) (mul_le_mul' le_rfl hq)).trans_eq (by ring)))
  have hone (n : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ H n → u n θ = 1 := by
    filter_upwards [hk n, hl n] with θ hθa hθb hθ
    apply unitClip_of_one_le
    by_cases hθF : θ ∈ F (m n)
    · have hθG : θ ∉ G (m n) := fun hh => hθ ⟨hθF, hh⟩
      have hb0 := hθb (fun hh => hθG (hG.1 (hlm n) hh))
      have hq1 : q n θ = 1 := by simp [q, hb0, unitClip]
      change 1 ≤ p n θ + q n θ
      rw [hq1]
      exact le_add_of_nonneg_left (unitClip_nonneg _)
    · have ha0 := hθa (fun hh => hθF (hF.1 (hkm n) hh))
      have hp1 : p n θ = 1 := by simp [p, ha0, unitClip]
      change 1 ≤ p n θ + q n θ
      rw [hp1]
      exact le_add_of_nonneg_right (unitClip_nonneg _)
  have hH : IsNest μ H := by
    apply isNest_of_unit_form_tests hcl
      (fun i j hij => inter_subset_inter (hF.1 (hm hij)) (hG.1 (hm hij)))
      (fun n => (hF.2.1 (m n)).inter (hG.2.1 (m n))) u hud
      (fun n θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩) hone
    have ht := ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞))
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (Or.inr (by norm_num))
    simp only [ENNReal.ofReal_zero, mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hcost
  exact hH.of_cofinal_superset
    (fun i j hij => inter_subset_inter (hF.1 hij) (hG.1 hij))
    (fun n => (hF.2.1 n).inter (hG.2.1 n)) (fun n => ⟨m n, Subset.rfl⟩)

theorem isNest_univ (μ : Law) : IsNest μ (fun _ => univ) := by
  refine ⟨monotone_const, fun _ => isClosed_univ, ?_⟩
  intro f hf ε hε
  refine ⟨f, ⟨0, by simp⟩, hf, ?_⟩
  have hz : closedEnergy μ 0 = 0 := closedEnergy_const μ 0
  simpa [sub_self, formNormSq, l2DistanceSq, hz] using hε

theorem IsNest.finset_iInter {μ : Law} (hcl : Closable μ) {ι : Type*}
    (s : Finset ι) (F : ι → ℕ → Set Configuration) (hF : ∀ i ∈ s, IsNest μ (F i)) :
    IsNest μ (fun n => ⋂ i ∈ s, F i n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, iInter_of_empty, iInter_univ] using isNest_univ μ
  | @insert a s ha ih =>
    have he : (fun n => ⋂ i ∈ insert a s, F i n) = (fun n => F a n ∩ ⋂ i ∈ s, F i n) := by
      funext n
      simp only [Finset.mem_insert, iInter_iInter_eq_or_left]
    rw [he]
    exact (hF a (Finset.mem_insert_self ..)).inter hcl
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem quasiContinuous_const (μ : Law) (c : ℝ) : QuasiContinuous μ (fun _ => c) :=
  quasiContinuous_of_continuous continuous_const

theorem QuasiContinuous.comp_continuous {μ : Law} {f : Configuration → ℝ}
    (hf : QuasiContinuous μ f) {g : ℝ → ℝ} (hg : Continuous g) : QuasiContinuous μ (g ∘ f) := by
  obtain ⟨F, hF, hfc⟩ := hf
  exact ⟨F, hF, fun n => hg.comp_continuousOn (hfc n)⟩

theorem QuasiContinuous.map₂ {μ : Law} (hcl : Closable μ) {f g : Configuration → ℝ}
    (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g) {φ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) : QuasiContinuous μ (fun θ => φ (f θ, g θ)) := by
  obtain ⟨F, hF, hfc⟩ := hf
  obtain ⟨G, hG, hgc⟩ := hg
  refine ⟨fun n => F n ∩ G n, hF.inter hcl hG, fun n => ?_⟩
  exact hφ.comp_continuousOn (((hfc n).mono inter_subset_left).prodMk ((hgc n).mono inter_subset_right))

theorem QuasiContinuous.add {μ : Law} (hcl : Closable μ) {f g : Configuration → ℝ}
    (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g) : QuasiContinuous μ (f + g) :=
  hf.map₂ hcl hg (continuous_fst.add continuous_snd)

theorem QuasiContinuous.sub {μ : Law} (hcl : Closable μ) {f g : Configuration → ℝ}
    (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g) : QuasiContinuous μ (f - g) :=
  hf.map₂ hcl hg (continuous_fst.sub continuous_snd)

theorem QuasiContinuous.max {μ : Law} (hcl : Closable μ) {f g : Configuration → ℝ}
    (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g) : QuasiContinuous μ (fun θ => Max.max (f θ) (g θ)) :=
  hf.map₂ hcl hg (continuous_fst.max continuous_snd)

theorem QuasiContinuous.min {μ : Law} (hcl : Closable μ) {f g : Configuration → ℝ}
    (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g) : QuasiContinuous μ (fun θ => min (f θ) (g θ)) :=
  hf.map₂ hcl hg (continuous_fst.min continuous_snd)

theorem QuasiContinuous.neg {μ : Law} {f : Configuration → ℝ}
    (hf : QuasiContinuous μ f) : QuasiContinuous μ (-f) :=
  hf.comp_continuous continuous_neg

theorem QuasiContinuous.abs {μ : Law} {f : Configuration → ℝ}
    (hf : QuasiContinuous μ f) : QuasiContinuous μ (fun θ => |f θ|) :=
  hf.comp_continuous continuous_abs

theorem QuasiContinuous.smul {μ : Law} {f : Configuration → ℝ}
    (hf : QuasiContinuous μ f) (c : ℝ) : QuasiContinuous μ (c • f) :=
  hf.comp_continuous (continuous_const.mul continuous_id)

/-- Arbitrary changes on a capacity-null set preserve quasi-continuity. -/
theorem QuasiContinuous.congr_quasiEverywhere {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : QuasiContinuous μ f)
    (hfg : QuasiEverywhere μ (fun θ => f θ = g θ)) : QuasiContinuous μ g := by
  obtain ⟨F, hF, hfc⟩ := hf
  obtain ⟨G, hG, hAvoid⟩ := formExceptional_of_capacity_eq_zero hcl hfg
  refine ⟨fun n => F n ∩ G n, hF.inter hcl hG, fun n => ?_⟩
  apply ((hfc n).mono inter_subset_left).congr
  intro θ hθ
  have he : f θ = g θ := by
    by_contra hn
    exact hAvoid hn (mem_iUnion.mpr ⟨n, hθ.2⟩)
  exact he.symm

theorem QuasiContinuous.quasiEverywhere_le_of_ae_le {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g)
    (hfg : f ≤ᵐ[(μ : Measure Configuration)] g) : QuasiEverywhere μ (fun θ => f θ ≤ g θ) := by
  have he : (fun θ => Max.max (f θ) (g θ)) =ᵐ[(μ : Measure Configuration)] g :=
    hfg.mono fun θ hθ => max_eq_right hθ
  exact ((hf.max hcl hg).quasiEverywhere_eq_of_ae_eq hcl hg he).mono
    (fun θ hθ => (le_max_left (f θ) (g θ)).trans_eq hθ)

end
end CollisionNoncollision
end
