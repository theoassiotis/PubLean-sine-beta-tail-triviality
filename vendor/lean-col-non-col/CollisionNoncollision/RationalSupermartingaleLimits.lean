module

public import CollisionNoncollision.RationalSupermartingaleCrossings

/-! One-sided rational-time limits from the uniform finite-crossing criterion. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

private theorem orderedCrossings_of_right_oscillation {ι Ω : Type*} [LinearOrder ι]
    (e : ι → ℝ) (he : StrictMono e) (f : ι → Ω → ℝ) (ω : Ω)
    (t a b : ℝ)
    (hlo : ∀ R, t < R → ∃ q, t < e q ∧ e q < R ∧ f q ω < a)
    (hhi : ∀ R, t < R → ∃ q, t < e q ∧ e q < R ∧ b < f q ω) (k : ℕ) :
    HasOrderedCrossings f a b k ω := by
  have hBuild (k : ℕ) : ∀ R, t < R → ∃ l : List (ι × ι),
      l.length = k ∧ l.Pairwise (fun p q => p.2 < q.1) ∧
      (∀ p ∈ l, p.1 ≤ p.2 ∧ f p.1 ω < a ∧ b < f p.2 ω) ∧
      (∀ p ∈ l, t < e p.1 ∧ e p.1 < R ∧ t < e p.2 ∧ e p.2 < R) := by
    induction k with
    | zero => intro R hR; exact ⟨[], rfl, (by simp), by simp, by simp⟩
    | succ k ih =>
      intro R hR
      obtain ⟨q, htq, hqR, hq⟩ := hhi R hR
      obtain ⟨p, htp, hpq, hp⟩ := hlo (e q) htq
      obtain ⟨l, hlen, hord, hval, hRange⟩ := ih (e p) htp
      refine ⟨l ++ [(p, q)], by simp [hlen], List.pairwise_append.mpr ⟨hord, by simp, ?_⟩, ?_, ?_⟩
      · intro v hv w hw
        have hw' : w = (p, q) := by simpa only [List.mem_singleton] using hw
        subst w
        exact he.lt_iff_lt.mp (hRange v hv).2.2.2
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hval v hv
        · have hv' : v = (p, q) := by simpa only [List.mem_singleton] using hv
          subst v
          exact ⟨(he.lt_iff_lt.mp hpq).le, hp, hq⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · have hh := hRange v hv
          exact ⟨hh.1, hh.2.1.trans (hpq.trans hqR), hh.2.2.1, hh.2.2.2.trans (hpq.trans hqR)⟩
        · have hv' : v = (p, q) := by simpa only [List.mem_singleton] using hv
          subst v
          exact ⟨htp, hpq.trans hqR, htq, hqR⟩
  obtain ⟨l, hlen, hord, hval, _⟩ := hBuild k (t + 1) (by linarith)
  exact ⟨l, hlen, hord, hval⟩

private theorem orderedCrossings_of_left_oscillation {ι Ω : Type*} [LinearOrder ι]
    (e : ι → ℝ) (he : StrictMono e) (f : ι → Ω → ℝ) (ω : Ω)
    (t a b : ℝ)
    (hlo : ∀ L, L < t → ∃ p, L < e p ∧ e p < t ∧ f p ω < a)
    (hhi : ∀ L, L < t → ∃ p, L < e p ∧ e p < t ∧ b < f p ω) (k : ℕ) :
    HasOrderedCrossings f a b k ω := by
  have hBuild (k : ℕ) : ∀ L, L < t → ∃ l : List (ι × ι),
      l.length = k ∧ l.Pairwise (fun p q => p.2 < q.1) ∧
      (∀ p ∈ l, p.1 ≤ p.2 ∧ f p.1 ω < a ∧ b < f p.2 ω) ∧
      (∀ p ∈ l, L < e p.1 ∧ e p.1 < t ∧ L < e p.2 ∧ e p.2 < t) := by
    induction k with
    | zero => intro L hL; exact ⟨[], rfl, (by simp), by simp, by simp⟩
    | succ k ih =>
      intro L hL
      obtain ⟨p, hLp, hpt, hp⟩ := hlo L hL
      obtain ⟨q, hpq, hqt, hq⟩ := hhi (e p) hpt
      obtain ⟨l, hlen, hord, hval, hRange⟩ := ih (e q) hqt
      refine ⟨(p, q) :: l, by simp [hlen], List.pairwise_cons.mpr ⟨?_, hord⟩, ?_, ?_⟩
      · intro v hv
        exact he.lt_iff_lt.mp (hRange v hv).1
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨(he.lt_iff_lt.mp hpq).le, hp, hq⟩
        · exact hval v hv
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨hLp, hpt, hLp.trans hpq, hqt⟩
        · have hh := hRange v hv
          exact ⟨(hLp.trans hpq).trans hh.1, hh.2.1, (hLp.trans hpq).trans hh.2.2.1, hh.2.2.2⟩
  obtain ⟨l, hlen, hord, hval, _⟩ := hBuild k (t - 1) (by linarith)
  exact ⟨l, hlen, hord, hval⟩

/-- Bounded paths with uniformly finite ordered crossings have a finite
strict right limit at every real cut of the time order. -/
theorem exists_right_limit_of_finite_orderedCrossings {ι Ω : Type*} [LinearOrder ι]
    (e : ι → ℝ) (he : StrictMono e) (f : ι → Ω → ℝ) (ω : Ω)
    {C : ℝ} (hBound : ∀ q, |f q ω| ≤ C)
    (hCross : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasOrderedCrossings f (a : ℝ) (b : ℝ) k ω)
    (t : ℝ) : ∃ c : ℝ, Tendsto (fun q => f q ω) (comap e (𝓝[>] t)) (𝓝 c) := by
  let l := comap e (𝓝[>] t)
  have hT : Tendsto e l (𝓝 t) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hSide : ∀ᶠ q in l, t < e q := tendsto_comap.eventually self_mem_nhdsWithin
  refine tendsto_of_no_upcrossings (s := range (Rat.cast : ℚ → ℝ)) Rat.denseRange_cast ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hlo, hhi⟩
    obtain ⟨k, hk⟩ := hCross a b (by exact_mod_cast hab)
    apply hk
    apply orderedCrossings_of_right_oscillation e he f ω t a b
    · intro R hR
      have hr : ∀ᶠ q in l, e q < R := hT.eventually (gt_mem_nhds hR)
      obtain ⟨q, hq, hqr⟩ := (hlo.and_eventually (hSide.and hr)).exists
      exact ⟨q, hqr.1, hqr.2, hq⟩
    · intro R hR
      have hr : ∀ᶠ q in l, e q < R := hT.eventually (gt_mem_nhds hR)
      obtain ⟨q, hq, hqr⟩ := (hhi.and_eventually (hSide.and hr)).exists
      exact ⟨q, hqr.1, hqr.2, hq⟩
  · exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun q => (le_abs_self _).trans (hBound q))
  · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall fun q => (abs_le.mp (hBound q)).1)

/-- The corresponding strict left limits use the same finite-crossing
criterion, with no extra sample exceptional set. -/
theorem exists_left_limit_of_finite_orderedCrossings {ι Ω : Type*} [LinearOrder ι]
    (e : ι → ℝ) (he : StrictMono e) (f : ι → Ω → ℝ) (ω : Ω)
    {C : ℝ} (hBound : ∀ q, |f q ω| ≤ C)
    (hCross : ∀ a b : ℚ, a < b → ∃ k : ℕ, ¬ HasOrderedCrossings f (a : ℝ) (b : ℝ) k ω)
    (t : ℝ) : ∃ c : ℝ, Tendsto (fun q => f q ω) (comap e (𝓝[<] t)) (𝓝 c) := by
  let l := comap e (𝓝[<] t)
  have hT : Tendsto e l (𝓝 t) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hSide : ∀ᶠ q in l, e q < t := tendsto_comap.eventually self_mem_nhdsWithin
  refine tendsto_of_no_upcrossings (s := range (Rat.cast : ℚ → ℝ)) Rat.denseRange_cast ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hlo, hhi⟩
    obtain ⟨k, hk⟩ := hCross a b (by exact_mod_cast hab)
    apply hk
    apply orderedCrossings_of_left_oscillation e he f ω t a b
    · intro L hL
      have hl : ∀ᶠ q in l, L < e q := hT.eventually (lt_mem_nhds hL)
      obtain ⟨q, hq, hqr⟩ := (hlo.and_eventually (hl.and hSide)).exists
      exact ⟨q, hqr.1, hqr.2, hq⟩
    · intro L hL
      have hl : ∀ᶠ q in l, L < e q := hT.eventually (lt_mem_nhds hL)
      obtain ⟨q, hq, hqr⟩ := (hhi.and_eventually (hl.and hSide)).exists
      exact ⟨q, hqr.1, hqr.2, hq⟩
  · exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun q => (le_abs_self _).trans (hBound q))
  · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall fun q => (abs_le.mp (hBound q)).1)

/-- A bounded rational-time supermartingale has simultaneous finite left and
right limits at every real time outside one sample-null set. In particular
the right limit at zero is included. -/
theorem rational_supermartingale_ae_all_oneSided_limits {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Measure Ω} [IsFiniteMeasure ν] {ℱ : Filtration ℚ≥0 m} {Y : ℚ≥0 → Ω → ℝ}
    (hY : Supermartingale Y ℱ ν) {C : ℝ} (hBound : ∀ q, ∀ᵐ ω ∂ν, |Y q ω| ≤ C) :
    ∀ᵐ ω ∂ν, ∀ t : ℝ,
      (∃ c : ℝ, Tendsto (fun q : ℚ≥0 => Y q ω) (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[>] t)) (𝓝 c)) ∧
      (∃ c : ℝ, Tendsto (fun q : ℚ≥0 => Y q ω) (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[<] t)) (𝓝 c)) := by
  filter_upwards [ae_all_iff.mpr hBound, supermartingale_ae_all_rational_finite_orderedCrossings hY hBound]
    with ω hω hCross t
  have hb (q : ℚ≥0) : |-Y q ω| ≤ C := by simpa only [abs_neg] using hω q
  obtain ⟨c, hc⟩ := exists_right_limit_of_finite_orderedCrossings (fun q : ℚ≥0 => (q : ℝ))
    NNRat.cast_strictMono (fun q ω => -Y q ω) ω hb hCross t
  obtain ⟨d, hd⟩ := exists_left_limit_of_finite_orderedCrossings (fun q : ℚ≥0 => (q : ℝ))
    NNRat.cast_strictMono (fun q ω => -Y q ω) ω hb hCross t
  exact ⟨⟨-c, by simpa only [neg_neg] using hc.neg⟩, ⟨-d, by simpa only [neg_neg] using hd.neg⟩⟩

end
end CollisionNoncollision
end
