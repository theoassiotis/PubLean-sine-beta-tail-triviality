module

public import CollisionNoncollision.PathShift
public import CollisionNoncollision.WeightedDeterministicMarkov

/-! Deterministic restart for any finite collection of future observations. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

abbrev CoordinateTest := Time × (Configuration → ℝ)

def pathProduct (t : Time) : List CoordinateTest → Path → ℝ
  | [], _ => 1
  | (s, f) :: l, ω => onState f (ω.val (t + s)) * pathProduct t l ω

private theorem pathProduct_mem_Icc (t : Time) (l : List CoordinateTest)
    (h : ∀ p ∈ l, ∀ x, p.2 x ∈ Icc 0 1) (ω : Path) : pathProduct t l ω ∈ Icc 0 1 := by
  induction l with
  | nil => simp [pathProduct]
  | cons p l ih =>
    have hp := onState_mem_Icc (h p (List.mem_cons_self ..)) (ω.val (t + p.1))
    have hl := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    exact ⟨mul_nonneg hp.1 hl.1,
      (mul_le_mul_of_nonneg_right hp.2 hl.1).trans (by simpa using hl.2)⟩

private theorem measurable_pathProduct_past (t u : Time) (l : List CoordinateTest)
    (h : ∀ p ∈ l, Measurable p.2 ∧ p.1 ≤ u) :
    @Measurable Path ℝ (pathFiltration (t + u)) _ (pathProduct t l) := by
  induction l with
  | nil => exact measurable_const
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    exact ((hp.1.sumElim measurable_const).comp
      (measurable_pathEval_of_le (add_le_add_right hp.2 t))).mul
        (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem integral_pathProduct_reduce {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {θ : Configuration} (hθ : StrongMarkovAt X.laws θ) (t : Time)
    (q p : CoordinateTest) (l : List CoordinateTest) (hpq : p.1 ≤ q.1)
    (hqm : Measurable q.2) (hqb : ∀ x, q.2 x ∈ Icc 0 1)
    (h : ∀ r ∈ p :: l, Measurable r.2 ∧ r.1 ≤ p.1)
    (hb : ∀ r ∈ p :: l, ∀ x, r.2 x ∈ Icc 0 1) :
    (∫ ω, pathProduct t (q :: p :: l) ω ∂X.laws θ) =
      ∫ ω, pathProduct t ((p.1, fun x => p.2 x * transition X.laws (q.1 - p.1) q.2 x) :: l) ω
        ∂X.laws θ := by
  have he : t + p.1 + (q.1 - p.1) = t + q.1 := by rw [add_assoc, add_tsub_cancel_of_le hpq]
  have hEq := integral_weighted_future_at_deterministic_time X hθ (t + p.1) (q.1 - p.1)
    (measurable_pathProduct_past t p.1 (p :: l) h) (pathProduct_mem_Icc t (p :: l) hb) hqm hqb
  rw [he] at hEq
  calc
    _ = _ := (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)).trans hEq
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by
      cases hz : ω.val (t + p.1) with
      | inl γ => simp only [pathProduct, hz, onState, Sum.elim_inl]; ring
      | inr u => simp [pathProduct, hz, onState])

theorem integral_shifted_pathProduct_eq {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {θ : Configuration} (hθ : StrongMarkovAt X.laws θ) (t : Time)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ω.val t ≠ cemetery)
    (hGood : ∀ᵐ ω ∂X.laws θ, ∀ γ, ω.val t = Sum.inl γ → StrongMarkovAt X.laws γ)
    (l : List CoordinateTest) (hs : l.Pairwise (fun q p => p.1 ≤ q.1))
    (hm : ∀ p ∈ l, Measurable p.2) (hb : ∀ p ∈ l, ∀ x, p.2 x ∈ Icc 0 1) :
    (∫ ω, pathProduct t l ω ∂X.laws θ) =
      ∫ ω, onState (fun γ => ∫ η, pathProduct 0 l η ∂X.laws γ) (ω.val t) ∂X.laws θ := by
  let : IsMarkovKernel X.laws := X.markov
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil =>
      apply integral_congr_ae
      filter_upwards [hAlive] with ω hω
      cases he : ω.val t with
      | inl γ => simp [pathProduct, onState]
      | inr u => cases u; exact (hω he).elim
    | cons q l =>
      cases l with
      | nil =>
        have hqm := hm q (List.mem_cons_self ..)
        have hqb := hb q (List.mem_cons_self ..)
        have hbounded := isCompact_Icc.isBounded.subset (range_subset_iff.mpr hqb)
        simp only [pathProduct, mul_one, zero_add]
        exact integral_future_at_deterministic_time_univ hθ t q.1 hqm hbounded
      | cons p l =>
        have hqm := hm q (List.mem_cons_self ..)
        have hqb := hb q (List.mem_cons_self ..)
        have hpq := (List.pairwise_cons.mp hs).1 _ (List.mem_cons_self ..)
        have hp (r : CoordinateTest) (hr : r ∈ p :: l) : Measurable r.2 ∧ r.1 ≤ p.1 := by
          refine ⟨hm r (List.mem_cons_of_mem _ hr), ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs.tail).1 _ hr
        have hpb (r : CoordinateTest) (hr : r ∈ p :: l) := hb r (List.mem_cons_of_mem _ hr)
        let G := transition X.laws (q.1 - p.1) q.2
        let r : CoordinateTest := (p.1, fun x => p.2 x * G x)
        have hSort : (r :: l).Pairwise (fun q p => p.1 ≤ q.1) :=
          List.pairwise_cons.mpr ⟨fun s hs => (hp s (List.mem_cons_of_mem _ hs)).2, hs.tail.tail⟩
        have hMeas (s : CoordinateTest) (hs : s ∈ r :: l) : Measurable s.2 := by
          rcases List.mem_cons.mp hs with rfl | hs
          · exact (hp p (List.mem_cons_self ..)).1.mul (measurable_transition X.laws _ hqm)
          · exact (hp s (List.mem_cons_of_mem _ hs)).1
        have hBound (s : CoordinateTest) (hs : s ∈ r :: l) (x : Configuration) : s.2 x ∈ Icc 0 1 := by
          rcases List.mem_cons.mp hs with rfl | hs
          · have hpx := hpb p (List.mem_cons_self ..) x
            have hG := transition_mem_Icc X x hqm zero_le_one hqb (q.1 - p.1)
            exact ⟨mul_nonneg hpx.1 hG.1, (mul_le_mul_of_nonneg_right hpx.2 hG.1).trans (by simpa using hG.2)⟩
          · exact hpb s (List.mem_cons_of_mem _ hs) x
        have hLen : (r :: l).length < n := by rw [← hn]; simp
        rw [integral_pathProduct_reduce X hθ t q p l hpq hqm hqb hp hpb,
          ih (r :: l).length hLen (r :: l) hSort hMeas hBound rfl]
        apply integral_congr_ae
        filter_upwards [hGood] with ω hω
        cases he : ω.val t with
        | inl γ => exact (integral_pathProduct_reduce X (hω γ he) 0 q p l hpq hqm hqb hp hpb).symm
        | inr _ => rfl

end

end CollisionNoncollision

end
