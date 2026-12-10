/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BalancedSliceGeometry
public import CBetaE.EndpointClusterComparison

/-! # The critical endpoint cone inside the original ordered trace slice -/

@[expose] public section

open Finset

namespace CBetaE

/-- Small equal-mass endpoint clusters produce an actual source middle row. -/
theorem cornerRow_mem_orderedUnitRegion (n : ℕ) {u : Fin n → ℝ} {v : Fin (n + 1) → ℝ}
    {L : ℝ} (hL : L ≤ 1 / 4) (hv : v ∈ positiveOrderedCone false (n + 1) L)
    (hu : u ∈ orderedTraceRegion true n (∑ i, v i)) :
    cornerRow n u v ∈ orderedUnitRegion (2 * (n + 1)) := by
  have hU (i : Fin (n + 1)) : 0 < traceRow (∑ j, v j) u i ∧ traceRow (∑ j, v j) u i < L := by
    refine ⟨hu.1 i, ?_⟩
    have hb := Finset.single_le_sum (fun j _ => (hu.1 j).le) (Finset.mem_univ i)
    rw [sum_traceRow] at hb
    exact hb.trans_lt hv.2.2
  have hV (i : Fin (n + 1)) : 0 < v i ∧ v i < L :=
    ⟨hv.1 i, (Finset.single_le_sum (fun j _ => (hv.1 j).le) (Finset.mem_univ i)).trans_lt hv.2.2⟩
  constructor
  · intro i j hij
    obtain ⟨a, rfl⟩ := (cornerFullEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (cornerFullEquiv n).surjective j
    rcases a with a | a <;> rcases b with b | b
    all_goals simp only [cornerFullEquiv_apply, cornerRow_left, cornerRow_right]
    · have hab : a < b := hij
      change 1 - traceRow (∑ i, v i) u b < 1 - traceRow (∑ i, v i) u a
      have h := hu.2 hab
      linarith
    · change v b < 1 - traceRow (∑ i, v i) u a
      linarith [(hU a).2, (hV b).2]
    · have ha := a.isLt
      have hb := b.isLt
      change (n + 1) + a.val < b.val at hij
      omega
    · have hab : a < b := by
        change a.val < b.val
        change (n + 1) + a.val < (n + 1) + b.val at hij
        omega
      exact hv.2.1 hab
  · intro i
    obtain ⟨a, rfl⟩ := (cornerFullEquiv n).surjective i
    rcases a with a | a <;> simp only [cornerFullEquiv_apply, cornerRow_left, cornerRow_right]
    · change 0 < 1 - traceRow (∑ i, v i) u a ∧ 1 - traceRow (∑ i, v i) u a < 1
      constructor <;> linarith [(hU a).1, (hU a).2]
    · exact ⟨(hV a).1, lt_trans ((hV a).2.trans_le hL) (by norm_num)⟩

/-- The source corner is contained in the homogeneous cone. The radius q/4
is only used for its upper bound; it imposes no extra source restriction. -/
theorem cornerRow_sourceCorner (n : ℕ) {u : Fin n → ℝ} {v : Fin (n + 1) → ℝ}
    (hz : cornerRow n u v ∈ orderedUnitRegion (2 * (n + 1))) (hc : inBalancedCorner n (cornerRow n u v)) :
    (u ∈ orderedTraceRegion true n (∑ i, v i)) ∧
      (v ∈ positiveOrderedCone false (n + 1) (((n + 1 : ℕ) : ℝ) / 4)) ∧
      (∀ i, 0 < traceRow (∑ j, v j) u i ∧ traceRow (∑ j, v j) u i ≤ 1 / 4) ∧
      (∀ i, 0 < v i ∧ v i ≤ 1 / 4) := by
  have hU (i : Fin (n + 1)) : 0 < traceRow (∑ j, v j) u i ∧ traceRow (∑ j, v j) u i < 1 / 4 := by
    have hi := hz.2 (cornerFullPosition n (.inl i))
    rw [cornerRow_left] at hi
    have hb : cornerRow n u v (middleLeftIndex n) ≤ cornerRow n u v (cornerFullPosition n (.inl i)) :=
      hz.1.antitone (by change i.val ≤ n; omega)
    rw [cornerRow_left] at hb
    exact ⟨by linarith [hi.2], by linarith [hc.1]⟩
  have hV (i : Fin (n + 1)) : 0 < v i ∧ v i < 1 / 4 := by
    have hi := hz.2 (cornerFullPosition n (.inr i))
    rw [cornerRow_right] at hi
    have hb : cornerRow n u v (cornerFullPosition n (.inr i)) ≤ cornerRow n u v (middleRightIndex n) :=
      hz.1.antitone (by change n + 1 ≤ (n + 1) + i.val; omega)
    rw [cornerRow_right] at hb
    exact ⟨hi.1, hb.trans_lt hc.2⟩
  have horderU : StrictMono (traceRow (∑ i, v i) u) := by
    intro i j hij
    have h := hz.1 (show cornerFullPosition n (.inl i) < cornerFullPosition n (.inl j) from hij)
    rw [cornerRow_left, cornerRow_left] at h
    linarith
  have horderV : StrictAnti v := by
    intro i j hij
    have h := hz.1 (show cornerFullPosition n (.inr i) < cornerFullPosition n (.inr j) from by
      change (n + 1) + i.val < (n + 1) + j.val
      exact Nat.add_lt_add_left hij _)
    simpa only [cornerRow_right] using h
  have hsum : ∑ i, v i < ((n + 1 : ℕ) : ℝ) / 4 := by
    have h := Finset.sum_lt_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => (hV i).2.le)
      ⟨0, Finset.mem_univ _, (hV 0).2⟩
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, one_mul] using h
  exact ⟨⟨(fun i => (hU i).1), horderU⟩, ⟨(fun i => (hV i).1), horderV, hsum⟩,
    (fun i => ⟨(hU i).1, (hU i).2.le⟩), (fun i => ⟨(hV i).1, (hV i).2.le⟩)⟩

theorem cornerRow_cast_append (n : ℕ) (u : Fin n → ℝ) (v : Fin (n + 1) → ℝ) :
    (fun i : Fin ((n + 1) + (n + 1)) => cornerRow n u v (Fin.cast (by omega) i)) =
      Fin.append (fun i => 1 - traceRow (∑ j, v j) u i) v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he : Fin.cast (by omega : (n + 1) + (n + 1) = 2 * (n + 1)) (Fin.castAdd (n + 1) j) =
        cornerFullPosition n (.inl j) := Fin.ext rfl
    rw [he, cornerRow_left, Fin.append_left]
  · have he : Fin.cast (by omega : (n + 1) + (n + 1) = 2 * (n + 1)) (Fin.natAdd (n + 1) j) =
        cornerFullPosition n (.inr j) := Fin.ext rfl
    rw [he, cornerRow_right, Fin.append_right]

theorem selbergKernel_fin_cast {a b : ℕ} (h : a = b) (delta : ℝ) (z : Fin b → ℝ) :
    selbergKernel delta delta delta (fun i : Fin a => z (Fin.cast h i)) = selbergKernel delta delta delta z := by
  subst b
  rfl

theorem selbergKernel_cornerRow (n : ℕ) (delta : ℝ) (u : Fin n → ℝ) (v : Fin (n + 1) → ℝ) :
    selbergKernel delta delta delta (cornerRow n u v) =
      selbergKernel delta delta delta (Fin.append (fun i => 1 - traceRow (∑ j, v j) u i) v) := by
  rw [← selbergKernel_fin_cast (by omega : (n + 1) + (n + 1) = 2 * (n + 1)), cornerRow_cast_append]

end CBetaE

end
