module

public import SineBetaMom.CJVerticalPathSource

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

noncomputable def cjVerticalKappa {n : ℕ} (b : ℕ → ℝ) (c ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  max 1 ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k =>
    max (cjVerticalY k x / b k ^ (c - ε)) ((cjVerticalY k x)⁻¹ / b k ^ (-c - ε)))

theorem cjVerticalKappa_pos {n : ℕ} (b : ℕ → ℝ) (c ε : ℝ) (x : Fin n → ℝ) :
    0 < cjVerticalKappa b c ε x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem measurable_cjVerticalY (n k : ℕ) : Measurable (cjVerticalY (n := n) k) := by
  apply Finset.measurable_prod
  intro j _
  simpa only [Real.norm_eq_abs] using (show Measurable (fun x : Fin n → ℝ => x j) from measurable_pi_apply j).norm

theorem measurable_cjVerticalKappa (n : ℕ) (b : ℕ → ℝ) (c ε : ℝ) :
    Measurable (cjVerticalKappa (n := n) b c ε) := by
  apply measurable_const.max
  apply Finset.measurable_range_sup''
  intro k _
  exact ((measurable_cjVerticalY n k).div_const _).max
    ((measurable_cjVerticalY n k).inv.div_const _)

/-- The same measurable positive constant gives both envelopes simultaneously. -/
theorem cjVerticalKappa_envelopes {n k : ℕ} {b : ℕ → ℝ} {c ε : ℝ} {x : Fin n → ℝ}
    (hk : k ≤ n) (hb : 0 < b k) (hy : 0 < cjVerticalY k x) :
    (cjVerticalKappa b c ε x)⁻¹ * b k ^ (c + ε) ≤ cjVerticalY k x ∧
      cjVerticalY k x ≤ cjVerticalKappa b c ε x * b k ^ (c - ε) := by
  have hSup : max (cjVerticalY k x / b k ^ (c - ε))
      ((cjVerticalY k x)⁻¹ / b k ^ (-c - ε)) ≤ cjVerticalKappa b c ε x :=
    (Finset.le_sup' (fun k => max (cjVerticalY k x / b k ^ (c - ε))
      ((cjVerticalY k x)⁻¹ / b k ^ (-c - ε)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  have hu := (le_max_left _ _).trans hSup
  have hl := (le_max_right _ _).trans hSup
  have hB : 0 < b k ^ (c + ε) := Real.rpow_pos_of_pos hb _
  have hneg : b k ^ (-c - ε) = (b k ^ (c + ε))⁻¹ := by
    rw [show -c - ε = -(c + ε) by ring, Real.rpow_neg hb.le]
  have hl' : b k ^ (c + ε) / cjVerticalY k x ≤ cjVerticalKappa b c ε x := by
    convert hl using 1
    rw [hneg]
    field_simp
  constructor
  · have h := (div_le_iff₀ hy).1 hl'
    have hκ := cjVerticalKappa_pos b c ε x
    have h' : b k ^ (c + ε) / cjVerticalKappa b c ε x ≤ cjVerticalY k x :=
      (div_le_iff₀ hκ).2 (by nlinarith)
    simpa only [div_eq_mul_inv, mul_comm] using h'
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos hb _)).1 hu

theorem cjVerticalKappa_tail_subset {n : ℕ} {b : ℕ → ℝ} {c ε R : ℝ}
    (hR : 1 ≤ R) (hb : ∀ k ≤ n, 0 < b k) :
    {x : Fin n → ℝ | R < cjVerticalKappa b c ε x} ⊆
      {x | ∃ k ≤ n, R * b k ^ (c - ε) ≤ cjVerticalY k x ∨
        R * b k ^ (-c - ε) ≤ (cjVerticalY k x)⁻¹} := by
  intro x hx
  have hs : R < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => max (cjVerticalY k x / b k ^ (c - ε))
        ((cjVerticalY k x)⁻¹ / b k ^ (-c - ε))) := by
    exact (lt_max_iff.mp hx).resolve_left (not_lt_of_ge hR)
  have hs' : ¬ ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => max (cjVerticalY k x / b k ^ (c - ε))
        ((cjVerticalY k x)⁻¹ / b k ^ (-c - ε))) ≤ R) := not_le.mpr hs
  rw [Finset.sup'_le_iff] at hs'
  push_neg at hs'
  obtain ⟨k, hk, hkr⟩ := hs'
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine ⟨k, hkn, ?_⟩
  rcases lt_max_iff.mp hkr with hp | hm
  · exact Or.inl (le_of_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos (hb k hkn) _)).1 hp))
  · exact Or.inr (le_of_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos (hb k hkn) _)).1 hm))

/-- Quantitative tightness bound for the positive envelope constant. -/
theorem cjVerticalKappa_tail {n : ℕ} {s t : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j) {lam c d ε C R : ℝ}
    (hlam : 0 < lam) (hsmall : d * lam ≤ ε) (hR : 1 ≤ R)
    (hr₁ : ∀ j, -s j < lam) (hr₂ : ∀ j, lam < t j)
    (hr₃ : ∀ j, -s j < -lam) (hr₄ : ∀ j, -lam < t j)
    (b : ℕ → ℝ) (hb : ∀ k ≤ n, 0 < b k) (hb₁ : ∀ k ≤ n, b k ≤ 1)
    (hPlus : ∀ k ≤ n, cjVerticalMomentProduct s t lam k ≤
      Real.exp C * b k ^ (c * lam - d * lam ^ (2 : ℕ)))
    (hMinus : ∀ k ≤ n, cjVerticalMomentProduct s t (-lam) k ≤
      Real.exp C * b k ^ ((-c) * lam - d * lam ^ (2 : ℕ))) :
    Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))
      {x | R < cjVerticalKappa b c ε x} ≤
      (ENNReal.ofReal (R ^ lam / Real.exp C))⁻¹ +
        (ENNReal.ofReal (R ^ lam / Real.exp C))⁻¹ :=
  (measure_mono (cjVerticalKappa_tail_subset hR hb)).trans
    (cjVertical_envelope_probability hs ht hlam hsmall (lt_of_lt_of_le zero_lt_one hR)
      hr₁ hr₂ hr₃ hr₄ b hb hb₁ hPlus hMinus)

end SineBetaMom

end
