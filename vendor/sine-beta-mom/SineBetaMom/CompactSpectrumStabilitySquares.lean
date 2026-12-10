module

public import SineBetaMom.SecularProductStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace SineBetaMom

/-- Coordinate convergence of square-summable lists, together with convergence of
their squared norms, gives convergence in the squared `ℓ²` distance. The index type
can include zero padding and the parameter can follow an arbitrary filter. -/
theorem tendsto_tsum_sq_sub_of_coord_and_tsum_sq
    {α ι : Type*} {l : Filter α} {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (hCoord : ∀ i, Tendsto (fun a => r a i) l (𝓝 (s i)))
    (hEnergy : Tendsto (fun a => ∑' i, (r a i)^2) l (𝓝 (∑' i, (s i)^2))) :
    Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0) := by
  classical
  apply tendsto_order.2
  refine ⟨fun t ht => Eventually.of_forall fun a => lt_of_lt_of_le ht
    (tsum_nonneg fun i => sq_nonneg (r a i - s i)), ?_⟩
  intro ε hε
  obtain ⟨F, hF⟩ := eventually_atTop.1 <|
    (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun i => (s i)^2))).2
      (ε / 8) (by positivity)
  let tail (f : ι → ℝ) : ℝ := ∑' i : {i // i ∉ F}, (f i)^2
  have hsTail : tail s < ε / 8 := hF F le_rfl
  have hHead : Tendsto (fun a => ∑ i ∈ F, (r a i - s i)^2) l (𝓝 0) := by
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum F (fun i _ => ((hCoord i).sub (tendsto_const_nhds (x := s i))).pow 2)
  have hTail : Tendsto (fun a => tail (r a)) l (𝓝 (tail s)) := by
    have hFin := tendsto_finsetSum F (fun i _ => (hCoord i).pow 2)
    convert hEnergy.sub hFin using 1
    · funext a
      exact eq_sub_of_add_eq' ((hr a).sum_add_tsum_subtype_compl F)
    · congr 1
      exact eq_sub_of_add_eq' (hs.sum_add_tsum_subtype_compl F)
  have hBound (a : α) :
      (∑' i, (r a i - s i)^2) ≤ (∑ i ∈ F, (r a i - s i)^2) +
        (2 * tail (r a) + 2 * tail s) := by
    have hd := summable_sq_sub_of_summable_sq (hr a) hs
    rw [← hd.sum_add_tsum_subtype_compl F]
    apply add_le_add_right
    have hr' : Summable (fun i : {i // i ∉ F} => (r a i)^2) := (hr a).subtype _
    have hs' : Summable (fun i : {i // i ∉ F} => (s i)^2) := hs.subtype _
    have hle := Summable.tsum_le_tsum (ι := {i // i ∉ F})
      (f := fun i => (r a i - s i)^2)
      (g := fun i => 2 * (r a i)^2 + 2 * (s i)^2)
      (fun i => by nlinarith [sq_nonneg (r a i + s i)]) (hd.subtype _)
      ((hr'.mul_left 2).add (hs'.mul_left 2))
    rw [(hr'.mul_left 2).tsum_add (hs'.mul_left 2), tsum_mul_left, tsum_mul_left] at hle
    exact hle
  have hConv := hHead.add ((hTail.const_mul (2 : ℝ)).add
    (tendsto_const_nhds (x := 2 * tail s)))
  have hSmall : (0 : ℝ) + (2 * tail s + 2 * tail s) < ε := by linarith
  exact ((tendsto_order.1 hConv).2 ε hSmall).mono fun a ha => (hBound a).trans_lt ha

end SineBetaMom

end
