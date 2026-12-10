module

public import SineBetaMom.SzegoTransfer
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open scoped ComplexConjugate

namespace SineBetaMom

private noncomputable def szegoStep (z : ℂ) (p : ℂ × ℂ) (a : ℂ) : ℂ × ℂ :=
  (z*p.1-star a*p.2, p.2-z*a*p.1)

private noncomputable def terminalPairing (z η : ℂ) (p q : ℂ × ℂ) : ℂ :=
  p.2*q.2-z*η*p.1*q.1

private theorem terminalPairing_step_adjoint (z η a : ℂ) (hη : ‖η‖ = 1) (p q : ℂ × ℂ) :
    terminalPairing z η (szegoStep z p a) q =
      terminalPairing z η p (szegoStep z q (-η*star a)) := by
  have hu : η*star η = 1 := by simpa [hη] using Complex.mul_conj' η
  simp only [terminalPairing, szegoStep, star_mul, star_neg, star_star]
  linear_combination (z*a*p.1*q.2)*hu

private theorem terminalPairing_foldl_adjoint (z η : ℂ) (hη : ‖η‖ = 1) (l : List ℂ)
    (p q : ℂ × ℂ) :
    terminalPairing z η (l.foldl (szegoStep z) p) q =
      terminalPairing z η p ((l.reverse.map (fun a => -η*star a)).foldl (szegoStep z) q) := by
  induction l generalizing p q with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.foldl_append,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [ih, terminalPairing_step_adjoint z η a hη]

private theorem szegoPair_eq_foldl (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    szegoPair α z n = (List.ofFn (fun i : Fin n => α i)).foldl (szegoStep z) (1,1) := by
  induction n with
  | zero => simp [szegoPair]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change szegoStep z (szegoPair α z n) (α n) =
      szegoStep z ((List.ofFn (fun i : Fin n => α i)).foldl (szegoStep z) (1,1)) (α n)
    rw [ih]

private theorem reverse_map_ofFn (α : ℕ → ℂ) (n : ℕ) (η : ℂ) :
    (List.ofFn (fun i : Fin n => α i)).reverse.map (fun a => -η*star a) =
      List.ofFn (fun i : Fin n => -η*star (α (n-1-i))) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]

/-- Deterministic coefficient reversal used in Killip–Nenciu Proposition B.2,
expressed for the reversed terminal polynomial. The bilinear boundary pairing
makes the reversal valid at every complex evaluation point. -/
theorem paraorthogonal_reverse_coefficients (α : ℕ → ℂ) (n : ℕ) {η : ℂ} (hη : ‖η‖ = 1) (z : ℂ) :
    paraorthogonal α n η z = paraorthogonal (fun j => -η*star (α (n-1-j))) n η z := by
  let v : ℂ × ℂ := (1,1)
  have hB (p : ℂ × ℂ) : terminalPairing z η p v = terminalPairing z η v p := by
    dsimp [terminalPairing, v]
    ring
  have h (γ : ℕ → ℂ) : paraorthogonal γ n η z =
      terminalPairing z η ((List.ofFn (fun i : Fin n => γ i)).foldl (szegoStep z) v) v := by
    rw [← szegoPair_eq_foldl]
    simp [paraorthogonal, terminalPairing, v]
  rw [h, h, terminalPairing_foldl_adjoint z η hη, reverse_map_ofFn]
  exact (hB _).symm

end SineBetaMom

end
