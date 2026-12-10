module

public import SineBetaMom.DiracReflectRotate
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace SineBetaMom

/-- The real coordinate implementation of the path transformation agrees
with the reflected Möbius action in Li–Valkó v1, (70) and Lemma 41. -/
theorem diracReflectRotate_mobius {P : DiracPath} {t : ℝ} (h : 0 < P.y (1-t)) :
    let z : ℂ := ⟨P.x (1-t),P.y (1-t)⟩
    let q : ℂ := P.endpoint
    (⟨(diracReflectRotate P).x t,(diracReflectRotate P).y t⟩ : ℂ) =
      -star ((q*z+1)/(q-z)) := by
  let x := P.x (1-t)
  let y := P.y (1-t)
  let q₀ := P.endpoint
  let q : ℂ := q₀
  let z : ℂ := ⟨x,y⟩
  let d := q₀-x
  let c := q₀^2+1
  let r := diracReflectRadiusSq P (1-t)
  have hqz : q-z ≠ 0 := by
    intro hz
    have hIm := congrArg Complex.im hz
    change (q-z).im = 0 at hIm
    simp [Complex.sub_im, q, z, y] at hIm
    linarith
  have hEq : (q*z+1)/(q-z) = (c : ℂ)/(q-z)-q := by
    field_simp [hqz]
    dsimp [c,q]
    push_cast
    ring
  have hr : r = d^2+y^2 := rfl
  change (⟨q₀-c*d/r,c*y/r⟩ : ℂ) = -star ((q*z+1)/(q-z))
  rw [hEq]
  apply Complex.ext
  · change q₀-c*d/r = -(((c : ℂ)/(q-z)-q).re)
    simp [Complex.div_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, q, z, d]
    rw [hr]
    ring
  · simp [Complex.div_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, q, z]
    rw [hr]
    ring

end SineBetaMom

end
