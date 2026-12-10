module

public import SineBetaMom.HyperbolicReflectedRotationTaylor
public import SineBetaMom.HyperbolicEndpointLikelihoodBrownian

@[expose] public section

open scoped NNReal

namespace SineBetaMom

noncomputable def hyperbolicRotationHorizontalPolynomial (u a v : ℝ) : ℝ :=
  hyperbolicRotationCos u*a+hyperbolicRotationSin u*v+
    ∑ i : Fin 3, hyperbolicRotationHorizontalQuadraticCoeff u i *
      brownianQuadraticFeature i 0 (a,v)

theorem hyperbolicRotationHorizontalPolynomial_split {q δ x y : ℝ} (hy : 0 < y)
    (w v e dt : ℝ) (hdt : 0 ≤ dt) :
    let u := (q-x)/y
    let c := δ+1/2
    let K := hyperbolicRotationHorizontalQuadraticCoeff u
    let Ω := brownianPlanarOrthogonal true (hyperbolicRotationCos u) (hyperbolicRotationSin u)
    let z := gaussianRecenter (Real.toNNReal dt) (hyperbolicEndpointShift q δ x y) (w,v)
    hyperbolicRotationHorizontalPolynomial u (w+e) (v-c*dt) =
      (Ω z).1+hyperbolicRotationCos u*e +
        (∑ i : Fin 3, K i*brownianQuadraticFeature i dt (w,v)) +
        (∑ i : Fin 3, K i*(brownianQuadraticFeature i 0 (w+e,v-c*dt) -
          brownianQuadraticFeature i 0 (w,v))) := by
  intro u c K Ω z
  let A := hyperbolicRotationCos u
  let B := hyperbolicRotationSin u
  let C := K 0
  let D := K 1
  let E := K 2
  let v' := v-c*dt
  let θ₁ := hyperbolicEndpointThetaX q δ x y
  let θ₂ := hyperbolicEndpointThetaY q δ x y
  have hz : (Ω z).1 = A*(w-dt*θ₁)+B*(v-dt*θ₂) := by
    dsimp [Ω,z,brownianPlanarOrthogonal,gaussianRecenter,hyperbolicEndpointShift,A,B,θ₁,θ₂]
    rw [max_eq_left hdt]
    ring
  have hθ : A*θ₁+B*θ₂ = δ*B := hyperbolicRotation_horizontal_compensation hy
  have hCE : E = B/2-C := rfl
  rw [hz]
  unfold hyperbolicRotationHorizontalPolynomial
  simp only [Fin.sum_univ_three]
  change A*(w+e)+B*v'+(C*((w+e)^2-0)+D*((w+e)*v')+E*(v'^2-0)) =
    A*(w-dt*θ₁)+B*(v-dt*θ₂)+A*e + (C*(w^2-dt)+D*(w*v)+E*(v^2-dt)) +
      (C*((w+e)^2-0-(w^2-0))+D*((w+e)*v'-w*v)+E*(v'^2-0-(v^2-0)))
  rw [hCE]
  dsimp only [v',c]
  linear_combination dt*hθ

/-- The actual normalized reflected horizontal displacement, with the
Brownian Gaussian recentering and reflection already substituted. -/
theorem abs_hyperbolicReflectedRotationX_step_error_le {q δ x y w v e dt : ℝ}
    (hy : 0 < y) (hdt : 0 ≤ dt)
    (hSmall : (|w|+|v|)+(|e|+|δ+1/2| * dt) ≤ 1/16) :
    let u := (q-x)/y
    let c := δ+1/2
    let A := hyperbolicRotationCos u
    let B := hyperbolicRotationSin u
    let K := hyperbolicRotationHorizontalQuadraticCoeff u
    let z := gaussianRecenter (Real.toNNReal dt) (hyperbolicEndpointShift q δ x y) (w,v)
    let S := |w|+|v|
    let D := |e|+|c| * dt
    |(hyperbolicReflectedRotationX q (x+y*(w+e)) (y*Real.exp (v-c*dt))-
        hyperbolicReflectedRotationX q x y)/hyperbolicReflectedRotationY q x y -
      ((brownianPlanarOrthogonal true A B z).1 + A*e +
        ∑ i : Fin 3, K i*brownianQuadraticFeature i dt (w,v))| ≤
        20*(S+D)^3 + 6*((2*S+D)*D) := by
  intro u c A B K z S D
  let P := hyperbolicRotationHorizontalPolynomial u (w+e) (v-c*dt)
  let L := (hyperbolicReflectedRotationX q (x+y*(w+e)) (y*Real.exp (v-c*dt))-
    hyperbolicReflectedRotationX q x y)/hyperbolicReflectedRotationY q x y
  let Q := (brownianPlanarOrthogonal true A B z).1 + A*e +
    ∑ i : Fin 3, K i*brownianQuadraticFeature i dt (w,v)
  let d := -(c*dt)
  have hd : |d| = |c| * dt := by rw [show d = -(c*dt) from rfl,abs_neg,abs_mul,abs_of_nonneg hdt]
  have hv : v-c*dt = v+d := sub_eq_add_neg v (c*dt)
  have hRadius : |w+e|+|v-c*dt| ≤ S+D := by
    rw [hv]
    calc
      _ ≤ (|w|+|e|)+(|v|+|d|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = _ := by dsimp only [S,D]; rw [hd]; ring
  have hTaylor := abs_hyperbolicReflectedRotationX_step_taylor (q := q) (x := x) hy (hRadius.trans hSmall)
  have hLP : |L-P| ≤ 20*(S+D)^3 := hTaylor.trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hRadius 3) (by norm_num)
  have hP : P-Q = ∑ i : Fin 3, K i*(brownianQuadraticFeature i 0 (w+e,v+d) -
      brownianQuadraticFeature i 0 (w,v)) := by
    change hyperbolicRotationHorizontalPolynomial u (w+e) (v-c*dt)-Q = _
    rw [hyperbolicRotationHorizontalPolynomial_split hy w v e dt hdt]
    dsimp only [Q]
    rw [hv]
    ring
  have hErr : |P-Q| ≤ 6*((2*S+D)*D) := by
    rw [hP]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, 2*((2*S+D)*D) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        apply mul_le_mul (abs_hyperbolicRotationHorizontalQuadraticCoeff_le u i) _
          (abs_nonneg _) (by norm_num)
        simpa only [S,D,hd] using abs_brownianQuadraticFeature_zero_add_sub_le i w v e d
      _ = _ := by simp; ring
  change |L-Q| ≤ _
  rw [show L-Q = (L-P)+(P-Q) by ring]
  exact (abs_add_le _ _).trans (add_le_add hLP hErr)

end SineBetaMom

end
