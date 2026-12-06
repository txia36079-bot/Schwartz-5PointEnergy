module

public import FivePointEnergy.Tasks.G6.FrameDeterminantBounds
public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
import all FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sextic shape certificate whose frame bound comes from the projected determinant. -/

open scoped InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.SexticDeterminantShape

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open LocalNormalForm

def coefficients (b : Block) (f η : ℚ) : ℚ × ℚ × ℚ :=
  let ring := ringLower b
  let cross := crossLower b
  let k₁ := ring^4 + 2*ring^3 + 3*ring^2 + 4*ring + 5
  let k₂ := cross^4 + 4*cross^3 + 12*cross^2 + 32*cross + 80
  let Q := ringCentroidUpper b
  let Z := axialUpper b
  (8*k₂*f, 6 + k₁*(4*(1-η)*f-Q),
    8*k₂*(halfLengthSqBounds b).1 - 3*max 0 (k₁*(4*(η⁻¹-1)*Z+Q)-6))

def check (b : Block) (f η : ℚ) : Bool :=
  let c := coefficients b f η
  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧
    0 < (halfLengthSqBounds b).1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧
    f ≤ 3/2 ∧ f*(3-f) ≤ FrameDeterminantBounds.lower b ∧
    0 < c.1 ∧ 0 < c.2.2 ∧ 147456 < c.1*c.2.1)

private theorem coeff_cast (b : Block) (f η : ℚ) :
    let c := coefficients b f η
    (c.1 : ℝ) = shapeA .g6 (crossLower b) f ∧
    (c.2.1 : ℝ) = shapeC .g6 (ringLower b) f (ringCentroidUpper b) η ∧
    (c.2.2 : ℝ) = shapeD .g6 (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := by
  norm_num [coefficients, shapeA, shapeC, shapeD, potentialCofactor, tangentCofactor,
    PairTangent.slope, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_max,
    Rat.cast_inv]
  constructor
  · ring_nf; simp
  · constructor
    · ring_nf; simp
    · congr 2 <;> ring_nf

theorem sound {b : Block} {f η : ℚ} (h : check b f η = true) : StrictOnBlock .g6 b := by
  obtain ⟨h₀,h₁,h₃,hR,hη,hη₁,hr,hc,hf,hdet,hA,hD,hAC⟩ := of_decide_eq_true h
  intro x hx hd
  have ha := point_unit x 0
  have hb := point_unit x 2
  have hne : point x 0 ≠ point x 2 := by
    intro he
    have hp := (base_mem hx 0 2).2
    have hbase : base (point x 0) (point x 2) = 4 := by
      rw [← he, base, real_inner_self_eq_norm_sq, ha]
      norm_num
    rw [hbase] at hp
    have hR' := Rat.cast_pos (K := ℝ).mpr hR
    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hR'
    linarith only [hp,hR']
  let s := PoleAxis.ofUnit ha hb hne
  let v := point x 1 + point x 3 + point x 4
  let d := ⟪v, s.direction⟫_ℝ
  let w := v - d • s.direction
  have hcen := centroid_decomposition v s.direction s.direction_unit
  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d
      (ringLower b) (crossLower b) f (halfLengthSqBounds b).1 (axialUpper b)
      (ringCentroidUpper b) η :=
    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2,
      FrameDeterminantBounds.frame_le hx s hR f hf hdet, (halfLengthSq_mem hx s).1,
      axial_le hx s hR, ringCentroid_le hx, Rat.cast_nonneg.mpr hr, ringLower_sound hx,
      Rat.cast_nonneg.mpr hc, crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩
  obtain ⟨hA', hC', hD'⟩ := coeff_cast b f η
  have hlA : 0 < shapeA .g6 (crossLower b) f := hA' ▸ Rat.cast_pos.mpr hA
  have hlD : 0 < shapeD .g6 (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD
  have hlAC : (2*PairTangent.slope .g6 2)^2 < shapeA .g6 (crossLower b) f *
      shapeC .g6 (ringLower b) f (ringCentroidUpper b) η := by
    rw [← hA', ← hC']
    norm_num [PairTangent.slope]
    exact_mod_cast hAC
  have hlt := groupedEnergy_gt .g6 hsh hlA hlD hlAC (no_zero_shape hx hd h₀ h₁ h₃ hcen.1)
  change energy PotentialId.g6.potential tbp < energy PotentialId.g6.potential (avatar (parametersOf x))
  rw [energy_eq_groupedEnergy .g6 (avatar (parametersOf x))]
  exact hlt

end FivePointEnergy.Tasks.G6.SexticDeterminantShape
