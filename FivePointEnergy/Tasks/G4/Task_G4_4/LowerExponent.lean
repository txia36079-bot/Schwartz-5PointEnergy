module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.LowerLeft
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.UpperLeft
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.UpperRight
import FivePointEnergy.Tasks.G4.Task_G4_1
import Mathlib.Tactic.NormNum

/-! Critical II on the full broad square for exponents in `[13, 57/4]`. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent

open FivePointEnergy.TaskStatements.G4 (theta)
open FivePointEnergy.TaskStatements.Numerics.G4 (ClosedBox)
open UpperExponent.Certificate (Box PositiveOn)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.LowerExponent

/-- The upper-left quadrant covers the reflected lower-right quadrant by symmetry. -/
private theorem lower_right (upper_left : PositiveOn (lowerRoot.quarter false true)) :
    PositiveOn (lowerRoot.quarter true false) := by
  intro boxes s x y contains
  have s_pos : 0 < s := lt_of_lt_of_le (by norm_num [lowerRoot, Box.real, Box.quarter]) contains.1.1
  have x_pos : 0 < x :=
    lt_of_lt_of_le (by norm_num [lowerRoot, Box.real, Box.quarter]) contains.2.1.1
  have y_pos : 0 < y :=
    lt_of_lt_of_le (by norm_num [lowerRoot, Box.real, Box.quarter]) contains.2.2.1
  have reflected : (lowerRoot.quarter false true).real.Contains s y x :=
    ⟨contains.1, contains.2.2, contains.2.1⟩
  have positive := upper_left boxes s y x reflected
  simpa only [theta, Task_G4_1.axisEnergy_symm s y x s_pos y_pos x_pos] using positive

private theorem root_positive : PositiveOn lowerRoot :=
  PositiveOn.quarter CertificateData.LowerLeft.verified CertificateData.UpperLeft.verified
    (lower_right CertificateData.UpperLeft.verified) CertificateData.UpperRight.verified

public theorem proof : Statement := by
  intro boxes s hs x hx y hy
  apply root_positive boxes s x y
  convert And.intro hs (And.intro hx hy) using 1
  norm_num [lowerRoot, Box.real, ClosedBox.Contains, broadInterval]

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent
