module

public import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Checker

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent

open UpperExponent.Certificate (Box)

/-- Root of the certificate for the lower exponent slice of Critical II. -/
@[expose] public def lowerRoot : Box := ⟨13, 57 / 4, 43 / 64, 43 / 64, 21 / 64⟩

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent
