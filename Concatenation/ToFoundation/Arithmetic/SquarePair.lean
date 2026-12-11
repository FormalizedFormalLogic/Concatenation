module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Pairing.Square
public import Foundation.FirstOrder.Arithmetic.Definability.Definable

/-! # Definability of the pairing $(x + y)^2 + x$ -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

/-- `z` is the pair $(x + y)^2 + x$ of `x` and `y`. -/
def squarePairDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “z x y. z = (x + y) * (x + y) + x”

instance squarePair_defined : 𝚺ᴬ₀-Function₂[V] squarePair via squarePairDef := .mk fun v ↦ by
  simp [squarePairDef, squarePair]

instance squarePair_definable : 𝚺ᴬ₀-Function₂[V] squarePair := squarePair_defined.to_definable

end FFL.FirstOrder.Arithmetic
