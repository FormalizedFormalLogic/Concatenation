module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Q.Basic
public import Concatenation.ToMathlib.Infinite

/-! # Models of Robinson's arithmetic $\mathsf{Q}$ are infinite -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.RobinsonQ

lemma infinite_of_models (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗤] : Infinite V :=
  .of_injective_of_forall_ne (f := (· + (1 : V))) (fun _ _ ↦ succ_inj) Arithmetic.succ_ne_zero

end FFL.FirstOrder.Arithmetic.RobinsonQ
