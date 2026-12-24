import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.ExecuteFalseReturn

/-!
  # A responder as a library on x86-64

  The proofs about btcd's engine describe the runtime by a partial function
  from the state of a call to the state after its return. The proofs about its
  opcodes use a library. A responder is a library with one reply for a call.

  Checked claims:
  * A run with one or two answered conversions is a run with this library.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Execute

/-- The library that answers as the responder does. -/
def Responds (respond : State → Option State) : Library where
  ready s := ∃ t, respond s = some t
  reply s t := respond s = some t

variable {p : Permissions} {protect during last : Word → Prop} {respond : State → Option State}
  {post : State → Prop} {link code ptr len : Word} {s t u : State}

/-- The answered call continues with its one reply. -/
theorem Responds.call (answer : respond s = some t) (rest : Served p (Responds respond) post t) :
    Served p (Responds respond) post s :=
  .call ⟨t, answer⟩ ⟨t, answer⟩ fun u other => by
    obtain rfl : t = u := Option.some.inj (answer.symm.trans other)
    exact rest

/-- A run with one conversion leads to the rest of the run. -/
theorem Responds.conversion (via : ViaConversion p protect respond link code ptr len s u)
    (rest : Served p (Responds respond) post u) : Served p (Responds respond) post s := by
  obtain ⟨call, back, before, -, -, -, -, -, -, -, -, answer, -, -, path⟩ := via
  exact .code before (Responds.call answer (.code path rest))

/-- A run with two conversions leads to the rest of the run. -/
theorem Responds.errors (via : ViaErrors p during last respond s u)
    (rest : Served p (Responds respond) post u) : Served p (Responds respond) post s := by
  obtain ⟨_, first, second⟩ := via
  exact Responds.conversion first (Responds.conversion second rest)

end BtcLean.Impl.ISA.X86
