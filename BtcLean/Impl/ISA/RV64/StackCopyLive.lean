import BtcLean.Impl.ISA.RV64.StackCopyReturn
import BtcLean.Impl.ISA.RV64.EvalNumeric

/-!
  # Live memory across the RV64 stack copy

  After the reader allocates its buffer, both operator new calls
  and the optional memmove must preserve that buffer as well as
  the original live memory.

  Checked claims:
  * Enlarging the protected set retains the helper entry facts.
  * The checked instructions and all reached runtime calls keep
    each live executable symbol mapped.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {live more : Word → Prop} {response : State → Option State}
  {base sp guard canary fn buf fresh ptr a : Word} {n : Nat} {s t : State}
  {m : Memory} {r : Nat → Word} {code : Array (BitVec 8)}

/-- An additional protected allocation does not change the arguments,
loaded images or permissions of the stack helper. -/
theorem Inputs.mono (env : Inputs p live m r base sp guard canary)
    (includeLive : ∀ x, live x → more x) : Inputs p more m r base sp guard canary :=
  ⟨⟨env.code.span.mono includeLive, env.code.apart, env.code.mapped⟩,
    ⟨env.alloc.span.mono includeLive, env.alloc.apart, env.alloc.mapped⟩,
    env.exec, env.entry, env.stack, env.aligned, env.link, env.frame.mono includeLive,
    env.read, env.write, env.cell, env.inv, env.maximum,
    ⟨env.stackVec.1.mono includeLive, env.stackVec.2⟩, env.point,
    ⟨env.source.1.mono includeLive, env.source.2⟩, env.key.1.mono includeLive, env.key.2⟩

/-- A live executable range survives the actual instruction path and
both allocations, including the optional resolved library call. -/
theorem Calls.mapped (run : Calls p live response base fn sp buf fresh ptr n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨mid, ⟨first, alloc, data⟩, move⟩ := run
  have protectedCode := priorLive fresh span
  have before := data.mapped (alloc.mapped image ex span) ex protectedCode
  unfold ViaCopy at move
  split at move
  · exact move.mapped before ex.2
  obtain ⟨call, path, _, _, _, _, _, _, resume, _⟩ := move
  exact resume.2.2.mapped protectedCode (path.mapped before ex.2)

end BtcLean.Impl.ISA.RV64.StackCopy
