import BtcLean.Impl.ISA.RV64.MethodNipRun
import BtcLean.Impl.ISA.RV64.NumberPop
import BtcLean.Impl.ISA.ScriptStackEngine

/-!
  # nipN of btcd on the empty main stack

  PopInt first removes the top item. On an empty stack the removal fails, and
  PopInt returns that error. The proof of PopInt takes this failure as a
  premise. The proof of nipN for every index gives it.

  Checked claims:
  * On an empty stack nipN returns an error and changes only its frame, 16
    bytes of argument slots and the heap.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {G : Ground} {lib : Library}

/-- The removal from an empty stack fails. -/
theorem nip_fails (code : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN))
    (box : BoxCode G lib) (write : Span G.p.writable G.vm 440) : NipFails G lib := by
  intro d s out call deep none stack index room next
  have e := call.stage
  have enter : GoEnter G.p G.H d 24 btcdRV64NipNBase btcdRV64NipN G.I G.start s :=
    ⟨call.pc, e.frame.mapped code.2.1 code.2.2, call.even, call.thread ▸ e.frame.enter le_rfl (by
      change 24 ≤ 48; decide)⟩
  refine (Method.Nip.nip_refuses (i := 0) (xs := []) enter code
    ⟨box.conv, box.jump, box.box, box.type⟩ deep stack (by rw [index]; decide)
    (e.owned write le_rfl (by change 24 ≤ 48; decide)) (e.holds none) room rfl).bind ?_
  exact fun t ⟨back, fault, spent⟩ => next t back spent fault.ne_nil

end BtcLean.Impl.ISA.RV64
