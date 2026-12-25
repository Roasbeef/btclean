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

variable {G : Ground} {lib : Library} {a : StackArea} {m : Memory} {d top : Nat}

/-- The main stack of the engine as the object of a stack method. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Stage.owned (e : Stage G a m)
    (write : Span G.p.writable G.vm 440) (deep : d ≤ a.depth) (fits : top ≤ a.top) :
    ScriptStack.Owned G.p G.H ⟨a.sp, d, top⟩ G.I (G.vm + 288) G.main 1003 m := by
  have limit : Span G.I (G.vm + 288 + 16) 8 := by
    rw [show G.vm + 288 + 16 = G.vm + 304 by bv_decide]
    simpa using e.fixed.2.field 0 8 (by decide)
  exact .ofParts (e.frame.enter deep fits) (e.read.field 288 24 (by decide))
    (write.field 288 24 (by decide)) ⟨e.fixed.1, limit⟩
    (show G.vm + 296 = G.vm + 288 + 8 by bv_decide)
    (e.depth.enter e.frame deep fits) (e.rows.enter e.frame deep fits) e.apart
    ⟨Method.lined_add e.lined.1 (by decide), e.lined.2⟩ (by decide)

/-- The items of the engine as the records of a stack method. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Stage.holds (e : Stage G a m) {items : List Multisig.Item}
    (st : Items G items m) : ScriptStack.Holds m (G.vm + 288) G.main 1003 items := by
  have limit : Span G.I (G.vm + 304) 8 := by simpa using e.fixed.2.field 0 8 (by decide)
  refine .ofStacked st (show G.vm + 296 = G.vm + 288 + 8 by bv_decide)
    ((e.frame.read e.fixed.1).trans e.header.1) ?_
  rw [show G.vm + 288 + 16 = G.vm + 304 by bv_decide]
  exact (e.frame.read limit).trans e.header.2.1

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
