import BtcLean.Impl.ISA.LoopBody
import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.RV64.LoopInline

/-!
  # The frame of btcd's RV64 dispatcher at the block of an opcode

  The dispatcher handles some opcodes itself. This module gives the facts that
  their blocks start with, and it turns the facts at the end of a block into the
  contract of the dispatcher.

  Checked claims:
  * At the block, the frame of the dispatcher is open and holds its return link.
  * If the link is still there at the end, the result of the opcode is enough
    for the dispatcher.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Body ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {j : Job} {v : Visit} {s t : State} {back cost : Nat} {rs : List (Word × Nat)}
  {l : List (Nat × Word)} {rule : StackRule} {heap : Memory}

/-- The frame of the dispatcher at the block. -/
theorem open_frame {m : Memory} (h : Given (j.under 104) v m) :
    Body (ground j v m) (v.a.sp - word 104) j.need 104 40 (home (ground j v m)) m 0
      [(0, readLE m (v.a.sp - word 104) 8)] m :=
  h.body (by have : j.need + 104 ≤ v.a.depth := h.area.1; omega) rfl fun _ h => h

/-- A register that the switch leaves alone. -/
theorem Landed.same {op : UInt8} {vm : Word} {data : Multisig.Item} {r : Nat → Word}
    (h : Landed op vm data r) (one : op ≠ 97) (two : op ≠ 105) : r 10 = vm ∧
      r 11 = record btcdRV64OpcodesBase op ∧ r 12 = data.ptr ∧ r 13 = word data.bytes.length ∧
        r 14 = word data.cap := by
  obtain ⟨q, ⟨vm, rec, ptr, len, cap⟩, regs⟩ := h
  have same {k : Nat} (far : 8 < k) : r k = q k :=
    (regs k (by omega)).trans (settled_quiet one two (.inr far))
  exact ⟨(same (by decide)).trans vm, (same (by decide)).trans rec, (same (by decide)).trans ptr,
    (same (by decide)).trans len, (same (by decide)).trans cap⟩

/-- The end of a block. -/
theorem AtLeave.of (resumes : Resumes back)
    (pc : t.pc = btcdRV64DispatchOpcodeBase + word back)
    (stack : t.regs 2 = v.a.sp - word 104) (thread : t.regs 27 = v.g) (mem : t.mem = heap)
    (b : Body (ground j v s.mem) (v.a.sp - word 104) j.need 104 40 rs s.mem cost l heap)
    (link : l.lookup 0 = some (readLE s.mem (v.a.sp - word 104) 8))
    (done : After (j.under 104) v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st)
      (t.regs 10) heap) : AtLeave j v s t := by
  subst mem
  refine ⟨back, resumes, pc, stack, thread, ?_, done⟩
  have kept := b.words.get link
  rwa [show v.a.sp - word 104 + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at kept

/-- The end of a block that has the effect of a function called at the frame of
the dispatcher. -/
theorem AtLeave.lower (resumes : Resumes back)
    (pc : t.pc = btcdRV64DispatchOpcodeBase + word back)
    (stack : t.regs 2 = v.a.sp - word 104) (thread : t.regs 27 = v.g) (mem : t.mem = heap)
    (given : Given (j.under 104) v s.mem)
    (done : After j (v.lower 104) s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st)
      (t.regs 10) heap) : AtLeave j v s t := by
  subst mem
  have low : Given j (v.lower 104) s.mem := given.lower (fun _ _ => rfl) rfl
  have link : readLE t.mem (v.a.sp - word 104) 8 = readLE s.mem (v.a.sp - word 104) 8 :=
    (After.link low done :)
  have all := After.raise given (by decide) .refl done
  exact ⟨back, resumes, pc, stack, thread, link, all⟩

/-- The end of a block that works on the main stack and returns nil. -/
theorem AtLeave.stack (resumes : Resumes back)
    (pc : t.pc = btcdRV64DispatchOpcodeBase + word back)
    (sp : t.regs 2 = v.a.sp - word 104) (thread : t.regs 27 = v.g) (mem : t.mem = heap)
    (b : Body (ground j v s.mem) (v.a.sp - word 104) j.need 104 40 rs s.mem cost l heap)
    (link : l.lookup 0 = some (readLE s.mem (v.a.sp - word 104) 8))
    (given : Given (j.under 104) v s.mem) (same : OnStack j.ctx v.op rule) (nil : t.regs 10 = 0)
    (done : StackAfter (j.under 104) v s.mem (rule v.data.bytes v.st.stack) 0 heap) :
    AtLeave j v s t :=
  .of resumes pc sp thread mem b link (nil ▸ OnStack.after (j := j.under 104) same given done)

end BtcLean.Impl.ISA.RV64.Loop
