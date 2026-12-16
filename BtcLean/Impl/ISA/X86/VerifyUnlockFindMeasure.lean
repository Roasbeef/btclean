import BtcLean.Impl.ISA.X86.VerifyUnlockFindCall

/-!
  # The size test at the matched FindAndDelete entry

    The two possible size words come from the same canonical push.
  Keep the callee-save writes and the exact physical count until
  the conditional move chooses the payload length.

  Checked claims:
  * The measured count drives the actual compare at +46.
  * The 192-byte frame includes the link, six saves and two spills.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

/-- The six saves and two pointer and guard spills on entry to the
deletion loop leave the rest of the caller's memory unchanged. -/
def findFrame (last first : State) : Memory :=
  initialized (Eval.CheckSig.prologue first.mem findSP first.regs) findSP scriptCode
    (readLE last.mem (0x6000 + 40) 8)

/-- The size comparison is reached from the same builder return with
the actual count, flags, candidate size and saved frame. -/
structure FindMeasured (n : Nat) (last first after : State) : Prop where
  /-- The linked call passed both local objects. -/
  call : FindCall last first
  /-- The incoming register saves and comparison use checked instructions. -/
  trace : CheckedTrace permissions first after
  /-- The comparison result is available at the conditional move. -/
  pc : after.pc = coreAMD64FindAndDeleteBase + 49
  /-- The helper installed its complete initial frame. -/
  mem : after.mem = findFrame last first
  /-- The stack and guard pointers retain their expected values. -/
  frame : after.regs 4 = findSP ∧ after.fsBase = 0x6000
  /-- The two arguments are the caller's actual local scripts. -/
  args : after.regs 7 = scriptCode ∧ after.regs 6 = pushObject
  /-- The load gives the actual physical count word. -/
  raw : after.regs 0 = word (physicalCount n)
  /-- The alternative count subtracts the bias in 32 bits. -/
  sub : after.regs 2 = ((word (physicalCount n) + -29).truncate 32).zeroExtend 64
  /-- The flags record the unsigned comparison with the inline limit. -/
  flags : after.flags = Flags.compare false (word (physicalCount n)) 28

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured size test uses the actual current count of the
signature push and saves its guard from the undisturbed TLS slot. -/
theorem BuiltPush.measure
    (b : BuiltPush hash signature key ptr address array buffer v u s t done last)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ first after, FindMeasured (Script.pushEncoding signature).length last first after := by
  obtain ⟨first, call⟩ := b.pushed.callFind size
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have write : UserSpan permissions.writable findSP 184 := writable (by decide) (by decide)
  obtain ⟨_, middle, steps, pc, fs, saved, rsp, a, c⟩ :=
    save (f := first.flags) (fs := first.fsBase) call.code ex call.frame.1 write
  rw [show coreAMD64FindAndDeleteBase + 0 = coreAMD64FindAndDeleteBase from rfl, ← call.pc] at steps
  change CheckedTrace permissions first middle at steps
  have frame : Scan.Framed last.mem middle.mem findSP 192 := saved.symm ▸ call.savedFrame
  have tls := fs.trans call.frame.2
  have count := (b.count limit).1
  have small : physicalCount (Script.pushEncoding signature).length ≤ 784 := by
    have := Spend.signatureTotal limit
    unfold physicalCount
    split <;> omega
  obtain ⟨_, after, path, stop, keep, mem, top, obj, push, raw, sub, flags⟩ :=
    Eval.Deletion.measure (f := middle.flags) (fs := middle.fsBase)
      (guard := readLE last.mem (0x6000 + 40) 8) (Eval.preserve steps call.code ex) ex
      rsp (a.trans call.args.1) (c.trans call.args.2) write
      (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact frame _ _ (separate (by decide) (by decide) (by decide)))
      (by rw [tls]; exact separate (by decide) (by decide) (by decide))
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans count) small
      (readable (by decide)) (separate (by decide) (by decide) (by decide))
  rw [← pc] at path
  rw [saved] at mem
  exact ⟨first, after, call, steps.trans path, stop, mem, ⟨top, keep.trans tls⟩,
    ⟨obj, push⟩, raw, sub, flags⟩

omit supplied in
/-- Reads outside the call frame agree with the builder's final memory. -/
theorem FindMeasured.kept (h : FindMeasured n last first after) :
    Scan.Framed last.mem after.mem findSP 192 := by
  rw [h.mem, findFrame, initialized]
  iterate 2 apply Scan.Framed.write (by decide)
  exact h.call.savedFrame

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
