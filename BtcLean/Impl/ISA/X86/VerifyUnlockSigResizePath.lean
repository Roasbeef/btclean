import BtcLean.Impl.ISA.X86.VerifyUnlockSigResizeInputs

/-!
  # The allocated header through publication

    The old count comes from the inline script in the matching-key
  path. It selects how many bytes are transferred before the object
  header is overwritten with the external representation.

  Checked claims:
  * The fresh allocation receives the exact former header.
  * The linked helper reaches its guard check with the size biased by 29.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

/-- The checked path copies the old header before the three writes
publish the new allocation in the object. -/
structure PublishedHeader (signature : List UInt8) (ptr : Word) (returned last : State) :
    Prop where
  /-- The linked capacity routine reaches the guard check. -/
  trace : CheckedTrace permissions returned last
  /-- The guard check is at offset 50. -/
  pc : last.pc = coreAMD64PrevectorChangeBase + 50
  /-- Both the TLS pointer and the live frame are unchanged. -/
  frame : last.fsBase = 0x6000 ∧ last.regs 4 = resizeSP
  /-- The three saved operands survive the copy and publication. -/
  args : last.regs 13 = word (Spend.signatureHeader signature).length ∧
    last.regs 14 = word signature.length ∧ last.regs 15 = ptr + word signature.length
  /-- Each transferred byte comes from the former inline script. -/
  stores : ∃ m, Core.Copy.Prefix returned.mem m pushObject signatureBuffer
    (Spend.signatureHeader signature).length (Spend.signatureHeader signature).length ∧
    last.mem = Eval.Signature.published m pushObject signatureBuffer
      (Spend.signatureHeader signature).length
      (Spend.signatureCapacity (Script.pushEncoding signature).length)
  /-- The linked instructions of the epilogue remain mapped. -/
  code : Mapped coreAMD64PrevectorChangeBase coreAMD64PrevectorChange last.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual reply determines the point where the linked helper
publishes the fresh header and enters the common epilogue. -/
theorem Allocated.publish
    (a : Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT)
    (call : PayloadCall signature ptr x stub)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ last, PublishedHeader signature ptr returned last := by
  have frame := a.frame req call cap
  have loaded : Source hash returned.mem := h.source.after fun _ _ ext =>
    frame _ _ (ext.2.storeField 3744 56 (by decide))
  have code := loaded.resizeCode size
  have ex : UserSpan permissions.executable coreAMD64PrevectorChangeBase
      coreAMD64PrevectorChange.size := executable (by decide) (by decide +kernel)
  have range : 0 < (Spend.signatureHeader signature).length ∧
      (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  have small := range.2
  have fresh := a.capacity req large limit
  have room := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).mpr large)
    (Spend.signatureTotal limit)).1
  have write : UserSpan permissions.writable signatureBuffer
      (Spend.signatureHeader signature).length :=
    ⟨by have := fresh.2.1.1; omega, fun i hi => fresh.2.1.2 i (by omega)⟩
  have low : pushObject.toNat < 0x2a000 := by decide
  have high : signatureBuffer.toNat = 0x4600000 := rfl
  obtain ⟨pc, tls, rsp, obj, amt, old, h13, h14, h15⟩ := a.resumed req call large
  obtain ⟨mid, trace, next, seg, copied, held⟩ :=
    resizeTransfer code ex pc a.pointer (by decide) obj old
      (readable (by omega)) write (separate (by omega) (by omega) (by omega)) range.1 small
  obtain ⟨_, last, finish, target, fs, store, top, width, len, endAt⟩ := resizePublish
    (f := mid.flags) (fs := mid.fsBase) (Eval.preserve trace code ex) ex
    ((held 0 (by decide) (by decide)).trans a.pointer)
    ((held 3 (by decide) (by decide)).trans obj)
    ((held 12 (by decide) (by decide)).trans old)
    ((held 5 (by decide) (by decide)).trans amt) small (writable (by decide) (by decide))
  rw [← next] at finish
  have path := trace.trans finish
  refine ⟨last, path, target, ⟨fs.trans (seg.trans tls), ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨mid.mem, copied, store⟩, Eval.preserve path code ex⟩
  · exact top.trans ((held 4 (by decide) (by decide)).trans rsp)
  · exact width.trans ((held 13 (by decide) (by decide)).trans h13)
  · exact len.trans ((held 14 (by decide) (by decide)).trans h14)
  exact endAt.trans ((held 15 (by decide) (by decide)).trans h15)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
