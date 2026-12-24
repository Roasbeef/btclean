import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashPrepared
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRelease

/-!
  # OP_HASH160 publication with an empty key, release

  The second occupied slot holds a null vector throughout this
  operation.

  Checked claims:
  * Core publishes the digest and requests release of its temporary.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

/-- The reached return from memmove leads to exactly one release
of the original local digest, at the protected caller's actual link. -/
theorem releaseZeroKey
    (h : Transferred signature [] (signatureSlot signature) 0 array fresh stub copied)
    (base : ZeroKeyDropped signature array fresh result returned)
    (ready : ZeroKeyPrepared hash signature array call copied) :
    ∃ released after, Released signature [] (signatureSlot signature) 0 array fresh copied released
        after := by
  obtain ⟨r, _, head, _, exit, _, _, _, arg, _⟩ := ready.control
  obtain ⟨top, bp, slot, buf, size, tls⟩ := h.saved
  have code := region_mapped h.code 3032 66
  have exec := region_span exit.exec (by decide +kernel : 3032 + 66 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.stackCode_eq] at code exec
  have frame := ready.stack.apart (held (a := sp) (n := 1848) (by decide))
  have gap := ready.stack.apart (held (a := sp + 1984#64) (n := 24) (by decide))
  have run := Eval.Hash.install (r := copied.regs) (f := copied.flags) (fs := copied.fsBase)
    code exec top bp slot buf size h.value.1 (arg.trans head) ready.stack.header.2.1 ready.cap
    exit.access (writable (by decide) (by decide))
    (readable (by decide)) (writable (by decide) (by decide))
    (ready.stack.storage.2.2.2.1.field 48 24 (by decide))
    (frame.field 48 24 (by decide)).flip (gap.field 48 24 (by decide)).flip
    (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
    (by decide)
  rw [← show copied.pc = coreAMD64EvalScriptBase + 3032#64 + 0 from h.pc] at run
  obtain ⟨_, s, path, target, seg, rsp, rbp, script, src, len, df, mem⟩ := run
  have pc : s.pc = coreAMD64SizedDeleteBase := target
  have direction : s.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact h.value.2
  have ret : readLE s.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 3093 := by
    rw [mem]
    exact Scan.read_eight ..
  have abi := VerifyWitness.resume_abi (protectedStack (signatureSlot signature) 0 array fresh
      signature []) s 0
  have reply := deleteAt pc
  have image := Eval.preserve path h.code exit.exec
  refine ⟨s, VerifyWitness.resume s 0, path, pc, ?_, libraryEntry rsp direction ret (by decide),
    ⟨src, len⟩, ?_, reply, abi, by rw [abi.1, rsp, ret], ⟨⟨by rw [abi.2.1, rsp]; rfl,
      (abi.2.2.2.1 5 (by decide)).trans rbp, (abi.2.2.2.1 12 (by decide)).trans script⟩,
      abi.2.2.1.trans (seg.trans tls)⟩, mem, image, (h.supply.path path).delete pc reply⟩
  · rw [pc]
    exact ⟨Eval.preserve path ready.target.1 ready.target.2, ready.target.2⟩
  rw [base.slots, base.dup]
  have fits : (Hash160.hash160 []).length ≤ 520 := by rw [Hash160.hash160_length]; decide
  have keep := (base.earlier.append (by simp) fits).belowReader (count := 4)
    (by simp) (by decide)
  exact Core.SequencePool.reader_fresh (cap := 0) access keep (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
