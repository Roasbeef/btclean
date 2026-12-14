import BtcLean.Impl.ISA.X86.VerifyUnlockHashPrepared
import BtcLean.Impl.ISA.X86.EvalHashStack

/-!
  # The x86-64 HASH160 temporary release

  The local digest allocation can be retired only after all 20
  bytes have been transferred into the new payload. Its size comes
  from the live temporary capacity and the source saved by memmove.

  Checked claims:
  * The actual handler publishes the third vector and requests the
    temporary's exact deletion.
  * The pool returns with three live payloads and the array intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

/-- The three occupied slots are in chronological push order. -/
def hashItems (ptr address fresh : Word) (signature key : List UInt8) : Items :=
  [(ptr, signature), (address, key), (fresh, Hash160.hash160 key)]

/-- During the release, protect every original live region, three
payloads and all 96 bytes of the current stack array. -/
def protectedStack (ptr address array fresh : Word) (signature key : List UInt8) : Word → Prop :=
  withRegion (withItems live (hashItems ptr address fresh signature key)) array 96

/-- The release is reached at the checked publication site, after
the interpreter has advanced the occupied prefix to three items. -/
structure Released (signature key : List UInt8) (ptr address array fresh : Word)
    (copied released after : State) : Prop where
  /-- All instructions to the delete target are checked. -/
  path : CheckedTrace permissions copied released
  /-- The instruction pointer names the linked sized delete. -/
  pc : released.pc = coreAMD64SizedDeleteBase
  /-- The callee and return address are available. -/
  text : Mapped released.pc coreAMD64SizedDelete released.mem ∧
    UserSpan permissions.executable released.pc coreAMD64SizedDelete.size
  /-- The saved link and frame are ABI-compatible. -/
  entry : LibraryEntry released (coreAMD64EvalScriptBase + 3093)
  /-- The pointer and length are those of the source digest. -/
  args : released.regs 7 = reader 20 ∧ released.regs 6 = 20
  /-- The source allocation avoids every retained destination byte. -/
  space : StackCopy.DataAllocation (protectedStack ptr address array fresh signature key)
    permissions (reader 20) 20
  /-- The concrete sized-delete response is taken. -/
  reply : respond released = some after
  /-- The response preserves the live storage and callee-saved registers. -/
  abi : GetOp.Resumes (protectedStack ptr address array fresh signature key) released after
  /-- Execution resumes at the following jump. -/
  link : after.pc = coreAMD64EvalScriptBase + 3093
  /-- The interpreter frame and script pointer are intact. -/
  regs : Eval.Live sp (copied.regs 12) after.regs ∧ after.fsBase = 0x6000
  /-- The transfer, stack-end stores and the saved link are explicit. -/
  mem : after.mem = storeLE 8
    (Eval.Hash.stackUpdate copied.mem (array + 48#64) fresh sp (sp + 1984#64))
    (sp - 8) (coreAMD64EvalScriptBase + 3093)
  /-- The complete interpreter image remains mapped. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript after.mem
  /-- The payload count and resolved memmove slot are unchanged. -/
  supply : Supply after.mem 3

/-- The reached return from memmove leads to exactly one release
of the original local digest, at the protected caller's actual link. -/
theorem Transferred.release
    (h : Transferred signature key ptr address array fresh stub copied)
    (base : Dropped signature key ptr address array fresh result returned)
    (ready : Prepared hash signature key ptr address array call copied) :
    ∃ released after, Released signature key ptr address array fresh copied released after := by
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
  have abi := VerifyWitness.resume_abi (protectedStack ptr address array fresh signature key) s 0
  have reply := deleteAt pc
  have image := Eval.preserve path h.code exit.exec
  refine ⟨s, VerifyWitness.resume s 0, path, pc, ?_, libraryEntry rsp direction ret (by decide),
    ⟨src, len⟩, ?_, reply, abi, by rw [abi.1, rsp, ret], ⟨⟨by rw [abi.2.1, rsp]; rfl,
      (abi.2.2.2.1 5 (by decide)).trans rbp, (abi.2.2.2.1 12 (by decide)).trans script⟩,
      abi.2.2.1.trans (seg.trans tls)⟩, mem, image, (h.supply.path path).delete pc reply⟩
  · rw [pc]
    exact ⟨Eval.preserve path ready.target.1 ready.target.2, ready.target.2⟩
  rw [base.slots, base.dup]
  have fits : (Hash160.hash160 key).length ≤ 520 := by rw [Hash160.hash160_length]; decide
  have keep := (base.earlier.append (by simp) fits).belowReader (count := 4)
    (by simp) (by decide)
  exact Core.SequencePool.reader_fresh (cap := 0) access keep (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
