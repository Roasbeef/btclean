import BtcLean.Impl.ISA.X86.VerifyUnlockHashRemoved
import BtcLean.Impl.ISA.X86.EvalHashReserve

/-!
  # The x86-64 digest allocation after deletion

  The deterministic service recognizes the allocator link used for
  a 20-byte digest. The slot is now free because the prior checked
  delete retired precisely its previous allocation.

  Checked claims:
  * The new request uses the third slot and derives the exact length.
  * The third payload has room without overlapping either survivor,
    the local digest allocation or the array.
  * The loader and allocation counter remain available.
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

/-- The available third array slot and the newly allocated
20-byte payload are separate from the interpreter's live data. -/
structure Recycled (signature key : List UInt8) (ptr address array fresh : Word)
    (returned request alloc : State) : Prop where
  /-- The allocation request follows the actual delete response. -/
  path : CheckedTrace permissions returned request
  /-- The linked target is operator new. -/
  pc : request.pc = coreAMD64OperatorNewBase
  /-- The target bytes are available and executable. -/
  text : Mapped request.pc coreAMD64OperatorNew request.mem ∧
    UserSpan permissions.executable request.pc coreAMD64OperatorNew.size
  /-- The real stack link identifies the allocation site. -/
  entry : LibraryEntry request (coreAMD64EvalScriptBase + 2969)
  /-- RDI gives the measured digest length. -/
  length : request.regs 7 = 20
  /-- The allocator returns this particular payload slot. -/
  reply : respond request = some alloc ∧ alloc.regs 0 = fresh
  /-- The pushed return address and live-set contract hold. -/
  abi : GetOp.Resumes (survivors signature key ptr address array) request alloc
  /-- The new 20-byte range is fresh relative to all live storage. -/
  space : StackCopy.DataAllocation (survivors signature key ptr address array)
    permissions fresh 20
  /-- The caller resumes at the actual saved link. -/
  link : alloc.pc = coreAMD64EvalScriptBase + 2969
  /-- The array slot, copy size and caller registers survive. -/
  saved : alloc.regs 4 = sp ∧ alloc.regs 5 = sp + 1840 ∧
    alloc.regs 12 = returned.regs 12 ∧ alloc.regs 3 = array + 48#64 ∧ alloc.regs 13 = 20 ∧
    alloc.fsBase = 0x6000 ∧ alloc.directionFlag = false
  /-- The service retains the checked empty slot and saved link. -/
  mem : alloc.mem = storeLE 8 (StackCopy.cleared returned.mem (array + 48#64))
    (sp - 8) (coreAMD64EvalScriptBase + 2969)
  /-- The same interpreter bytes survive this response. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript alloc.mem
  /-- The counter already records the third slot. -/
  supply : Supply alloc.mem 3

/-- The delete response leads to a checked allocation of 20 bytes
at the retired payload address without touching the live items. -/
theorem Removed.allocate
    (h : Removed hash signature key ptr address array fresh call result returned) :
    ∃ request alloc, Recycled signature key ptr address array fresh returned request alloc := by
  obtain ⟨r, _, arg, _, frame, _, _, _, stack, _⟩ := h.control
  obtain ⟨top, bp, _, main, tls, clear⟩ := h.release.saved
  have code := region_mapped h.release.image 2899 70
  have exec := region_span frame.exec (by decide +kernel : 2899 + 70 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.allocateCode_eq] at code exec
  have digest := h.digest.1
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  have run := Eval.Hash.reserve (r := returned.regs) (f := returned.flags)
    (fs := returned.fsBase) code exec top bp main (stack.trans arg) h.stack.header digest
    frame.access (readable (by decide)) (h.stack.storage.2.2.2.1.field 48 24 (by decide))
    (writable (by decide) (by decide)) (by decide)
  rw [← show returned.pc = coreAMD64EvalScriptBase + 2899#64 + 0 from h.release.pc] at run
  obtain ⟨_, s, path, target, seg, rsp, rbp, r12, slot, len, size, df, state⟩ := run
  have pc : s.pc = coreAMD64OperatorNewBase := target
  have direction : s.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  have ret : readLE s.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 2969 := by
    rw [state]
    exact Scan.read_eight ..
  have reply := replacementAt pc rsp ret len
  have saved := VerifyWitness.resume_abi (survivors signature key ptr address array) s (payload 2)
  have ex : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size :=
    executable (by decide) (by decide +kernel)
  have pool := h.release.supply.path path
  have next := Eval.preserve path h.release.image frame.exec
  refine ⟨s, VerifyWitness.resume s (payload 2), path, pc, ?_,
    libraryEntry rsp direction ret (by decide), len, ⟨reply, h.release.dup.symm⟩, saved, ?_,
    by rw [saved.1, rsp, ret],
    ⟨by rw [saved.2.1, rsp]; rfl, (saved.2.2.2.1 5 (by decide)).trans rbp,
      (saved.2.2.2.1 12 (by decide)).trans r12, (saved.2.2.2.1 3 (by decide)).trans slot,
      (saved.2.2.2.1 13 (by decide)).trans size, saved.2.2.1.trans (seg.trans tls),
      (VerifyWitness.resume_direction ..).1⟩, state, next, pool⟩
  · rw [pc]
    exact ⟨Eval.preserve path h.release.alloc ex, ex⟩
  rw [h.release.slots, h.release.dup]
  have room := (h.release.earlier.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
  exact room.payloadFresh access (by simp) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
