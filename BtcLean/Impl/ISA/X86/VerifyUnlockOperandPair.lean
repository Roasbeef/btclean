import BtcLean.Impl.ISA.X86.VerifyUnlockCompareControl

/-!
  # The two EQUALVERIFY releases in the concrete caller

  Both calls use the actual occupied end of a four-slot array.
  The third slot is recovered from the shortened stack after the
  fourth operand has been released.

  Checked claims:
  * The literal and computed digest take the linked release path
    in order. Both payloads are disjoint from the surviving data.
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
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

/-- The regions retained by either release include the empty
reader's capacity, all preceding items and the entire stack array. -/
def releaseLive (array : Word) (items : Items) : Word → Prop :=
  withRegion (withItems (withRegion live (reader 20) 20) items) array 96

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first release passes the fourth item, whose 20-byte
allocation is distinct from the reader, header array and prefix. -/
theorem Compared.popLiteral (h : Compared hash signature key ptr address array fresh v back out)
    (start : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) :
    DataAllocation (releaseLive array (hashItems ptr address fresh signature key))
      permissions (payload 3) 20 ∧
    ∃ first, OperandRelease out (array + 72) (payload 3) (coreAMD64EvalScriptBase + 17816) 15
      first := by
  obtain ⟨_, _, _, pushed, _, handler⟩ := start.1
  obtain ⟨_, image, del, obj⟩ := handler.loaded size h.reads
  have space : DataAllocation (releaseLive array (hashItems ptr address fresh signature key))
      permissions (payload 3) 20 := by
    rw [pushed.1]
    have room := (pushed.2.1.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
    exact room.payloadFresh access (by simp [hashItems]) (by decide)
  have header : Core.Output.Holds out.mem (array + 72) (payload 3)
      (payload 3 + word hash.length) hash := h.stack.storage.1 3 (by simp [hashItems])
  have item := header.1
  rw [size, show word 20 = 20 from rfl] at item
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 17771 45
  have fetch := region_span ex (by decide +kernel : 17771 + 45 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Equal.literal_eq] at text fetch
  have run := Eval.Equal.popLiteral (f := out.flags) (fs := out.fsBase) text fetch rfl
    h.regs.1 h.regs.2.1 h.bounds.1 h.bounds.2 obj item space.1.1
    (readable (by decide)) (writable (by decide) (by decide)) h.stack.storage.2.2.1.2.1
    (h.stack.apart (held (by decide))) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 17771#64 + 0 = out.pc from h.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact ⟨space, releaseOperand path edge (by decide) (by decide) h.direction h.regs.2.2 h.tls del⟩

/-- The second release passes the computed key hash at the
new top, and keeps both original unlocking items live. -/
theorem Compared.popDigest (h : Compared hash signature key ptr address array fresh v back out)
    (start : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) (dup : fresh = payload 2)
    (prior : Earlier live [(ptr, signature), (address, key)])
    (release : OperandRelease out (array + 72) (payload 3) (coreAMD64EvalScriptBase + 17816) 15
      first) :
    DataAllocation (releaseLive array [(ptr, signature), (address, key)]) permissions fresh 20 ∧
    ∃ second, OperandRelease first (array + 48) fresh (coreAMD64EvalScriptBase + 17868) 14
      second := by
  obtain ⟨_, _, _, pushed, _, handler⟩ := start.1
  obtain ⟨_, image, del, obj⟩ := handler.loaded size (h.reads.after release)
  have space : DataAllocation (releaseLive array [(ptr, signature), (address, key)])
      permissions fresh 20 := by
    rw [pushed.1, dup]
    have room := (prior.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
    exact room.payloadFresh access (by simp) (by decide)
  have main := popStack h.stack (by simp [hashItems]) release.mem
  have header : Core.Output.Holds first.mem (array + 48) fresh
      (fresh + word (Hash160.hash160 key).length) (Hash160.hash160 key) :=
    main.storage.1 2 (by simp [hashItems])
  have item := header.1
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at item
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 17816 52
  have fetch := region_span ex (by decide +kernel : 17816 + 52 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Equal.digest_eq] at text fetch
  have run := Eval.Equal.popDigest (f := first.flags) (fs := first.fsBase) text fetch rfl
    release.regs.1 release.regs.2.1 release.stack obj main.header item space.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    main.storage.2.2.1.2.1 (main.apart (held (by decide))) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 17816#64 + 0 = first.pc from release.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact ⟨space, releaseOperand path edge (by decide) (by decide)
    release.direction release.regs.2.2 release.tls del⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
