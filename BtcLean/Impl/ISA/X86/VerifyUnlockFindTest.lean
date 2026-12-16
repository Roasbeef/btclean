import BtcLean.Impl.ISA.X86.VerifyUnlockFindCopy

/-!
  # The deletion loop at the pattern test

  This is the common point for the empty first interval and
  all later retained tokens. The earlier helper call, resolved
  response and final stores refer to a single execution.

  Checked claims:
  * The +265 state describes the old prefix followed by the original bytes.
  * The saved register set, both scripts, guard and return remain live.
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

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

/-- The move is followed by the size stores and the actual prefix copy.
The empty case does not visit the indexed loads or stores. -/
def FindCopied (data : Word) (h n : Nat) (s t : State) : Prop :=
  ∃ stub back, FindShift data h n s stub back ∧ CheckedTrace permissions back t ∧
    FindRetained back data h n t.mem

/-- The surviving reads through one complete append step exclude
only the two local scratch regions. -/
theorem FindCopied.reads (copied : FindCopied data h n s t) (room : h + n ≤ 25) :
    FindReads s.mem t.mem := by
  obtain ⟨_, _, handled, _, prefixBytes⟩ := copied
  exact handled.reads prefixBytes room

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At +265 the cursor is ready for the next pattern comparison.
The result holds all bytes retained up to that position. -/
structure FindTest (hash signature : List UInt8) (buffer : Word) (r : Nat → Word)
    (cursor : Word) (bytes : List UInt8) (deleted : Nat) (s : State) : Prop where
  /-- The next instruction reloads the physical pattern count. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 265
  /-- The stack pointer, guard base and direction flag are restored. -/
  frame : s.regs 4 = findSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- R13 holds the number of removals. -/
  removed : s.regs 13 = word deleted
  /-- R14 addresses the original encoding object. -/
  pattern : s.regs 14 = pushObject
  /-- R15 remains the original script end. -/
  stop : s.regs 15 = scriptCode + 25
  /-- The two input scripts and all required images remain loaded. -/
  inputs : FindObjects hash signature buffer s.mem
  /-- The guard, caller saves, script pointer and link remain intact. -/
  saved : FindSaved r s.mem
  /-- The current cursor and the whole retained prefix are available. -/
  locals : FindLocals s.mem cursor bytes

/-- Each fragment of the original script appends to the current output
before testing the following boundary, leaving both inputs intact. -/
theorem FindLoop.retain {i : Nat}
    (loop : FindLoop hash signature buffer r (scriptCode + word i) cursor bytes deleted s)
    (input : Core.ScriptRange s.mem (scriptCode + word i) cursor frag)
    (size : hash.length = 20) (room : bytes.length + frag.length ≤ 25)
    (within : i + frag.length ≤ 25) :
    ∃ t, FindCopied (scriptCode + word i) bytes.length frag.length s t ∧
      FindTest hash signature buffer r cursor (bytes ++ frag) deleted t := by
  have eq : cursor = scriptCode + word i + word frag.length := by
    rw [← input.distance, BitVec.add_comm (scriptCode + word i), BitVec.sub_add_cancel]
  obtain ⟨stub, back, moved⟩ := (show FindLoop hash signature buffer r (scriptCode + word i)
    (scriptCode + word i + word frag.length) bytes deleted s from eq ▸ loop).shift size room
  obtain ⟨t, steps, pc, tls, rsp, gone, pat, end', copied⟩ :=
    moved.copy loop.inputs size loop.locals.count room within
  have keep := moved.reads copied room
  exact ⟨t, ⟨stub, back, moved, steps, copied⟩, pc,
    ⟨rsp, tls, steps.direction.trans moved.shift.direction⟩,
    gone.trans loop.removed, pat.trans loop.pattern, end'.trans loop.stop,
    keep.inputs loop.inputs size, keep.saved loop.saved,
    moved.append copied room within loop.locals input⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
