import BtcLean.Impl.ISA.X86.VerifyUnlockCompareStack

/-!
  # Returning from either EQUALVERIFY operand release

  The checked call overwrites the occupied end and the pushed
  link. Both operands are twenty-byte heap allocations. The concrete
  sized-delete responder leaves the rest of memory unchanged.

  Checked claims:
  * Either call returns with the saved comparison byte and stack object.
  * All reads outside those two writes retain their original values.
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

variable {u : State} {finish link : Word} {saved : Nat}

/-- One linked release updates the end of the stack, passes the
selected payload and returns to the exact caller link. -/
structure OperandRelease (v : State) (finish ptr link : Word) (saved : Nat)
    (u : State) : Prop where
  /-- The reached delete has executable text, the correct ABI and a concrete reply. -/
  via : ∃ pop, CheckedTrace permissions v pop ∧
    Eval.Equal.AtDelete v.mem v.regs sp v.fsBase (sp + 1984#64) finish ptr link saved pop ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete pop.mem ∧
    UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size ∧
    LibraryEntry pop link ∧ respond pop = some u ∧ GetOp.Resumes live pop u
  /-- Control resumes at the specified instruction. -/
  pc : u.pc = link
  /-- The script and frame registers survive the release. -/
  regs : Eval.Live sp (registers 6) u.regs
  /-- The original thread segment survives the release. -/
  tls : u.fsBase = 0x6000
  /-- The direction flag is clear on return. -/
  direction : u.directionFlag = false
  /-- The stack address remains in the specified saved register. -/
  stack : u.regs saved = sp + 1984#64
  /-- The result byte survives in R13. -/
  same : u.regs 13 = v.regs 13
  /-- Memory contains exactly the new end and saved link writes. -/
  mem : u.mem = Eval.Equal.popped v.mem sp (sp + 1984#64) finish link

/-- A checked pop of either twenty-byte operand takes the mapped
sized delete and resumes with the comparison intact. -/
theorem releaseOperand (path : CheckedTrace permissions v pop)
    (edge : Eval.Equal.AtDelete v.mem v.regs sp v.fsBase (sp + 1984#64) finish ptr link saved pop)
    (which : saved ∈ [3, 5, 12, 13, 14, 15]) (user : link.toNat < 2 ^ 47)
    (df : v.directionFlag = false) (script : v.regs 12 = registers 6) (seg : v.fsBase = 0x6000)
    (image : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete v.mem) :
    ∃ u, OperandRelease v finish ptr link saved u := by
  obtain ⟨pc, tls, top, bp, arg, byte, stack, _, _, mem⟩ := id edge
  have ex : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have slot : readLE pop.mem (sp - 8) 8 = link := by
    rw [mem, Eval.Equal.popped]
    exact Btcd.RiscV.readLE_store64 _ _ _
  have entry := libraryEntry top (path.direction.trans df) slot user
  have abi := VerifyWitness.resume_abi live pop 0
  have keep := abi.2.2.2.1
  refine ⟨VerifyWitness.resume pop 0, ⟨pop, path, edge, Eval.preserve path image ex, ex, entry,
    deleteAt pc, abi⟩, entry.2.2.2.2.1, ⟨?_, (keep 5 (by decide)).trans bp,
    (keep 12 (by decide)).trans (arg.trans script)⟩, tls.trans seg,
    (VerifyWitness.resume_direction ..).1, (keep _ which).trans stack,
    (keep 13 (by decide)).trans byte, mem⟩
  rw [abi.2.1, top]
  rfl

/-- Reads outside the pushed return address and occupied end
are unaffected by either linked release. -/
theorem OperandRelease.readAt (h : OperandRelease v finish ptr link saved u)
    (lo : DisjointRead (sp - 8) 8 a n) (hi : DisjointRead (sp + 1992#64) 8 a n) :
    readLE u.mem a n = readLE v.mem a n := by
  rw [h.mem, Eval.Equal.popped, lo.read_store]
  exact hi.read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
