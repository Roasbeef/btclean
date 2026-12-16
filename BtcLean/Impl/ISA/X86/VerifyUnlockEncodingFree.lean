import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingBuffer

/-!
  # Calling the linked release stub for an indirect push

  Only the indirect representation reaches this path. Both the
  pointer and the released capacity are read from the same object
  the builder populated before deletion.

  Checked claims:
  * The caller passes the allocated buffer in RDI at the resolved jump.
  * The count spill and the actual CALL link leave the object untouched.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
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

variable {i : Nat}

/-- The checked caller reaches the installed free entry with the original
reservation, a readable return link and the spill of its deletion count. -/
structure FreeEntry (array ptr address : Word) (signature key : List UInt8)
    (s stub : State) : Prop where
  /-- The precise reservation is available at the call site. -/
  original : Reserved array ptr address signature key s.mem
  /-- The CALL and the resolved stub are both checked. -/
  trace : CheckedTrace permissions s stub
  /-- The linked stub selects the fixture's service. -/
  pc : stub.pc = freePC
  /-- The argument is the reserved pointer. -/
  arg : stub.regs 7 = signatureBuffer
  /-- The argument is read from the original object. -/
  field : stub.regs 7 = readLE s.mem pushObject 8
  /-- The RSP and DF values satisfy the call convention. -/
  frame : stub.regs 4 = helperSP - 8 ∧ stub.directionFlag = false
  /-- The pushed link is readable at an aligned call and canonical. -/
  link : (stub.regs 4).toNat % 16 = 8 ∧ UserSpan permissions.readable (stub.regs 4) 8 ∧
    readLE stub.mem (stub.regs 4) 8 = coreAMD64EvalCheckSigBase + 846
  /-- The thread pointer remains intact. -/
  tls : stub.fsBase = s.fsBase
  /-- The six saved registers are still live. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → stub.regs j = s.regs j
  /-- The only writes are the deletion count and the CALL link. -/
  mem : stub.mem = storeLE 8 (storeLE 4 s.mem (helperSP + 8) (s.regs 0))
    (helperSP - 8) (coreAMD64EvalCheckSigBase + 846)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked release path reads the original allocated pointer,
saves the count and jumps through the resolved free PLT slot. -/
theorem Reserved.call (reserved : Reserved array ptr address signature key s.mem)
    (source : Source hash s.mem) (size : hash.length = 20)
    (pc : s.pc = coreAMD64EvalCheckSigBase + 832)
    (rsp : s.regs 4 = helperSP) (df : s.directionFlag = false) :
    ∃ stub, FreeEntry array ptr address signature key s stub := by
  obtain ⟨_, q, call, target, tls, mem, top, arg, keep⟩ :=
    freeCall (f := s.flags) (fs := s.fsBase) (source.checkSigCode size)
      (executable (by decide) (by decide +kernel)) rsp (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide))
  rw [← pc] at call
  have path : CheckedTrace permissions s q := call
  obtain ⟨mapped, value⟩ := source.freeCode size
  have ex : UserSpan permissions.executable coreAMD64FreePLTBase coreAMD64FreePLT.size :=
    executable (by decide) (by decide +kernel)
  have slot : readLE q.mem coreAMD64FreeSlot 8 = freePC := by
    rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      DisjointRead.read_store (separate (by decide) (by decide) (by decide)), value]
  have jump := freeArrives (r := q.regs) (f := q.flags) (fs := q.fsBase)
    (Eval.preserve path mapped ex) ex (readable (by decide)) slot (by decide)
  rw [← target] at jump
  refine ⟨{ q with pc := freePC }, reserved, path.trans jump, rfl, ?_, arg,
    ⟨top, path.direction.trans df⟩, ?_, tls, keep, mem⟩
  · obtain ⟨_, _, _, _, reply, field, _⟩ := reserved
    exact arg.trans (field.trans reply.pointer)
  change (q.regs 4).toNat % 16 = 8 ∧ _
  simp only [top, mem, Scan.read_eight]
  exact ⟨by decide, readable (by decide), trivial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
