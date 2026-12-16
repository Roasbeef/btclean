import BtcLean.Impl.ISA.X86.VerifyUnlockFindLast

/-!
  # Recovering the temporary after the last shift

  The zero-count reply leaves the memory at the actual import
  intact. The next size store is separate from the four retained
  bytes, the guard and the original 25-byte destination.

  Checked claims:
  * The direct size test reaches the vector copy with count four.
  * The same active bytes and original object remain available.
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

variable {i : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At +1025 the source has four bytes and the original script is
still the destination. The caller values identify both real objects. -/
structure FindSealed (hash signature : List UInt8) (buffer : Word) (r : Nat → Word)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The next block copies the vectors. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 1025
  /-- The helper has restored its frame, thread base and forward direction. -/
  frame : s.regs 4 = findSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- RBP names the new length and R13 the deletion count. -/
  counts : s.regs 5 = 4 ∧ s.regs 13 = 1
  /-- Both input scripts and the text survive. -/
  inputs : FindObjects hash signature buffer s.mem
  /-- The saved registers, guard and link remain intact. -/
  saved : FindSaved r s.mem
  /-- The retained bytes are loaded from the actual temporary. -/
  source : Core.ScriptRange s.mem (findSP + 80) (findSP + 84) bytes

/-- Exhaustion bypasses the trailing byte loop after updating the
temporary count. The original length then selects inline publication. -/
theorem FindLastMove.sealed (moved : FindLastMove s stub back)
    (read : FindRead hash signature buffer r 25 0 bytes 1 false s)
    (size : hash.length = 20) (len : bytes.length = 4) :
    ∃ t, CheckedTrace permissions back t ∧ FindReads s.mem t.mem ∧
      FindSealed hash signature buffer r bytes t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have frame : FindReads s.mem back.mem :=
    fun a k low _ => moved.frame _ _ (low.storeField 88 16 (by decide))
  have input := frame.inputs read.inputs size
  have count := read.locals.count
  rw [len] at count
  have same := (moved.frame (findSP + 108) 4
    (separate (by decide) (by decide) (by decide))).trans count
  obtain ⟨link, top, _, _⟩ := moved.shift.resumed
  obtain ⟨endAt, left, one⟩ := moved.registers
  obtain ⟨_, u, steps, site, fs, mem, rsp, value, held⟩ :=
    sealCount (fs := back.fsBase) (f := back.flags) (input.source.findCode size)
      ex top left endAt.symm same (readable (by decide)) (writable (by decide) (by decide))
  rw [← link] at steps
  change CheckedTrace permissions back u at steps
  have reads : FindReads s.mem u.mem := by
    apply frame.trans
    rw [mem]
    intro a k _ high
    exact (high.storeField 84 4 (by decide)).read_store _ _
  have active := reads.inputs read.inputs size
  have saved := reads.saved read.saved
  obtain ⟨_, t, jump, pc, tls, kept, stack, width, result⟩ :=
    publishTest (fs := u.fsBase) (f := u.flags) (active.source.findCode size)
      ex rsp saved.1 active.length (readable (by decide)) (readable (by decide))
  rw [← site] at jump
  have path : CheckedTrace permissions back t := steps.trans jump
  refine ⟨t, path, by rw [kept]; exact reads, pc,
    ⟨stack, tls.trans (fs.trans moved.thread), path.direction.trans moved.shift.direction⟩,
    ⟨width.trans value, result.trans (held.trans one)⟩, kept ▸ active, kept ▸ saved, ?_⟩
  rw [kept, mem]
  have stored := read.locals.output
  rw [len, show findSP + 80 + word 4 = findSP + 84 from rfl] at stored
  apply stored.after
  intro j hj
  have safe : Scan.Framed back.mem (storeLE 4 back.mem (findSP + 108) 4) (findSP + 108) 4 :=
    fun _ _ gap => gap.read_store _ _
  exact (safe.byte (n := 4) (separate (by decide) (by decide) (by decide))
    (show j < 4 by omega)).trans (moved.frame.byte (n := 4)
      (separate (by decide) (by decide) (by decide)) (show j < 4 by omega))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
