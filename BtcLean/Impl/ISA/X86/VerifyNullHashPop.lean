import BtcLean.Impl.ISA.X86.VerifyNullDigest
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRemoved

/-!
  # The duplicated key's actual delete request

  The jump from the hash finalizer reaches the ordinary pop. The
  source header is the third occupied stack item.

  Checked claims:
  * The checked call selects exactly the key copy and its original length.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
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
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

open Eval.Hash (rejoin rejoinCode_eq popCode_eq)

/-- The finalized vector and the original stack argument suffice
for the checked pop. The copied key occupies the third slot. -/
theorem NullHashed.pop
    (h : NullHashed hash key array fresh call result)
    (control : Control r pos result.mem)
    (slots : array = Core.SequencePool.headers 4) (dup : fresh = Core.SequencePool.payload 2) :
    ∃ pop, PopCall key array fresh result pop := by
  have code := region_mapped h.code 9658 5
  have exec := region_span h.exec (by decide +kernel : 9658 + 5 ≤ coreAMD64EvalScript.size)
  rw [← rejoinCode_eq] at code exec
  have jump := rejoin (r := result.regs) (f := result.flags) (fs := result.fsBase)
    code exec (by decide)
  rw [← show result.pc = coreAMD64EvalScriptBase + 9658#64 + 0 from h.pc] at jump
  obtain ⟨_, s, trace, pc, fs, regs, mem⟩ := jump
  have image := region_mapped h.code 2843 56
  have ex := region_span h.exec (by decide +kernel : 2843 + 56 ≤ coreAMD64EvalScript.size)
  rw [← popCode_eq] at image ex
  have arg : readLE result.mem (sp + 160#64) 8 = sp + 1984#64 :=
    control.2.2.2.2.2.2.1.trans control.1
  have run := Eval.Hash.pop (r := result.regs) (f := s.flags) (fs := s.fsBase)
    (n := key.length) (fresh := fresh) image ex h.top.1 h.top.2.1 arg h.stack.header
    (h.stack.storage.1 2 (by simp)).1 (by rw [dup]; decide) (readable (by decide))
    (readable (by decide)) (writable (by decide) (by decide))
    (by rw [slots]; exact readable (by decide)) (h.stack.apart (held (by decide)))
    (writable (by decide) (by decide))
    (by decide)
  rw [← show s.pc = coreAMD64EvalScriptBase + 2843#64 + 0 from pc, ← regs, ← mem] at run
  obtain ⟨_, del, path, target, tls, top, bp, script, main, ptr, len, df, writes⟩ := run
  have clear : del.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df, regs]
    exact h.saved.2.2
  have link : readLE del.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 2899 := by
    rw [writes]
    exact Scan.read_eight ..
  exact ⟨del, trace.trans path, target, libraryEntry top clear link (by decide),
    ⟨bp, by rw [script, regs], tls.trans (fs.trans h.top.2.2)⟩, main, ⟨ptr, len⟩,
    by rw [mem] at writes; exact writes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
