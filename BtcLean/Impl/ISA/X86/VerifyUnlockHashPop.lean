import BtcLean.Impl.ISA.X86.VerifyUnlockHashControl
import BtcLean.Impl.ISA.X86.EvalHashPop

/-!
  # The copied-key deletion at the actual x86-64 stack top

  The checked jump and pop operate on the three live items. Only
  the third is hidden, and its stored capacity gives the byte count.

  Checked claims:
  * The pop reaches sized delete with the copy and its exact length.
  * The header end changes to two slots and the call saves +2899.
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

variable {u t entry : State} {r : Nat → Word}

variable {pos : Word}

open Eval.Hash (rejoin rejoinCode_eq popCode_eq)
open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- The checked instruction segment hides the third entry and
passes exactly that allocation to the linked sized delete. -/
structure PopCall (key : List UInt8) (array fresh : Word) (result pop : State) : Prop where
  /-- The locking handler takes the common pop branch. -/
  path : CheckedTrace permissions result pop
  /-- The pinned sized-delete entry is reached. -/
  pc : pop.pc = coreAMD64SizedDeleteBase
  /-- The link points back into the mapped interpreter. -/
  entry : LibraryEntry pop (coreAMD64EvalScriptBase + 2899)
  /-- The frame, script and TLS base are intact. -/
  regs : pop.regs 5 = sp + 1840 ∧ pop.regs 12 = result.regs 12 ∧ pop.fsBase = 0x6000
  /-- The main stack survives in R14. -/
  main : pop.regs 14 = sp + 1984#64
  /-- The address and size come from the popped slot. -/
  args : pop.regs 7 = fresh ∧ pop.regs 6 = word key.length
  /-- Only the occupied end and return link were written. -/
  mem : pop.mem = storeLE 8
    (storeLE 8 result.mem (sp + 1984#64 + 8) (array + 48#64)) (sp - 8)
    (coreAMD64EvalScriptBase + 2899)

/-- The finalized vector and the original stack argument suffice
for the checked pop. The copied key occupies the third slot. -/
theorem Hashed.pop
    (h : Hashed hash signature key array ptr address fresh call result)
    (control : Control r pos result.mem)
    (slots : array = headers 4) (dup : fresh = payload 2) :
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
