import BtcLean.Impl.ISA.X86.VerifyNullFindCompare

/-!
  # The empty-signature search reaches the instruction reader

  Checked claims:
  * Every live boundary skips the one-byte pattern, including the start of the hash push.
  * At the end of the program the length check bypasses the comparison.
  * The reader receives the original program, empty-signature push and zero deletion count.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader receives exactly the unconsumed suffix and both
original script objects at the common branch target. -/
structure NullFindReady (hash : List UInt8) (r : Nat → Word)
    (i : Nat) (bytes : List UInt8) (s : State) : Prop where
  /-- The next instruction prepares the token read. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 377
  /-- The guard base and direction flag persist. -/
  frame : s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- Both length registers, cursor and count reflect the decision. -/
  slots : FindSlots i 0 s
  /-- The program, pattern and mapped code are unchanged. -/
  inputs : NullFindObjects hash s.mem
  /-- The caller state and return link remain available. -/
  saved : FindSaved r s.mem
  /-- The spill and inline result agree with the actual cursor. -/
  locals : FindLocals s.mem (lockAt i) bytes

/-- Reaching the reader through the same checked prefix preserves the
outer frame and both scripts across the comparison. -/
theorem NullFindTest.ready
    (test : NullFindTest hash r cursor bytes s)
    (size : hash.length = 20) (path : CheckedTrace permissions s t)
    (site : t.pc = coreAMD64FindAndDeleteBase + 377)
    (tls : t.fsBase = s.fsBase) (reads : FindReads s.mem t.mem)
    (slots : FindSlots i 0 t) (locals : FindLocals t.mem (lockAt i) bytes) :
    NullFindReady hash r i bytes t :=
  ⟨site, ⟨tls.trans test.frame.2.1, path.direction.trans test.frame.2.2⟩, slots,
    test.inputs.afterReads reads size, reads.saved test.saved, locals⟩

/-- Each live boundary passes the original cursor to the reader. At the end, the length
test alone reaches that same call site. Neither branch changes the deletion count. -/
theorem NullFindTest.decideAt (test : NullFindTest hash r (lockAt i) bytes s)
    (size : hash.length = 20) (start : i ∈ [0, 1, 2, 23, 24] ∨ i = 25)
    (room : bytes.length ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      NullFindReady hash r i bytes t := by
  have limit : i ≤ 25 := by simp at start; omega
  obtain ⟨u, path, pc, mem, tls, slots, width, hi⟩ := test.room size limit
  have actual : NullFindObjects hash u.mem := mem ▸ test.inputs
  by_cases short : 25 - i < 1
  · rw [ite_eq_left short] at pc
    have reads : FindReads s.mem u.mem := by rw [mem]; exact fun _ _ _ _ => rfl
    exact ⟨u, path, reads, test.ready size path pc tls reads slots (mem ▸ test.locals)⟩
  rw [ite_eq_right short] at pc
  have live : i ∈ [0, 1, 2, 23, 24] := start.resolve_right (by omega)
  obtain ⟨v, scan, site, spill, base, kept⟩ := actual.compare slots pc size live width hi
  rw [mem] at spill
  have reads : FindReads s.mem v.mem := by rw [spill]; exact FindReads.spill _ _
  have locals : FindLocals v.mem (lockAt i) bytes := by
    rw [spill]
    exact test.locals.spillSize room _
  exact ⟨v, path.trans scan, reads, test.ready size (path.trans scan) site
    (base.trans tls) reads kept locals⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
