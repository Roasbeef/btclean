import BtcLean.Impl.ISA.X86.VerifyNullFindAgain

/-!
  # The null search preserves the script prefix at each token boundary

  Checked claims:
  * A live token advances both cursors without a deletion.
  * Exhaustion preserves the accumulated result through the count test.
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

/-- The helper has iterated from its initial copy to a pattern test
with the stated cursor, temporary script and a zero deletion count. -/
structure NullFindWalk (hash : List UInt8) (r : Nat → Word)
    (i : Nat) (bytes : List UInt8) (s t : State) : Prop where
  /-- The same execution reaches this cursor. -/
  steps : FindSteps s t
  /-- The input scripts and upper caller frame are protected. -/
  reads : FindReads s.mem t.mem
  /-- The measured pattern test retains the live script bytes. -/
  test : NullFindTest hash r (lockAt i) bytes t

/-- A miss copies the actual token beginning at i to the current
temporary result, advancing both loop cursors. -/
theorem NullFindWalk.keep (walk : NullFindWalk hash r i bytes s t)
    (size : hash.length = 20)
    (live : i ∈ [0, 1, 2, 23, 24])
    (width : n = if i = 2 then 21 else 1) (input : i + n ≤ 25)
    (room : bytes.length + n ≤ 25) :
    ∃ u, NullFindWalk hash r (i + n) (bytes ++ lockSlice hash i n)
      s u := by
  obtain ⟨a, step, held, next⟩ := walk.test.decideAt size (.inl live) (by omega)
  obtain ⟨u, steps, reads, test⟩ := next.copy size live width input room
  exact ⟨u, (walk.steps.tail (.inl step)).trans steps, (walk.reads.trans held).trans reads,
    test⟩

/-- Checking the length and reading the empty suffix
reaches the count test with no further changes to the retained result. -/
theorem NullFindWalk.finish (walk : NullFindWalk hash r 25 bytes s t)
    (size : hash.length = 20)
    (room : bytes.length ≤ 25) :
    ∃ u, FindSteps s u ∧ FindReads s.mem u.mem ∧
      NullFindRead hash r 25 0 bytes false u := by
  obtain ⟨a, step, held, next⟩ := walk.test.decideAt size (.inr rfl) room
  obtain ⟨u, done, reads, last⟩ := next.exhausted size room
  exact ⟨u, (walk.steps.tail (.inl step)).tail (.inl done),
    (walk.reads.trans held).trans reads, last⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
