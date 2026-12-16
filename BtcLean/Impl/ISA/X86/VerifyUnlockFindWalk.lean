import BtcLean.Impl.ISA.X86.VerifyUnlockFindSteps

/-!
  # The deletion scan across successive token starts

  A miss copies the current token. The only possible hit removes
  the key hash push and copies the following EQUALVERIFY instead.
  Connecting these two cases at offset 24 makes the final opcode
  and the exhausted reader common to both paths.

  Checked claims:
  * Every scan step preserves all reads outside the local writes.
  * Both match outcomes keep the real count and script contents.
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

/-- The helper has iterated from its initial copy to a pattern test
with the stated cursor, temporary script and deletion count. -/
structure FindWalk (hash signature : List UInt8) (buffer : Word) (r : Nat → Word)
    (i : Nat) (bytes : List UInt8) (deleted : Nat) (s t : State) : Prop where
  /-- The same execution reaches this cursor. -/
  steps : FindSteps s t
  /-- The input scripts and upper caller frame are protected. -/
  reads : FindReads s.mem t.mem
  /-- The measured pattern test retains the live script bytes. -/
  test : FindTest hash signature buffer r (lockAt i) bytes deleted t

/-- A miss copies the actual token beginning at i to the current
temporary result, advancing both loop cursors. -/
theorem FindWalk.keep (walk : FindWalk hash signature buffer r i bytes deleted s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (live : i ∈ [0, 1, 2, 23, 24]) (prior : i = 2 → deleted = 0)
    (miss : ¬(i = 2 ∧ signature = hash))
    (width : n = if i = 2 then 21 else 1) (input : i + n ≤ 25)
    (room : bytes.length + n ≤ 25) :
    ∃ u, FindWalk hash signature buffer r (i + n) (bytes ++ lockSlice hash i n)
      deleted s u := by
  obtain ⟨a, step, held, next⟩ := walk.test.decideAt size bound (.inl live) prior (by omega)
  rw [ite_eq_right miss] at next
  obtain ⟨u, steps, reads, test⟩ := next.copy size live width input room
  exact ⟨u, (walk.steps.tail (.inl step)).trans steps, (walk.reads.trans held).trans reads,
    test⟩

/-- The complete match at offset two skips the committed hash and
appends the EQUALVERIFY opcode, leaving one deletion at offset 24. -/
theorem FindWalk.remove (walk : FindWalk hash hash buffer r 2 bytes 0 s t)
    (size : hash.length = 20) (room : bytes.length ≤ 24) :
    ∃ u, FindWalk hash hash buffer r 24 (bytes ++ lockSlice hash 23 1) 1 s u := by
  obtain ⟨a, step, held, next⟩ := walk.test.decideAt size (by omega) (by simp)
    (fun _ => rfl) (by omega)
  rw [ite_eq_left ⟨rfl, rfl⟩] at next
  obtain ⟨u, steps, reads, test⟩ := next.copy (n := 1) size (by simp) rfl (by decide) (by omega)
  exact ⟨u, (walk.steps.tail (.inl step)).trans steps, (walk.reads.trans held).trans reads,
    test⟩

/-- Comparing against the empty suffix and reading through exhaustion
reaches the count test with no further changes to the retained result. -/
theorem FindWalk.finish (walk : FindWalk hash signature buffer r 25 bytes deleted s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (room : bytes.length ≤ 25) :
    ∃ u, FindSteps s u ∧ FindReads s.mem u.mem ∧
      FindRead hash signature buffer r 25 0 bytes deleted false u := by
  obtain ⟨a, step, held, next⟩ := walk.test.decideAt size bound (.inr rfl) (by simp) room
  rw [ite_eq_right (by simp)] at next
  obtain ⟨u, done, reads, last⟩ := next.exhausted size room
  exact ⟨u, (walk.steps.tail (.inl step)).tail (.inl done),
    (walk.reads.trans held).trans reads, last⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
