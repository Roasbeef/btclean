import BtcLean.Impl.ISA.X86.VerifyNullFindWalk

/-!
  # The OP_0 scan keeps every byte of the key-hash script

  The push at offset two consumes the entire twenty-byte commitment.
  A zero inside that commitment never starts a token.

  Checked claims:
  * The scan visits offsets 0, 1, 2, 23 and 24, and then reads the empty suffix.
  * The temporary result holds all 25 bytes and the deletion count stays zero.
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

private theorem appendPrefix (walk : NullFindWalk hash r i
    ((payToPubKeyHashScript hash).take i) s t)
    (size : hash.length = 20)
    (live : i ∈ [0, 1, 2, 23, 24])
    (width : n = if i = 2 then 21 else 1) (input : i + n ≤ 25) :
    ∃ u, NullFindWalk hash r (i + n)
      ((payToPubKeyHashScript hash).take (i + n)) s u := by
  rw [List.take_add]
  exact walk.keep size live width input
    (by rw [List.length_take]; omega)

/-- The scan copies every token once, then reaches the count test with
the original locking script and a zero count. -/
theorem NullFindWalk.complete (walk : NullFindWalk hash r 0 [] s t)
    (size : hash.length = 20) :
    ∃ u, FindSteps s u ∧ FindReads s.mem u.mem ∧
      NullFindRead hash r 25 0 (payToPubKeyHashScript hash) false u := by
  obtain ⟨_, a⟩ := appendPrefix (i := 0) (n := 1) walk size (by simp) rfl (by decide)
  obtain ⟨_, b⟩ := appendPrefix (n := 1) a size (by simp) rfl (by decide)
  obtain ⟨_, c⟩ := appendPrefix (n := 21) b size (by simp) rfl (by decide)
  obtain ⟨_, d⟩ := appendPrefix (n := 1) c size (by simp) rfl (by decide)
  obtain ⟨_, full⟩ := appendPrefix (n := 1) d size (by simp) rfl (by decide)
  rw [List.take_of_length_le (Spend.keyHashLength size).le] at full
  exact full.finish size (Spend.keyHashLength size).le

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
