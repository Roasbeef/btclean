import BtcLean.Impl.ISA.X86.VerifyUnlockPopFrame

/-!
  # The two remaining unlocking payloads

  Publication changed only the occupied end. The first pair of slots
  stays in the original four-slot allocation, with both payloads intact.

  Checked claims:
  * `BooleanRelease.main` recovers a main stack containing signature and key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Core.StackItems (headersOfReads)
variable {t : State}

/-- The prior signature and key retain their exact contents and
allocations, and the new occupied end excludes the released byte. -/
theorem BooleanRelease.main (h : BooleanRelease signature key array ptr address t back)
    (test : BooleanResult hash signature key array ptr address v u t) :
    MainStack permissions live back.mem sp array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨contents, owned, slots⟩ := test.pair
  refine ⟨by simp, by simp, ⟨?_, ?_, ?_⟩,
    contents.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · exact (h.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans test.header.1
  · obtain ⟨_, _, _, deletion, _, _, _, _, mem⟩ := h.via
    rw [mem, deletion.mem, Eval.Equal.afterPop, Scan.read_eight]
    rfl
  · exact (h.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans test.header.2.2
  · intro i k bound
    have small : i + k ≤ 48 := bound
    have fit : i + k ≤ 96 := by omega
    have apart (a n) (area : Span live a n) : DisjointRead a n array 96 :=
      (slots.apart (prior _ area)).flip
    exact h.read ((apart _ _ (held (by decide))).field i k fit)
      ((apart _ _ (held (by decide))).field i k fit)
  intro a k _ gap
  exact h.read (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
