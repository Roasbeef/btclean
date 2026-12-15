import BtcLean.Impl.ISA.X86.VerifyUnlockFindCounts

/-!
  # Preserved reads through a retained fragment

  The byte loop writes within the 28 data bytes of the
  temporary result. In particular the write cannot alter either
  the current cursor or the new size at +108.

  Checked claims:
  * Both stored sizes survive the loop even at the maximum length.
  * The combined effects preserve both scripts and the saved caller.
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

/-- The copy starts after the old prefix and after both count stores. -/
abbrev FindRetained (back : State) (data : Word) (h n : Nat) (heap : Memory) : Prop :=
  Core.Copy.Prefix (counted back.mem findSP (h + n)) heap data
    (findSP + 80 + word h) n n

/-- The byte loop writes only inside the inline data region. -/
theorem FindRetained.frame (copied : FindRetained back data h n heap) (room : h + n ≤ 25) :
    Scan.Framed (counted back.mem findSP (h + n)) heap (findSP + 80) 28 :=
  fun _ _ away => copied.1 _ _ (away.storeField h n (by omega))

/-- Both sizes read the same new logical length after the indexed copy. -/
theorem FindShift.sizes (moved : FindShift data h n s stub back)
    (copied : FindRetained back data h n heap) (room : h + n ≤ 25) :
    readLE heap (findSP + 8) 4 = word (h + n) ∧
    readLE heap (findSP + 108) 4 = word (h + n) := by
  have frame := copied.frame room
  rw [frame _ _ (separate (by decide) (by decide) (by decide)),
    frame _ _ (separate (by decide) (by decide) (by decide))]
  exact (moved.counts room).2

/-- Both scripts and the incoming saves are protected across the
resolved move, the count stores and the indexed copy. -/
theorem FindShift.reads (moved : FindShift data h n s stub back)
    (copied : FindRetained back data h n heap) (room : h + n ≤ 25) : FindReads s.mem heap := by
  intro a k low hi
  exact (copied.frame room _ _ (hi.storeField 56 28 (by decide))).trans
    (moved.read _ _ (low.storeField 88 20 (by decide)) (hi.storeField 84 4 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
