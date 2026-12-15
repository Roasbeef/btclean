import BtcLean.Impl.ISA.X86.VerifyUnlockFindShift

/-!
  # Framing the append counts and saved output end

  Before the byte loop, the only modified areas are the link,
  the saved destination and the two size fields. These leave the
  old prefix, the script source and both object pointers live.

  Checked claims:
  * The two counter reads both see the new length.
  * The saved destination still names the end of the old prefix.
  * All other reads outside the exact overwritten fields survive.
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

/-- The current result pointer survives both size stores. The size
spill and the result's physical count now agree on the new size. -/
theorem FindShift.counts (moved : FindShift data h n s stub back)
    (room : h + n ≤ 25) :
    let updated := counted back.mem findSP (h + n)
    readLE updated findSP 8 = findSP + 80 + word h ∧
    readLE updated (findSP + 8) 4 = word (h + n) ∧
    readLE updated (findSP + 108) 4 = word (h + n) := by
  dsimp only [counted]
  refine ⟨?_, ?_, ?_⟩
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact moved.dest
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32]
    exact (Spend.signatureWord (by omega)).1
  rw [← Next.readFour, Btcd.RiscV.readLE_store32]
  exact (Spend.signatureWord (by omega)).1

/-- The return link, saved destination and two size stores are the
only possible changes before copying the input fragment. -/
theorem FindShift.read (moved : FindShift data h n s stub back)
    (a : Word) (k : Nat) (low : DisjointRead (findSP - 8) 20 a k)
    (count : DisjointRead (findSP + 108) 4 a k) :
    readLE (counted back.mem findSP (h + n)) a k = readLE s.mem a k := by
  erw [counted, count.read_store, (low.storeField 16 4 (by decide)).read_store]
  exact moved.frame _ _ (low.storeField 0 16 (by decide))

/-- The old prefix and original source remain usable when their
ranges are disjoint from the two groups of stores. -/
theorem FindShift.range (moved : FindShift data h n s stub back)
    {a b : Word} {k : Nat} (src : Core.ScriptRange s.mem a b bytes)
    (lo : DisjointRead (findSP - 8) 20 a k)
    (hi : DisjointRead (findSP + 108) 4 a k) (bound : bytes.length ≤ k) :
    Core.ScriptRange (counted back.mem findSP (h + n)) a b bytes := by
  apply src.after
  intro i inside
  have eq := moved.read _ _ (lo.field i 1 (by omega)) (hi.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
