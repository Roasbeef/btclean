import BtcLean.Impl.ISA.RV64.VerifyKeyHashEarlier

/-!
  # The RV64 stack holds the computed digest

  The destination allocation is independent of the released
  reader. Recover the live vector fields after the two end stores.

  Checked claims:
  * The third header spans precisely the twenty bytes of HASH160.
  * The outer header has three occupied slots and space for a fourth.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
open Core.StackItems (withItems withRegion restrictFresh Contents)

/-- The new third header has its true begin and capacity even
before the final store advances its end. -/
theorem reservedHeader :
    Core.Output.Header (reserved m) (headers 4 + 48) (payload 2) (payload 2) (payload 2 + 20) := by
  have l : DisjointRead (headers 4 + 64) 8 (headers 4 + 48) 8 := away (by decide)
  have r : DisjointRead (headers 4 + 56) 8 (headers 4 + 48) 8 := away (by decide)
  have s : DisjointRead (headers 4 + 64) 8 (headers 4 + 56) 8 := away (by decide)
  unfold Core.Output.Header reserved
  refine ⟨?_, ?_, readLE_store64 ..⟩
  · erw [l.read_store, r.read_store, readLE_store64]
  erw [s.read_store, readLE_store64]

/-- The third vector contains the full digest and owns precisely
twenty bytes after publication and release of the source. -/
theorem Copied.third (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) :
    Core.Output.Holds t.mem (headers 4 + 48) (payload 2) (payload 2 + 20)
      (Hash160.hash160 key) := by
  obtain ⟨rfl, _, same⟩ := run.kept
  have keptHead : Span (retained ptr address (headers 4) signature key) (headers 4) 96 :=
    regionSpan _ (by decide)
  have h : Core.Output.Header u.mem (headers 4 + 48) (payload 2) (payload 2)
      (payload 2 + 20) :=
    reservedHeader.after fun i hi =>
      same.read ((keptHead.field 48 24 (by decide)).field i 8 hi)
  rw [back.effect.2.2, published]
  constructor
  · rw [Hash160.hash160_length]
    have gap : DisjointRead (sp + 64) 8 (headers 4 + 48) 24 := away (by decide)
    apply (h.setFinish (payload 2 + 20)).after
    exact fun i hi => (gap.field i 8 hi).read_store ..
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, bytes⟩ := run
  have gap : DisjointRead (sp + 64) 8 (payload 2) 20 := away (by decide)
  have slot : DisjointRead (headers 4 + 56) 8 (payload 2) 20 := away (by decide)
  intro i hi
  have fit : i < 20 := by simpa only [Hash160.hash160_length] using hi
  have first : Framed u.mem (store64 u.mem (headers 4 + 56) (payload 2 + 20))
      (headers 4 + 56) 8 := fun _ _ g => g.read_store ..
  have last : Framed (store64 u.mem (headers 4 + 56) (payload 2 + 20)) (published u.mem)
      (sp + 64) 8 := fun _ _ g => g.read_store ..
  exact (last.byte gap fit).trans ((first.byte slot fit).trans (bytes i hi))

/-- Publishing the third vector restores the stack's three-item
depth, with the same begin pointer and four-item capacity. -/
theorem Copied.header (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : Hashed signature key ptr address array fresh out) :
    Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨_, _, _, _, _, _, _, dst, stack⟩ := done
  have h := stack.header
  rw [dst] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (run.priorRead back (keepLow (VerifySequenceFixture.kept (by decide)))
      (away (by decide)) (away (by decide))).trans h.1
  · rw [back.effect.2.2, published]
    exact readLE_store64 ..
  exact (run.priorRead back (keepLow (VerifySequenceFixture.kept (by decide)))
    (away (by decide)) (away (by decide))).trans h.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
