import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualImage

/-!
  # RV64 checked stores into the caller frame and heap

  The same wide-symbol executor can handle several consecutive
  writes without an intermediate name for every changed memory.

  Checked claims:
  * Every accepted store is aligned and entirely inside a writable region.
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

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

/-- The active stack and the sequence heap admit aligned stores
that fit entirely inside one of their two writable intervals. -/
theorem writableAt {p : Word} {n : Nat}
    (ok : p.toNat % n = 0 ∧
      (0x7000 ≤ p.toNat ∧ p.toNat + n ≤ 0x8000 ∨
        0x4000000 ≤ p.toNat ∧ p.toNat + n ≤ 0x90000000)) :
    DataAccess permissions.writable p n := by
  refine ⟨ok.1, ?_⟩
  rcases ok.2 with h | h
  · exact writable h.1 h.2
  exact (poolSpan h).mono fun _ t => t.2

/-- Follow consecutive checked store blocks. Each iteration
proves the decoded address is writable and transports the mapping
to the changed memory. Stop on the first other obligation. -/
scoped macro "rv_stores " mapped:ident ex:ident " as " current:ident " with "
    "[" facts:ident,* "]" : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
     refine resumeStore $ex (writableAt (by decide)) $mapped ?_
     intro $current:ident
     rv_window $current $ex
     repeat
       simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
       refine resumeStore $ex (writableAt (by decide)) $current ?_
       intro $current:ident
       rv_window $current $ex))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
