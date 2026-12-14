import BtcLean.Impl.ISA.RV64.VerifyKeyHashInverse

/-!
  # Preserving RV64 return words across the hash helper

  Separate both save areas from the transient call stack, the
  main stack header and the heap without inspecting the key bytes.

  Checked claims:
  * Scratch, vector and heap writes miss every retained word.
  * The digest call, replacement, and temporary release preserve both callers.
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

/-- A caller word lies outside scratch space, the main vector
header and every heap allocation used by the fixture. -/
theorem callerAway {a p : Word} {n : Nat} (fit : a.toNat + 8 ≤ 0x1000000)
    (scratch : a.toNat + 8 ≤ 0x7000 ∨ 0x7cb8 ≤ a.toNat)
    (stack : a.toNat + 8 ≤ 0x7d68 ∨ 0x7d80 ≤ a.toNat)
    (within : p.toNat + n ≤ 2 ^ 64 ∧
      (0x7000 ≤ p.toNat ∧ p.toNat + n ≤ 0x7cb8 ∨
       0x7d68 ≤ p.toNat ∧ p.toNat + n ≤ 0x7d80 ∨ 0x1000000 ≤ p.toNat)) :
    DisjointRead p n a 8 :=
  away (by omega)

/-- The primitive scratch and result can change arbitrarily
within their contracted regions without changing either save area. -/
theorem HashFrame.caller {heap : Memory} (effect : HashFrame m heap) :
    PreservesCaller m heap := by
  intro a fit low gap
  exact effect a 8 (callerAway fit low gap (by decide)) (callerAway fit low gap (by decide))

/-- Releasing the copied key and installing the digest preserve
the interpreter and verifier frames, including the stack guard. -/
theorem Stacked.caller (run : Stacked ptr address array fresh signature key out t) :
    PreservesCaller out.mem t.mem := by
  intro a fit low gap
  exact run.read (kept fit) (callerAway fit low gap (by decide))
    (callerAway fit low gap (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
