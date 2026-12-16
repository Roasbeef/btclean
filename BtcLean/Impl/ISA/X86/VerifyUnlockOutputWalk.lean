import BtcLean.Impl.ISA.X86.VerifyUnlockOutputRow

/-!
  # A checked finite walk over the original output vector

    At method one every record contributes its own amount, script
  length and payload. The initial zero check also covers a transaction
  with no outputs.

  Checked claims:
  * Each iteration starts at the preceding return with that exact SHA prefix.
  * The walk stops at the lock time after all original outputs, including none.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

open Eval.RowWriter

open Core.Legacy (OutputAt)

/-- A linked chain of original output iterations with independent
scratch choices for the four possible Write calls per row. -/
inductive OutputTrace (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (work : Nat → Fin 4 → Memory) (s : State) :
    Nat → State → Type where
  /-- The empty prefix makes no writer calls. -/
  | start : OutputTrace body i hash signature size work s 0 s
  /-- Each reached row supplies the next state of the walk. -/
  | step {j : Nat} {mid out : State} :
      OutputTrace body i hash signature size work s j mid →
      j < body.outputs.val.length →
      OutputRow body mid out j (outputBytes body i hash signature size j) (work j) →
      OutputTrace body i hash signature size work s (j + 1) out

/-- Every bounded prefix has a finite trace and leaves the next exact
signing prefix in the receiver. Only the declared scratch and receiver
may change. -/
theorem OutputPosition.walk (h : OutputPosition body i coin hash signature size 0 s)
    (bound : n ≤ body.outputs.val.length) (work : Nat → Fin 4 → Memory) :
    ∃ out, Nonempty (OutputTrace body i hash signature size work s n out) ∧
      OutputFrame s.mem out.mem ∧ OutputPosition body i coin hash signature size n out := by
  induction n with
  | zero => exact ⟨s, ⟨.start⟩, fun _ _ _ _ => rfl, h⟩
  | succ j ih =>
    obtain ⟨mid, ⟨prior⟩, frame, live⟩ := ih (by omega)
    obtain ⟨out, row, step, next⟩ := live.write bound (work j)
    exact ⟨out, ⟨.step prior bound row⟩, frame.trans step, next⟩

/-- From the checked count return the linked walk processes all outputs
and arrives at SignatureHash's lock-time block. -/
theorem OutputCount.writeOutputs
    (h : OutputCount body i coin hash signature size start s first second)
    (work : Nat → Fin 4 → Memory) :
    ∃ y out, CheckedTrace permissions s y ∧
      Nonempty (OutputTrace body i hash signature size work y body.outputs.val.length out) ∧
      OutputFrame s.mem out.mem ∧ out.pc = coreAMD64SignatureHashBase + 981 ∧
      OutputCursor body i coin hash signature size body.outputs.val.length out := by
  obtain ⟨y, path, mem, pos⟩ := h.position
  obtain ⟨out, trace, frame, live, site⟩ := pos.walk le_rfl work
  rw [ite_eq_left rfl] at site
  rw [mem] at frame
  exact ⟨y, out, path, trace, frame, site, live⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
