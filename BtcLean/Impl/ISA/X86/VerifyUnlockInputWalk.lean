import BtcLean.Impl.ISA.X86.VerifyUnlockInputOther

/-!
  # Traversing unselected records

  The same loop handles records before and after the signing input.
  Each transition starts from the exact preceding count test.

  Checked claims:
  * An interval excluding the selected input advances to its end,
    leaving that interval's complete input prefix in the receiver.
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

variable {body : TxBody} {mid : State}

/-- A finite chain of checked input iterations. It visits every record
in the half-open interval, each with four independent scratch choices. -/
inductive OtherInputTrace (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (work : Nat → Fin 4 → Memory) (j : Nat) (s : State) :
    Nat → State → Type where
  /-- The empty interval leaves the state unchanged. -/
  | start : OtherInputTrace body i hash signature size work j s j s
  /-- One more unselected input follows the previous final state. -/
  | step {k : Nat} {mid out : State} :
      OtherInputTrace body i hash signature size work j s k mid →
      k < body.inputs.val.length → i ≠ k →
      OtherInput body mid out k (inputBytes body i hash signature size k) (work k) →
      OtherInputTrace body i hash signature size work j s (k + 1) out

/-- The whole interval admits a finite chain of checked iterations. -/
def OtherInputs (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (work : Nat → Fin 4 → Memory) (j : Nat) (s : State)
    (k : Nat) (out : State) : Prop :=
  Nonempty (OtherInputTrace body i hash signature size work j s k out)

/-- Every interval excluding the signing input runs to its end. Each
step preserves the caller and the next record's exact byte prefix. -/
theorem InputCursor.walk (size : hash.length = 20)
    (h : InputCursor body i coin hash signature j (inputBytes body i hash signature size j) s)
    (pc : s.pc = inputSite body j) (lo : j ≤ n) (hi : n ≤ body.inputs.val.length)
    (others : ∀ k, j ≤ k → k < n → i ≠ k) (work : Nat → Fin 4 → Memory) :
    ∃ out, OtherInputs body i hash signature size work j s n out ∧
      out.pc = inputSite body n ∧
      InputCursor body i coin hash signature n (inputBytes body i hash signature size n) out := by
  induction n, lo using Nat.le_induction with
  | base => exact ⟨s, ⟨.start⟩, pc, h⟩
  | succ n bound ih =>
    obtain ⟨mid, ⟨prior⟩, site, live⟩ := ih (by omega) fun k left right =>
      others k left (by omega)
    rw [inputSite, ite_eq_left (show n < body.inputs.val.length from hi)] at site
    have ne := others n bound (by omega)
    obtain ⟨out, step, done⟩ := live.otherInput size site hi ne (work n)
    exact ⟨out, ⟨.step prior hi ne step⟩, step.site, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
