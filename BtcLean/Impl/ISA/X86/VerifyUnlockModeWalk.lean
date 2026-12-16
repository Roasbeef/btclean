import BtcLean.Impl.ISA.X86.VerifyUnlockModeRow

/-!
  # Writing every effective input

  The writer consumes one row at a time. Only the first row can
  depend on the saved ANYONECANPAY offset.

  Checked claims:
  * Every active row advances the measured prefix for every writer reply.
  * The complete trace preserves the original caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}


/-- Consecutive checked rows use independent writer choices at each
effective index. -/
def ModeRows (method : UInt8) (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (j n : Nat) (choices : Nat → Fin 5 → Memory) (s out : State) :
    Prop :=
  match n with
  | 0 => out = s
  | k + 1 => ∃ y,
    ModeRow method body i j (modeBytes method body i hash signature size j)
      (Spend.keyHashCode hash signature) (choices j) s y ∧
      ModeRows method body i hash signature size (j + 1) k choices y out

/-- All checked rows preserve the protected caller interval. -/
theorem ModeRows.frame {size : hash.length = 20} {choices : Nat → Fin 5 → Memory}
    (h : ModeRows method body i hash signature size j n choices s out) :
    InputFrame s.mem out.mem := by
  induction n generalizing j s with
  | zero =>
    rw [ModeRows] at h
    exact h ▸ InputFrame.refl _
  | succ k ih =>
    rw [ModeRows] at h
    obtain ⟨y, row, tail⟩ := h
    exact row.frame.trans (ih tail)

/-- Each bounded run preserves the exact prefix and reaches the next
loop test or the output branch upon exhaustion. -/
theorem ModeCursor.walk (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (site : InputAt body j method s)
    (saved : j < inputCount body method.toUInt32 → anyoneCanPay method.toUInt32 →
      readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (fit : j + n ≤ inputCount body method.toUInt32) (choices : Nat → Fin 5 → Memory) :
    ∃ out, ModeRows method body i hash signature size j n choices s out ∧
      InputAt body (j + n) method out ∧ ModeCursor method body i coin hash signature (j + n)
        (modeBytes method body i hash signature size (j + n)) out := by
  induction n generalizing j s with
  | zero => exact ⟨s, by rw [ModeRows], site, h⟩
  | succ k ih =>
    have active : j < inputCount body method.toUInt32 := by omega
    obtain ⟨y, row, live⟩ := h.step size site (saved active) active (choices j)
    have empty : j + 1 < inputCount body method.toUInt32 → anyoneCanPay method.toUInt32 →
        readLE y.mem (hashSP + 72) 8 = word (104 * i) := by
      intro more one
      rw [inputCount, ite_eq_left one] at more
      omega
    obtain ⟨out, tail, pos, final⟩ := ih live row.site empty (by omega)
    rw [show j + 1 + k = j + (k + 1) by omega] at pos final
    exact ⟨out, by rw [ModeRows]; exact ⟨y, row, tail⟩, pos, final⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
