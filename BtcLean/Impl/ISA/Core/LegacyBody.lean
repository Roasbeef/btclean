import BtcLean.Impl.ISA.Core.LegacyHeader

/-!
  # All indexed Core records agree with the selected transaction

  The input and output vectors and the pools use the same indices.
  The offset bounds come from stripped size. No witness is used
  in this projection for legacy signature hashing.

  Checked claims:
  * Every valid input index recovers the corresponding input and unlocking script.
  * Every valid output index recovers the corresponding output and locking script.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

open Spend.TxFixture (pool)

/-- The two arrays and their pointed-to scripts agree with the
transaction body in original order. -/
structure BodyAt (m : Memory) (body : TxBody) : Prop extends HeaderAt m body where
  /-- Each input carries its outpoint, sequence and original unlocking bytes. -/
  input : ∀ j (hj : j < body.inputs.val.length),
    let script := body.inputs.val[j].scriptSig.code.val
    let ptr := dataAt 0x2e00000 (unlocking body) j
    InputAt m (entry 0x2500000 104 j) ptr body.inputs.val[j] ∧
      ScriptRange m ptr (ptr + word script.length) script
  /-- Each output carries its value and original locking bytes. -/
  output : ∀ j (hj : j < body.outputs.val.length),
    let script := body.outputs.val[j].scriptPubKey.code.val
    let ptr := dataAt 0x3000000 (locking body) j
    OutputAt m (entry 0x2900000 40 j) ptr body.outputs.val[j] ∧
      ScriptRange m ptr (ptr + word script.length) script

variable {m : Memory} {body : TxBody} {i : Nat} {coin : Coin}

/-- Installing the checked layout recovers the header, every record
and the complete script payload at every index. -/
theorem bodyAt (h : Installed m (parts body i coin)) (limits : Spend.TxLimits body) :
    BodyAt m body := by
  refine ⟨headerAt h, ?_, ?_⟩
  · intro j hj
    obtain ⟨size, bound⟩ := unlockingFits limits
    have room : (0x2e00000 : Word).toNat + (buffers (unlocking body)).flatten.length <
        2 ^ 64 := by change 0x2e00000 + _ < _; omega
    have idx : j < (unlocking body).length := by simpa [unlocking] using hj
    have range := (dataRange h (Segment.listed (i := 14) rfl) room (by omega) idx).2
    rw [show (unlocking body)[j] = body.inputs.val[j].scriptSig.code.val by
      simp [unlocking]] at range
    have mem : inputs body ∈ parts body i coin := Segment.listed (i := 12) rfl
    exact ⟨inputAt range.bound (h.entryAt mem hj), range⟩
  · intro j hj
    obtain ⟨size, bound⟩ := lockingFits limits
    have room : (0x3000000 : Word).toNat + (buffers (locking body)).flatten.length <
        2 ^ 64 := by change 0x3000000 + _ < _; omega
    have idx : j < (locking body).length := by simpa [locking] using hj
    have range := (dataRange h (Segment.listed (i := 15) rfl) room (by omega) idx).2
    rw [show (locking body)[j] = body.outputs.val[j].scriptPubKey.code.val by
      simp [locking]] at range
    have mem : outputs body ∈ parts body i coin := Segment.listed (i := 13) rfl
    exact ⟨outputAt range.bound (h.entryAt mem hj), range⟩

end BtcLean.Impl.ISA.Core.Legacy
