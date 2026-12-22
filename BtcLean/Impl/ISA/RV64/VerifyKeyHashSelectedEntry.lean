import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerHashEntry
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedHash

/-!
  # The selected transaction at the RV64 hash call

  The original checker, copied script and hash type are read from a
  single reached state. The proof uses the protected caller image to
  recover the transaction, without assuming any of the checker reads.

  Checked claims:
  * Both forms of the processed script fit the inline storage.
  * The reached call carries the original transaction, input number,
    spent amount and mode with a null cache.
  * Reading those objects gives the independent legacy digest.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.Legacy (caller)
open Core.SequencePool (signatureBuffer)
open Tokenizer (word)

variable {r q : Nat → Word} {ptr address array : Word} {hash signature key : List UInt8}
  {method : UInt8} {s t : State} {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn}

set_option maxRecDepth 32768

/-- The actual script argument names the inline object with exactly the
bytes remaining after signature deletion, whether four or twenty-five. -/
theorem AtSignatureHash.scriptStorage [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtSignatureHash hash signature key ptr address array r q method s t)
    (size : hash.length = 20) :
    Core.Storage t.mem (t.regs 11) (lockAt 0) (Spend.keyHashCode hash signature).length := by
  rw [h.args.2.2.2.1]
  refine .inl ⟨h.memory.inputs.length, ?_, rfl⟩
  rw [Spend.keyHashCode_length size]
  split <;> decide

/-- The saved local vector contains every original signature byte before
the last one, including the empty prefix of a one-byte signature. -/
theorem AtSignatureHash.shortened [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtSignatureHash hash signature key ptr address array r q method s t) :
    Core.Output.Holds t.mem (t.regs 9) signatureBuffer
      (signatureBuffer + word signature.length) signature.dropLast := by
  rw [h.liveAt.2.2.1]
  exact ⟨h.fields, h.payload.contents⟩

/-- The transaction, index, amount and legacy digest come from the reached
call whenever the installed image protects the selected transaction. -/
theorem AtSignatureHash.selectedWith [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtSignatureHash hash signature key ptr address array r q method s t)
    (keep : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image tx.body i coin) t.mem)
    (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (size : hash.length = 20) :
    SelectedHash tx i coin hash signature method t := by
  have loaded := h.memory.inputs.image
  obtain ⟨mapped, ex⟩ := loaded.signatureHash size
  obtain ⟨fields, body⟩ := Core.Legacy.fields limits selected keep
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have small : i < 2 ^ 31 := by have := limits.inputs; omega
  obtain ⟨txPtr, idx, amount, cache⟩ := h.args.selected fields small
  obtain ⟨_, _, _, _, _, _, mode, _, version, _⟩ := h.args
  have checker : Core.CheckerFields t.mem (t.regs 8) Core.Legacy.transaction i
      coin.output.value.toBitVec := by rw [h.liveAt.2.1]; exact fields
  refine ⟨h.pc, mapped, ex, keep, fun loc => legacy_access loc, checker, body, txPtr, idx,
    mode, amount, version, cache, h.shortened, ?_⟩
  rw [mode, method_of_word]
  exact Core.Legacy.Readback.keyHashDigest (tx := tx) checker body limits valid size
    (h.scriptStorage size) h.memory.inputs.code method.toUInt32

/-- At the actual call the selected transaction, spent amount and index
come from the caller, and the script and mode give the legacy digest. -/
theorem AtSignatureHash.selected
    (h : AtSignatureHash (supplied := caller tx i coin) hash signature key ptr address array
      r q method s t) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (size : hash.length = 20) :
    SelectedHash tx i coin hash signature method t := by
  let supplied : Core.CallerMemory (BitVec 64) := caller tx i coin
  exact h.selectedWith (h.memory.inputs.image.keepsCaller size) limits selected size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
