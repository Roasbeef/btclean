import BtcLean.Impl.ISA.Core.FullUnlock

/-!
  # Recovering the selected spend from a separate scriptSig buffer

  Both existing loaders already install the transaction, checker,
  locking script and method table. Replacing the empty unlocking
  object and its external data changes none of those arguments.

  Checked claims:
  * The readback recovers both scripts, the transaction, amount and index.
  * The checker still points to the linked method and its loaded code.
-/

namespace BtcLean.Impl.ISA.Core.FullUnlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Legacy
open Tokenizer (word)

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
  {slot target other : Word} {code : Array (BitVec 8)} {m : Memory}

/-- The caller sees the selected arguments at the original three
addresses, the same method slots and the full linked method body. -/
def Loaded (m : Memory) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (slot target other : Word) (code : Array (BitVec 8)) : Prop :=
  Loader.Reads m tx i input coin 0x2000 0x3000 checker ∧
    readLE m checker 8 = slot ∧ readLE m slot 8 = target ∧
    readLE m (slot + 48) 8 = other ∧ Btcd.RiscV.Text.Mapped target code m

/-- A caller with the original checker and locking script now loads
the selected scriptSig from a separate allocation. -/
theorem loaded
    (h : Loader.Entry m (image tx.body i coin) [] coin.output.scriptPubKey.code.val
      0x2000 0x3000 checker slot target other code)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (table : RV64.Span outside slot 8) (method : RV64.Span outside (slot + 48) 8)
    (text : RV64.Span outside target code.size) :
    Loaded (install m input.scriptSig.code.val) tx i input coin slot target other code := by
  have same := keep m short
  have saved : Tokenizer.Keeps region (image tx.body i coin) (install m input.scriptSig.code.val) :=
    fun a inside => (same a (by unfold region at inside; unfold outside; omega)).trans
      (h.keep a inside)
  obtain ⟨args, view⟩ := fields limits selected saved
  obtain ⟨body, index⟩ := Readback.readChecker (tx := tx) args view limits
    (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨storage, bytes⟩ := scripts m short
  have pk : Storage (install m input.scriptSig.code.val) 0x3000 0x10000
      coin.output.scriptPubKey.code.val.length := by
    unfold Storage
    rw [same.read (span (by decide)), same.read (span (by decide))]
    exact h.pkStorage
  have range : RV64.Span outside 0x10000 coin.output.scriptPubKey.code.val.length := by
    have start : (0x10000 : Word).toNat = 0x10000 := rfl
    exact span (by omega)
  exact ⟨⟨args, view, body, index, Readback.readScript storage bytes,
    Readback.readScript pk (h.pkBytes.after (fun j hj => same _ (range.2 j hj)))⟩,
    (same.read (span (by decide))).trans h.table, (same.read table).trans h.method,
    (same.read method).trans h.verify, same.mapped text h.mapped⟩

end BtcLean.Impl.ISA.Core.FullUnlock
