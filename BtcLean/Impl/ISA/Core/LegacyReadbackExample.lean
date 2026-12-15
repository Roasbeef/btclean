import BtcLean.Impl.ISA.Core.LegacyEncodedKeyHash
import BtcLean.Impl.ISA.Spend.SplitBoundary

/-!
  # Boundary cases for the Core legacy transaction reader

  The empty-vector and maximum-length examples exercise storage
  bounds without assuming transaction validity. The signing examples
  place the chosen input last and change the output count across it.

  Checked claims:
  * Two empty vectors read back with the original header.
  * The second output after an empty script can use the full script budget.
  * SINGLE with ANYONECANPAY returns one without a corresponding output.
  * With a corresponding output the same method yields the exact preimage.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

namespace Example

open Spend.SplitBoundary (coin)
open BtcLean.Script.Sighash

private def spent : Coin := coin [] (by decide)

/-- The all-ones version and high-bit lock time survive two empty vectors. -/
theorem emptyVectors :
    let b : TxBody := ⟨0xffffffff, ⟨[], by decide⟩, ⟨[], by decide⟩, 0x80000000⟩
    body (image b 0 spent) transaction = b := by
  intro b
  have limits : Spend.TxLimits b := ⟨by decide, by decide, by decide, by decide⟩
  exact readBody (bodyAt (installed (ordered limits 0 spent)) limits) limits

private def first : TxIn := Spend.SplitBoundary.input [] (by decide)

private def zero : TxOut := ⟨0, ⟨⟨[], by decide⟩⟩⟩

private def large : TxOut :=
  ⟨0x8877665544332211, ⟨⟨List.replicate (2 ^ 20) 0xab, by rw [List.length_replicate]; decide⟩⟩⟩

private def pair (second : TxIn) : Tx :=
  .legacy ⟨2, ⟨[first, second], show 2 < 2 ^ 64 by decide⟩, ⟨[zero, large], by decide⟩, 7⟩
    (by intro h; cases h)

private theorem pairLimits (second : TxIn) (bound : second.scriptSig.code.val.length ≤ 2 ^ 20) :
    Spend.TxLimits (pair second).body := by
  refine ⟨show 2 ≤ 2 ^ 15 by decide, show 2 ≤ 2 ^ 17 by decide, ?_, ?_⟩
  · change 0 + (second.scriptSig.code.val.length + 0) ≤ 2 ^ 20
    simpa using bound
  · simp only [pair, Tx.body, zero, large, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_replicate, List.length_nil, Nat.zero_add, Nat.add_zero,
      le_refl]

/-- The second output retains its eight-byte amount and one MiB of
script bytes when the preceding output has an empty script. -/
theorem maximumOutput :
    let tx := (pair first).body
    (body (image tx 1 spent) transaction).outputs.val[1]? = some large := by
  have h := pairLimits first (by decide)
  have view : BodyAt (image (pair first).body 1 spent) (pair first).body :=
    bodyAt (installed (ordered h 1 spent)) h
  dsimp only
  rw [readBody view h]
  rfl

/-- At the third input of a one-output transaction, SINGLE with
ANYONECANPAY returns one for every script object address. -/
theorem missingSingle (obj : Word) :
    let tx := Spend.SplitBoundary.tx [1, 42] (by decide)
    let m := image tx.body 2 spent
    signingBytes m checker obj 0x83 = none ∧
      signingHash (signingBytes m checker obj 0x83) = one := by
  let tx := Spend.SplitBoundary.tx [1, 42] (by decide)
  have bounds : Spend.TxLimits tx.body := ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨args, view⟩ := fields (m := image tx.body 2 spent) (i := 2)
    (input := Spend.SplitBoundary.input [1, 42] (by decide)) bounds rfl (fun _ _ => rfl)
  exact singleMissing (tx := tx) args view bounds (by decide) (by decide) (by decide) obj

/-- Supply the processed script in the second input's prevector as a
standalone encoding test. SINGLE with ANYONECANPAY includes the second
output, including its full script, in the exact independent preimage. -/
theorem presentSingle (hash sig : List UInt8) (size : hash.length = 20) :
    let code := Spend.LegacyInputs.keyHashScript hash sig size
    let tx := pair { first with scriptSig := code }
    let m := image tx.body 1 spent
    signingBytes m checker (entry 0x2500000 104 1 + 40) 0x83 =
      some (legacyPreimage (Spend.keyHashCode hash sig) tx.body 1 0x83) := by
  let code := Spend.LegacyInputs.keyHashScript hash sig size
  let second := { first with scriptSig := code }
  let tx := pair second
  have bound : second.scriptSig.code.val.length ≤ 2 ^ 20 := by
    change (Spend.keyHashCode hash sig).length ≤ 2 ^ 20
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have limits := pairLimits second bound
  obtain ⟨args, view⟩ := fields (m := image tx.body 1 spent) (i := 1)
    (input := second) limits rfl (fun _ _ => rfl)
  obtain ⟨record, bytes⟩ := view.input 1 (show 1 < 2 by decide)
  exact encoded (tx := tx) (code := code) args view limits (show 1 < 2 by decide)
    (by exact fun h => Nat.not_le_of_gt (show 1 < 2 by decide) h.2)
    record.2.2.2.1 bytes (Spend.LegacyInputs.keyHash_encoded size)

end Example

end BtcLean.Impl.ISA.Core.Legacy.Readback
