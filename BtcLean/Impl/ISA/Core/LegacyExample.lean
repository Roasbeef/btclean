import BtcLean.Impl.ISA.Core.LegacyImage
import BtcLean.Impl.ISA.Spend.SplitBoundary

/-!
  # A Core checker with three inputs and two outputs

  Empty scripts precede nonempty ones. The selected input follows
  a 28-byte script. A 29-byte second output starts at the next
  aligned address in the output pool. The high-bit amount exercises all
  eight bytes of the record, without claiming monetary validity.

  Checked claims:
  * The last input selects the correct coin and script after two reservations.
  * The empty first output leaves the next amount and script at distinct offsets.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

open Spend.SplitBoundary (input)

namespace Example

private def last : TxIn := input [1, 42] (by decide)

private def spent : Coin := ⟨⟨0x123456789abcd, ⟨⟨[], by decide⟩⟩⟩, ⟨1, false⟩⟩

private def body : TxBody :=
  ⟨0xffffffff, ⟨[input [] (by decide), input (List.replicate 28 0) (by decide), last],
    by decide⟩,
    ⟨[⟨0, ⟨⟨[], by decide⟩⟩⟩, ⟨0x8877665544332211, ⟨⟨List.replicate 29 0xab, by decide⟩⟩⟩],
      by decide⟩, 0x12345678⟩

private theorem sizeAt {m : Memory} {p ptr : Word} {n : Nat}
    (h : Storage m p ptr n) (apart : p ≠ ptr) : readLE m (p + 28) 4 = word (n + 29) :=
  (h.resolve_left fun small => apart small.2.2).1

private theorem view :
    CheckerFields (image body 2 spent) checker transaction 2 spent.output.value.toBitVec ∧
      BodyAt (image body 2 spent) body :=
  fields (input := last) ⟨by decide, by decide, by decide, by decide⟩ rfl (fun _ _ => rfl)

/-- A checker for the third input uses index two, its spent amount
and the correct first and last bytes after both earlier reservations. -/
theorem selected :
    let m := image body 2 spent
    readLE m 0x4814 4 = 2 ∧ readLE m 0x4818 8 = 0x123456789abcd ∧
    readLE m 0x2400030 4 = 0xffffffff ∧ readLE m 0x2400034 4 = 0x12345678 ∧
    readLE m 0x2500100 4 = 32 ∧ readLE m 0x2500114 4 = 31 ∧
    m 0x2e00040 = 1 ∧ m 0x2e00041 = 42 := by
  obtain ⟨args, data⟩ := view
  obtain ⟨record, script⟩ := data.input 2 (by decide)
  have count := sizeAt record.2.2.2.1 (by decide +kernel)
  exact ⟨args.index, args.amountValue, data.version, data.lockTime, record.2.2.2.2,
    count, script.contents 0 (by decide), script.contents 1 (by decide)⟩

/-- A 29-byte output after the empty one retains all amount bits
and both ends of the payload in its separate buffer. -/
theorem secondOutput :
    let m := image body 2 spent
    readLE m 0x2400020 8 = 0x2900050 ∧
    readLE m 0x2900028 8 = 0x8877665544332211 ∧ readLE m 0x2900038 4 = 32 ∧
    readLE m 0x290004c 4 = 58 ∧ m 0x3000020 = 0xab ∧ m 0x300003c = 0xab := by
  obtain ⟨_, data⟩ := view
  obtain ⟨record, script⟩ := data.output 1 (by decide)
  have count := sizeAt record.2.1 (by decide +kernel)
  exact ⟨data.outputEnd, record.1, record.2.2, count,
    script.contents 0 (by decide), script.contents 28 (by decide)⟩

end Example

end BtcLean.Impl.ISA.Core.Legacy
