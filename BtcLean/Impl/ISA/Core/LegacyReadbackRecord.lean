import BtcLean.Impl.ISA.Core.LegacyRead
import BtcLean.Impl.ISA.ShaReply

/-!
  # Reading a Core record from memory

  The script reader uses the size at offset 28 to choose between
  the inline bytes and an external buffer. A short script can also
  use external storage. Neither the script length nor its address
  is supplied by the expected transaction.

  Checked claims:
  * Both prevector representations yield the original script.
  * Input and output reads recover every stripped record field.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- Locate the script's first byte and logical length from the stored size. -/
def location (m : Memory) (obj : Word) : Word × Word :=
  let size := readLE m (obj + 28) 4
  if size.toNat ≤ 28 then (obj, size) else (readLE m obj 8, size - 29)

/-- Read a script using the location and length in its prevector. -/
def script (m : Memory) (obj : Word) : Script :=
  let loc := location m obj
  ⟨⟨ShaReply.argument m loc.1 loc.2, by
    rw [ShaReply.argument, List.length_ofFn]
    exact BitVec.isLt _⟩⟩

/-- Read the outpoint, scriptSig and sequence from one Core input. -/
def input (m : Memory) (p : Word) : TxIn :=
  ⟨⟨⟨ShaReply.argument m p 32, by simp [ShaReply.argument]⟩,
    UInt32.ofBitVec ((readLE m (p + 32) 4).truncate 32)⟩,
    script m (p + 40), UInt32.ofBitVec ((readLE m (p + 72) 4).truncate 32)⟩

/-- Read the complete 64-bit value and the scriptPubKey from one Core output. -/
def output (m : Memory) (p : Word) : TxOut :=
  ⟨UInt64.ofBitVec (readLE m p 8), script m (p + 8)⟩

variable {m : Memory} {obj ptr stop p : Word}

/-- The header of either representation gives the original pointer and
logical length when the length fits in a signed 32-bit word. -/
theorem readLocation {n : Nat} (storage : Storage m obj ptr n) (fit : n < 2 ^ 31) :
    location m obj = (ptr, word n) := by
  rcases storage with ⟨size, small, rfl⟩ | ⟨size, data⟩
  · have short : (word n).toNat ≤ 28 := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    simp only [location, size, ite_eq_left short]
  · have large : ¬(word (n + 29)).toNat ≤ 28 := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [location, size, ite_eq_right large, data]
    rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 29 = 29 from rfl,
      BitVec.add_sub_cancel]

/-- Reading the represented byte range through its prevector yields
the original script, even when its length is zero. -/
theorem readScript {s : Script} (storage : Storage m obj ptr s.code.val.length)
    (bytes : ScriptRange m ptr stop s.code.val) : script m obj = s := by
  unfold script
  simp only [readLocation storage bytes.bound]
  exact congrArg Script.mk (Subtype.ext (ShaReply.reads rfl s.code.property bytes.contents))

/-- Reading a represented input gives its original fields. -/
theorem readInput {x : TxIn} (record : InputAt m p ptr x)
    (bytes : ScriptRange m ptr stop x.scriptSig.code.val) : input m p = x := by
  have txid : ShaReply.argument m p 32 = x.prevout.txid.val :=
    ShaReply.reads (by rw [x.prevout.txid.property]; rfl)
      (by rw [x.prevout.txid.property]; decide) record.1
  unfold input
  rw [record.2.1, record.2.2.1, readScript record.2.2.2.1 bytes]
  have bytesEq : (⟨ShaReply.argument m p 32, by simp [ShaReply.argument]⟩ : Hash256) =
      x.prevout.txid := Subtype.ext txid
  rw [bytesEq]
  simp

/-- Reading a represented output gives its original amount and script. -/
theorem readOutput {x : TxOut} (record : OutputAt m p ptr x)
    (bytes : ScriptRange m ptr stop x.scriptPubKey.code.val) : output m p = x := by
  unfold output
  rw [record.1, readScript record.2.1 bytes]

end BtcLean.Impl.ISA.Core.Legacy.Readback
