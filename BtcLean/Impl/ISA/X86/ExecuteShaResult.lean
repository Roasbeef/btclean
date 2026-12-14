import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.X86.ExecuteShaFrame

/-!
  # The modeled x86-64 Sum256 result and argument spill area

  Checked claims:
  * The modeled reply fills the 32-byte result above the saved
    link, followed by the data, length and capacity spill words.
  * The digest is Lean's SHA-256 of the actual source bytes.
  * The lower callee stack has a separate arbitrary memory effect.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.Btcd.RiscV (readLE_store64)

/-- The linked prologue spills the three slice words at incoming
RSP +40, +48 and +56, immediately following its 32-byte return area. -/
def shaWords (m : Memory) (dest ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (dest + 32#64) ptr)
    (dest + 40#64) len) (dest + 48#64) cap

/-- The primitive hashes the incoming slice, preserving the actual
argument spill words alongside the resulting digest. -/
def shaResult (m : Memory) (dest ptr len cap : Word) : Memory :=
  shaWords (ShaReply.write m ptr len dest) dest ptr len cap

/-- Only the result and its three neighboring argument slots can change
in the modeled caller area. -/
theorem shaResult_frame (m : Memory) (dest ptr len cap : Word) :
    Framed m (shaResult m dest ptr len cap) dest 56 := by
  unfold shaResult shaWords
  iterate 3 apply Framed.write (by decide)
  intro a n away
  exact ShaReply.framed _ _ _ _ _ _ (fun j hj => le_trans (by decide : 32 ≤ 56) (away j hj))

/-- The spill slots contain exactly the input slice words in order. -/
theorem shaResult_spills (m : Memory) (dest ptr len cap : Word) :
    SliceAt (shaResult m dest ptr len cap) (dest + 32#64) ptr len cap := by
  simp (disch := decide) only [SliceAt, shaResult, shaWords, BitVec.add_assoc,
    BitVec.reduceAdd, DisjointRead.read_field, readLE_store64, and_self]

/-- Each byte in the modeled 32-byte result is the corresponding byte
of the independent SHA-256 computation on the incoming slice. -/
theorem shaResult_digest {bytes : List UInt8} (dest cap : Word)
    (length : len = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (input : ∀ j (hj : j < bytes.length), m (ptr + word j) = bytes[j].toBitVec)
    (j : Nat) (hj : j < (Sha256.sha256 bytes).length) :
    shaResult m dest ptr len cap (dest + word j) = (Sha256.sha256 bytes)[j].toBitVec := by
  have writes : Framed (ShaReply.write m ptr len dest)
      (shaResult m dest ptr len cap) (dest + 32#64) 24 := by
    intro a n gap
    have one := gap.storeField 0 8 (by decide)
    have two := gap.storeField 8 8 (by decide)
    have three := gap.storeField 16 8 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at one two three
    erw [shaResult, shaWords, three.read_store, two.read_store, one.read_store]
  have apart : DisjointRead (dest + 32#64) 24 dest 32 := by
    simpa using DisjointRead.atOffsets dest (src := 0) (dst := 32)
      (width := 24) (count := 32) (by decide)
  exact (writes.byte apart (hj.trans_le (Sha256.sha256_length bytes).le)).trans
    (ShaReply.digest length bound input j hj)

end BtcLean.Impl.ISA.X86.Execute
