import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.TaprootArgs
import BtcLean.Script.Taproot.Tweak

/-!
  # The tags of the Taproot tree hashes in btcd

  The tree hashes of BIP341 use the tags TapLeaf, TapBranch and TapTweak. btcd
  keeps each tag in a package variable, a slice of three words that points to
  the text. This module lists the linked variables and texts of both
  binaries. It also states the key tweak for a given tweak hash, because btcd
  computes the hash and the key in two functions.

  Checked claims:
  * The key tweak of the reference is the key tweak for its own tweak hash.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Taproot BtcLean.Secp256k1

/-- The tags of the tree hashes. -/
inductive TapTag where
  /-- The hash of a script. -/
  | leaf
  /-- The hash of two nodes. -/
  | branch
  /-- The hash of an internal key and a root. -/
  | tweak

namespace TapTag

/-- The tag. -/
def name : TapTag → String
  | leaf => "TapLeaf"
  | branch => "TapBranch"
  | tweak => "TapTweak"

/-- The length of the tag. -/
def size : TapTag → Nat
  | leaf => 7
  | branch => 9
  | tweak => 8

/-- The variable and the text of the tag in the RV64 binary. -/
def rv64 : TapTag → (Word × Array (BitVec 8)) × (Word × Array (BitVec 8))
  | leaf => ((btcdRV64TapLeafTagBase, btcdRV64TapLeafTag),
      (btcdRV64TapLeafTextBase, btcdRV64TapLeafText))
  | branch => ((btcdRV64TapBranchTagBase, btcdRV64TapBranchTag),
      (btcdRV64TapBranchTextBase, btcdRV64TapBranchText))
  | tweak => ((btcdRV64TapTweakTagBase, btcdRV64TapTweakTag),
      (btcdRV64TapTweakTextBase, btcdRV64TapTweakText))

/-- The variable and the text of the tag in the x86-64 binary. -/
def x86 : TapTag → (Word × Array (BitVec 8)) × (Word × Array (BitVec 8))
  | leaf => ((btcdAMD64TapLeafTagBase, btcdAMD64TapLeafTag),
      (btcdAMD64TapLeafTextBase, btcdAMD64TapLeafText))
  | branch => ((btcdAMD64TapBranchTagBase, btcdAMD64TapBranchTag),
      (btcdAMD64TapBranchTextBase, btcdAMD64TapBranchText))
  | tweak => ((btcdAMD64TapTweakTagBase, btcdAMD64TapTweakTag),
      (btcdAMD64TapTweakTextBase, btcdAMD64TapTweakText))

/-- The linked texts are the tags. -/
theorem texts_eq (k : TapTag) :
    k.rv64.2.2.toList.map UInt8.ofBitVec = k.name.toUTF8.toList ∧
      k.x86.2.2.toList.map UInt8.ofBitVec = k.name.toUTF8.toList := by
  cases k <;> decide +kernel

end TapTag

/-- The key tweak for a given tweak hash. -/
def tweaked (key hash : List UInt8) : Option (Bool × List UInt8) :=
  match parseXOnly key with
  | none => none
  | some P =>
    if natOfBytes hash < groupOrder then
      match Point.add P (Point.smul (natOfBytes hash) Point.generator) with
      | .infinity => none
      | .affine x y => some (y % 2 == 1, bytesOfNat 32 x)
    else none

/-- The reference tweaks the key by its own hash. -/
theorem tweakPubKey_eq (key root : List UInt8) :
    tweakPubKey key root = tweaked key (tapTweak key root) := rfl

/-- A key that does not parse has no tweak. -/
theorem tweaked_none {key : List UInt8} (hash : List UInt8) (bad : parseXOnly key = none) :
    tweaked key hash = none := by
  rw [tweaked, bad]

/-- The tweaked key has 32 bytes. -/
theorem tweaked_length {key hash out : List UInt8} {odd : Bool}
    (h : tweaked key hash = some (odd, out)) : out.length = 32 := by
  unfold tweaked at h
  split at h
  · cases h
  split_ifs at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, bytesOfNat_length]

end BtcLean.Impl.ISA.Taproot
