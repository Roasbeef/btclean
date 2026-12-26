import BtcLean.Crypto.Sha256
import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.ShaReply

/-!
  # The table of precomputed tag hashes in btcd

  The package chainhash keeps the SHA-256 digests of seven tags in a Go map
  from strings to hashes. A map with at most eight entries is one group: eight
  control bytes and eight entries of 48 bytes. A control byte with the high bit
  marks a free entry. An entry holds the address and the length of its key and
  then the hash. Both binaries use this layout.

  The package initialization fills the map, and no code changes it later. Its
  code is outside the proof, so the content of the map is a premise.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry `j` of the group is free, or its value is the digest of its key. -/
def TagEntry (p : Permissions) (I : Word → Prop) (m : Memory) (group : Word) (j : Nat) : Prop :=
  0x80 ≤ (m (group + word j)).toNat ∨ ∃ key : List UInt8, key.length < 2 ^ 32 ∧
    readLE m (group + word (8 + 48 * j + 8)) 8 = word key.length ∧
    Span (fun x => p.readable x ∧ I x) (readLE m (group + word (8 + 48 * j)) 8) key.length ∧
    ShaReply.argument m (readLE m (group + word (8 + 48 * j)) 8) (word key.length) = key ∧
    ShaReply.argument m (group + word (8 + 48 * j + 16)) 32 = Sha256.sha256 key

/-- The map at `table` has one group, and each of its values is the digest of
the key. The map belongs to the inputs `I`. -/
structure TagMap (p : Permissions) (I : Word → Prop) (m : Memory) (table : Word) : Prop where
  /-- The header of the map. -/
  header : Span (fun x => p.readable x ∧ I x) table 48
  /-- It has no directory, so the third word is the address of the group. -/
  small : readLE m (table + 24) 8 = 0
  /-- No write is in progress. -/
  idle : readLE m (table + 34) 1 = 0
  /-- The control bytes and the entries. -/
  group : Span (fun x => p.readable x ∧ I x) (readLE m (table + 16) 8) 392
  /-- Every entry is free or right. -/
  entries : ∀ j < 8, TagEntry p I m (readLE m (table + 16) 8) j

end BtcLean.Impl.ISA
