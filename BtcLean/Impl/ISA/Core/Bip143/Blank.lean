import BtcLean.Impl.ISA.Core.Bip143.Slots

/-!
  # Clearing the three local hashes

  A hash that the hash type leaves out is zero in the preimage. The
  routine clears all three slots first and then fills those it needs.

  Checked claims:
  * After the twelve word stores each slot holds the zero hash.
  * No other byte changes.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.StackBlock

/-- The block of all three hashes. -/
def hashes : Word × Nat := (176#64, 96)

/-- Storing one hash changes only its slot. -/
theorem hash_changes (m : Memory) (sp o w0 w1 w2 w3 : Word) :
    Changes (spots sp [(o, 32)]) m (put32 m (sp + o) w0 w1 w2 w3) :=
  put32_changes m (sp + o) w0 w1 w2 w3

/-- Copying a hash into a slot changes only that slot. -/
theorem fetch_changes (m : Memory) (sp o src : Word) :
    Changes (spots sp [(o, 32)]) m (fetch m (sp + o) src) := hash_changes m sp o _ _ _ _

/-- A copied slot holds the bytes of the source. -/
theorem fetch_copy (m : Memory) (a src : Word) :
    ShaReply.argument (fetch m a src) a 32#64 = ShaReply.argument m src 32#64 := put32_copy

/-- A change of one slot is a change of the block. -/
theorem hash_block {m heap : Memory} {sp o : Word} (h : Changes (spots sp [(o, 32)]) m heap)
    (fits : (o - 176#64).toNat + 32 ≤ 96) : Changes (spots sp [hashes]) m heap :=
  spots_cover h (by simpa [hashes] using fits)

/-- All three hashes after they are cleared. -/
def blank (m : Memory) (sp : Word) : Memory :=
  put32 (put32 (put32 m (sp + 176#64) 0 0 0 0) (sp + 208#64) 0 0 0 0) (sp + 240#64) 0 0 0 0

/-- Clearing gives all three zero hashes and changes only their block. -/
theorem blank_spec (m : Memory) (sp : Word) :
    Changes (spots sp [hashes]) m (blank m sp) ∧ Slots (blank m sp) sp Script.Sighash.zeroHash
      Script.Sighash.zeroHash Script.Sighash.zeroHash := by
  have c1 := hash_changes m sp 176#64 0 0 0 0
  have c2 := hash_changes (put32 m (sp + 176#64) 0 0 0 0) sp 208#64 0 0 0 0
  have c3 := hash_changes (put32 (put32 m (sp + 176#64) 0 0 0 0) (sp + 208#64) 0 0 0 0) sp
    240#64 0 0 0 0
  have start : Slots m sp _ _ _ := ⟨rfl, rfl, rfl⟩
  exact ⟨((hash_block c1 (by decide)).trans (hash_block c2 (by decide))).trans
    (hash_block c3 (by decide)),
    ((start.first c1 put32_zero).second c2 put32_zero).third c3 put32_zero⟩

end BtcLean.Impl.ISA.Core.Bip143
