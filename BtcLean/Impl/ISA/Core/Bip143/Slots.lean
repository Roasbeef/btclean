import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.Core.Bip143.Copy

/-!
  # The three local hashes of Core's SignatureHash

  The routine holds the three BIP143 hashes in neighboring local slots
  until it writes them to the main context. Both machines place them
  176, 208 and 240 bytes above the stack pointer.

  Checked claims:
  * A write confined to one slot keeps the other two.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.StackBlock
open ShaReply (argument)

variable {m heap : Memory} {sp : Word} {a b c d : List UInt8}

/-- The three local hashes. -/
structure Slots (m : Memory) (sp : Word) (a b c : List UInt8) : Prop where
  /-- The outpoint hash. -/
  prevouts : argument m (sp + 176#64) 32#64 = a
  /-- The sequence hash. -/
  sequences : argument m (sp + 208#64) 32#64 = b
  /-- The output hash. -/
  outputs : argument m (sp + 240#64) 32#64 = c

/-- A change that avoids all three slots keeps them. -/
theorem Slots.after {os : List (Word × Nat)} (h : Slots m sp a b c)
    (keep : Changes (spots sp os) m heap)
    (gap : ∀ r ∈ os, ∀ i : Fin 96, r.2 ≤ (176#64 + BitVec.ofNat 64 i.val - r.1).toNat) :
    Slots heap sp a b c := by
  have clear := clearSpot sp 176#64 96 gap
  have at_ (o : Nat) (fit : o + 32 ≤ 96) :
      argument heap (sp + (176#64 + BitVec.ofNat 64 o)) 32#64 =
        argument m (sp + (176#64 + BitVec.ofNat 64 o)) 32#64 := by
    rw [← BitVec.add_assoc]
    exact keep.argument (clear.field o 32 fit)
  exact ⟨(at_ 0 (by decide)).trans h.prevouts, (at_ 32 (by decide)).trans h.sequences,
    (at_ 64 (by decide)).trans h.outputs⟩

private theorem other {o : Word} (keep : Changes (spots sp [(o, 32)]) m heap) (q : Word)
    (gap : ∀ i : Fin 32, 32 ≤ (q + BitVec.ofNat 64 i.val - o).toNat) :
    argument heap (sp + q) 32#64 = argument m (sp + q) 32#64 :=
  keep.argument (clearSpot sp q 32 (by simpa using gap))

/-- The first slot is replaced. -/
theorem Slots.first (h : Slots m sp a b c) (keep : Changes (spots sp [(176#64, 32)]) m heap)
    (new : argument heap (sp + 176#64) 32#64 = d) : Slots heap sp d b c :=
  ⟨new, (other keep 208#64 (by decide)).trans h.sequences,
    (other keep 240#64 (by decide)).trans h.outputs⟩

/-- The second slot is replaced. -/
theorem Slots.second (h : Slots m sp a b c) (keep : Changes (spots sp [(208#64, 32)]) m heap)
    (new : argument heap (sp + 208#64) 32#64 = d) : Slots heap sp a d c :=
  ⟨(other keep 176#64 (by decide)).trans h.prevouts, new,
    (other keep 240#64 (by decide)).trans h.outputs⟩

/-- The third slot is replaced. -/
theorem Slots.third (h : Slots m sp a b c) (keep : Changes (spots sp [(240#64, 32)]) m heap)
    (new : argument heap (sp + 240#64) 32#64 = d) : Slots heap sp a b d :=
  ⟨(other keep 176#64 (by decide)).trans h.prevouts,
    (other keep 208#64 (by decide)).trans h.sequences, new⟩

end BtcLean.Impl.ISA.Core.Bip143
