import BtcLean.Block.Weight
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxCache
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # The fields of a block of btcutil that change

  The structure btcutil.Block stores the serialization of its block, the hash and the height.
  The methods Bytes and Hash compute a value in the first call. These fields are in 64 bytes
  behind the pointer to the wire.MsgBlock.

  Checked claims:
  * `HashCell.same`, `HashCell.lift`: the hash stays the same.
  * `BlockCells.same`: writes to other ranges keep the fields.
  * `BlockCells.lift`: so do more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize (Codec)

/-- The slice at `a` is empty, or it has these bytes, which no function changes. -/
def RawCell (G : Program) (S : Given) (m : Memory) (a : Word) (bytes : List UInt8) : Prop :=
  readLE m (a + 8#64) 8 = 0#64 ∨ Text G S (readLE m a 8) bytes ∧
    readLE m (a + 8#64) 8 = BitVec.ofNat 64 bytes.length ∧
      ∃ cap, readLE m (a + 16#64) 8 = BitVec.ofNat 64 cap ∧ bytes.length ≤ cap ∧ cap < 2 ^ 63

/-- The pointer at `a` is nil, or it points to these bytes. They are in a range of `hs`, or no
function changes them. -/
def HashCell (G : Program) (S : Given) (m : Memory) (hs : List (Word × Nat)) (a : Word)
    (bytes : List UInt8) : Prop :=
  Cached G m hs a bytes ∨ readLE m a 8 ≠ 0#64 ∧ Text G S (readLE m a 8) bytes

/-- The structure at `x` has the height `n`. The other fields are empty, or they have the right
values for the block. The range of a stored hash is in `hs`, or no function changes the hash. -/
structure BlockCells (G : Program) (S : Given) (m : Memory) (hs : List (Word × Nat)) (x : Word)
    (B : BtcLean.Block) (n : Nat) : Prop where
  /-- The program may write the fields. -/
  own : Owned G.p.readable G.p.writable 8 (x + 8#64, 64)
  /-- The serialization. -/
  raw : RawCell G S m (x + 8#64) (Codec.encode B)
  /-- The serialization without witnesses. -/
  plain : RawCell G S m (x + 32#64) B.encodeStripped
  /-- The hash. -/
  hash : HashCell G S m hs (x + 56#64) B.header.hash.bytes
  /-- The height. -/
  height : readLE m (x + 64#64) 4 = BitVec.ofNat 64 n

variable {G : Program} {S S' : Given} {m heap : Memory} {hs hs' : List (Word × Nat)} {a x : Word}
  {bytes : List UInt8} {B : BtcLean.Block} {n k : Nat}

/-- Writes to other ranges keep a slice. -/
theorem RawCell.same (h : RawCell G S m a bytes) (same : Same (a, 24) m heap) :
    RawCell G S heap a bytes := by
  unfold RawCell
  rw [same.read (show Part (a, 8) (a, 24) by region),
    same.read (show Part (a + 8#64, 8) (a, 24) by region),
    same.read (show Part (a + 16#64, 8) (a, 24) by region)]
  exact h

/-- More inputs keep a slice. -/
theorem RawCell.lift (h : RawCell G S m a bytes) (e : Extends S S') : RawCell G S' m a bytes :=
  h.imp_right fun ⟨text, rest⟩ => ⟨e.text text, rest⟩

/-- Writes to other ranges keep the pointer to the hash and the hash. -/
theorem HashCell.same (h : HashCell G S m hs a bytes) (same : readLE heap a 8 = readLE m a 8)
    (more : hs ⊆ hs') (kept : ∀ s ∈ hs, Same s m heap) : HashCell G S heap hs' a bytes :=
  h.imp (·.same same more kept) fun ⟨ne, text⟩ => by rw [same]; exact ⟨ne, text⟩

/-- More inputs keep them, too. -/
theorem HashCell.lift (h : HashCell G S m hs a bytes) (e : Extends S S') :
    HashCell G S' m hs a bytes := h.imp_right fun ⟨ne, text⟩ => ⟨ne, e.text text⟩

/-- Writes to other ranges keep the fields. The height may change. -/
theorem BlockCells.same (h : BlockCells G S m hs x B n) (one : Same (x + 8#64, 56) m heap)
    (two : readLE heap (x + 64#64) 4 = BitVec.ofNat 64 k) (more : hs ⊆ hs')
    (kept : ∀ s ∈ hs, Same s m heap) : BlockCells G S heap hs' x B k where
  own := h.own
  raw := h.raw.same fun y hit => one y ((show Part (x + 8#64, 24) _ by region) y hit)
  plain := h.plain.same fun y hit => one y ((show Part (x + 32#64, 24) _ by region) y hit)
  hash := h.hash.same (one.read (by region)) more kept
  height := two

/-- More inputs keep the fields. -/
theorem BlockCells.lift (h : BlockCells G S m hs x B n) (e : Extends S S') :
    BlockCells G S' m hs x B n :=
  { h with
    raw := h.raw.lift e
    plain := h.plain.lift e
    hash := h.hash.lift e }

end BtcLean.Impl.ISA.RV64.Go
