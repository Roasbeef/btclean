import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # A vector of pointers that count references, in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The object at `w` is a vector with pointers to the objects `xs`. Each pointer comes with a
record that counts references. The entries are in the blocks `bs`. -/
structure RefVector (p : Permissions) (w : Word) (bs : List (Word × Nat)) (xs : List Word)
    (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (w, 24)
  /-- The end of the entries. -/
  last : readLE m (w + 8#64) 8 = readLE m w 8 + BitVec.ofNat 64 (16 * xs.length)
  /-- They fit into the memory. -/
  small : 16 * xs.length < 2 ^ 63
  /-- The entries. -/
  items : ∀ (j : Nat) (x : Word), xs[j]? = some x →
    Shown p.readable 8 (readLE m w 8 + BitVec.ofNat 64 (16 * j), 8) ∧
      readLE m (readLE m w 8 + BitVec.ofNat 64 (16 * j)) 8 = x ∧
        ∃ b ∈ bs, Part (readLE m w 8 + BitVec.ofNat 64 (16 * j), 8) b
  /-- The blocks are apart from the object. -/
  apart : ((w, 24) :: bs).Pairwise Apart

end BtcLean.Impl.ISA.RV64.Chain
