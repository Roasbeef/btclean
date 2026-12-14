import BtcLean.Impl.ISA.Core.SequenceScript

/-!
  # The witness projection observed by Core for data pushes

  These scripts miss the witness-program and script-hash templates.
  Only the equality of the witness vector's cursors is observed. Use
  equal cursors for an empty witness, or one slot for any nonempty
  witness. Neither the original item count nor its bytes are encoded.

  Checked claims:
  * Both cursor comparison orders give the selected emptiness bit.
  * The three header stores leave all disjoint reads unchanged.
-/

namespace BtcLean.Impl.ISA.Core.SequenceWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

/-- Enable the P2SH and WITNESS bits alone. -/
def flags : Script.Flags := { Script.Flags.none with p2sh := true, witness := true }

/-- The caller's witness header lives outside the script objects and the stack. -/
def address : Word := 0x4900

/-- The second and third vector pointers encode either no slots or one 24-byte slot. -/
def finish (empty : Bool) : Word := if empty then 0x4a00 else 0x4a18

/-- Install the three header fields of the emptiness projection. -/
def install (m : Memory) (empty : Bool) : Memory :=
  store64 (store64 (store64 m address 0x4a00) (address + 8) (finish empty))
    (address + 16) (finish empty)

/-- Only the 24-byte header changes. -/
theorem frame (m : Memory) (empty : Bool) : Framed m (install m empty) address 24 := by
  have start : Framed m m address 24 := fun _ _ _ => rfl
  exact ((start.write (off := 0) (width := 8) (by decide)).write
    (off := 8) (width := 8) (by decide)).write (off := 16) (width := 8) (by decide)

/-- The two comparison orders used by the linked clients both
recover exactly the selected witness emptiness. -/
theorem cursors (m : Memory) (empty : Bool) :
    let out := install m empty
    (readLE out address 8 == readLE out (address + 8) 8) = empty ∧
    (readLE out (address + 8) 8 == readLE out address 8) = empty := by
  have h₁ : DisjointRead (address + 16) 8 address 8 :=
    RV64.EngineWitness.separate (by decide) (by decide) (by decide)
  have h₂ : DisjointRead (address + 8) 8 address 8 :=
    RV64.EngineWitness.separate (by decide) (by decide) (by decide)
  have h₃ : DisjointRead (address + 16) 8 (address + 8) 8 :=
    RV64.EngineWitness.separate (by decide) (by decide) (by decide)
  have word (m : Memory) (a v : Word) :
      readLE (BtcLean.Impl.Btcd.RiscV.storeLE 8 m a v) a 8 = v :=
    BtcLean.Impl.Btcd.RiscV.readLE_store64 m a v
  simp only [install, store64, h₁.read_store, h₂.read_store, h₃.read_store, word]
  cases empty <;> decide

/-- An interval wholly outside the header is disjoint from all three writes. -/
theorem apart {a : Word} {n : Nat}
    (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x4900 ∨ 0x4918 ≤ a.toNat)) :
    DisjointRead address 24 a n :=
  RV64.EngineWitness.separate (by decide) ok.1 ok.2.symm

end BtcLean.Impl.ISA.Core.SequenceWitness
