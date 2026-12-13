import BtcLean.Impl.ISA.RV64.GetOpFresh
import BtcLean.Impl.ISA.Core.Install
import BtcLean.Impl.ISA.Frame

/-!
  # Publishing a larger RV64 vector

  The reader skips sized delete for a null pointer. Otherwise it
  recovers the two spills on return from the call. Both paths reach
  the same three header stores and reload the input cursor.

  Checked claims:
  * A null buffer needs no runtime release.
  * Given both saved words at the delete continuation, the reader
    recovers the operands for the vector stores.
  * The reader installs the new allocation and reaches the final
    cursor update with the opcode and payload length.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec src fresh : Word} {w : Area} {m before : Memory}
  {r initial : Nat → Word} {n : Nat} {op : UInt8}

/-- The reader has the register operands needed for the header update. -/
def Prepared (base vec fresh : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (op : UInt8) (n : Nat) (s : State) : Prop :=
  s.pc = base + 374 ∧ s.mem = m ∧ HeldAt vec w initial s.regs ∧
    s.regs 19 = word op.toNat ∧ s.regs 20 = word n ∧ s.regs 21 = word n ∧ s.regs 22 = fresh

/-- With no previous allocation, the old pointer test jumps straight to
the header update without changing memory. -/
theorem skipRelease (s : State)
    (copy : Copied base vec src fresh w initial before op n s)
    (hm : Mapped base coreRV64GetOp s.mem) (null : readLE s.mem vec 8 = 0) :
    Arrives s (Prepared base vec fresh w initial s.mem op n) := by
  obtain ⟨pc, a, heap⟩ := s
  obtain ⟨atTest, held, code, size, length, data, _⟩ := copy
  dsimp only at atTest held code size length data hm null ⊢
  subst pc
  rv_block hm
  rw [held.2.2.2.1, null, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, held, code, size, length, data⟩

/-- If deletion preserves the two spills, the continuation reloads
them before the first vector store. -/
theorem afterRelease (hm : Mapped base coreRV64GetOp m)
    (held : HeldAt vec w initial (put (put r 12 w.dst) 13 vec))
    (dst : readLE m (w.sp + 8) 8 = w.dst) (hdr : readLE m w.sp 8 = vec)
    (opcode : r 19 = word op.toNat) (size : r 20 = word n)
    (length : r 21 = word n) (data : r 22 = fresh) :
    Arrives ⟨base + 370, r, m⟩ (Prepared base vec fresh w initial m op n) := by
  rv_block hm 374
  have stack : r 2 = w.sp := held.1
  rw [stack, dst, hdr]
  exact ⟨_, .refl, rfl, rfl, held, opcode, size, length, data⟩

/-- After updating all three fields, the reader has the cursor and
length it needs to publish the parsed token. -/
theorem install (s : State) (ready : Prepared base vec fresh w initial m op n s)
    (hm : Mapped base coreRV64GetOp m)
    (safe : DisjointRead vec 24 base coreRV64GetOp.size)
    (cursor : readLE m w.iter 8 = src) :
    Arrives s fun t =>
      t.pc = base + 182 ∧ t.mem = Output.install m vec fresh n ∧ HeldAt vec w initial t.regs ∧
      t.regs 19 = word op.toNat ∧ t.regs 20 = word n ∧ t.regs 9 = src := by
  obtain ⟨pc, a, heap⟩ := s
  obtain ⟨atStore, mem, held, opcode, size, length, data⟩ := ready
  dsimp only at atStore mem held opcode size length data
  subst pc heap
  have one := hm.afterStore (a := vec) 8 fresh (Output.narrow safe (by decide))
  have two := mapped_store (off := 8) (n := 8) (v := fresh + word n) safe (by decide) one
  have three := mapped_store (off := 16) (n := 8) (v := fresh + word n) safe (by decide) two
  rv_block hm
  rw [held.2.2.2.1, held.2.1, cursor, length, data, BitVec.add_comm (word n)]
  rv_block one
  rw [held.2.2.2.1]
  rv_block two
  rw [held.2.2.2.1]
  rv_block three
  exact ⟨_, .refl, rfl, rfl, held, opcode, size, rfl⟩

end BtcLean.Impl.ISA.RV64.GetOp
