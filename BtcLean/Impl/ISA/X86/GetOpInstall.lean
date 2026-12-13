import BtcLean.Impl.ISA.X86.GetOpFresh
import BtcLean.Impl.ISA.Core.Install
import BtcLean.Impl.ISA.Frame

/-!
  # Publishing a larger x86-64 vector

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

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec src fresh fs : Word} {w : Area} {m before : Memory}
  {r : Nat → Word} {n : Nat} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The reader has the register operands needed for the header update. -/
def Prepared (base vec fresh fs : Word) (w : Area) (m : Memory)
    (op : UInt8) (n : Nat) (s : State) : Prop :=
  s.pc = base + 488 ∧ s.mem = m ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    s.regs 14 = word op.toNat ∧ s.regs 15 = word n ∧ s.regs 8 = word n ∧ s.regs 0 = fresh

/-- With no previous allocation, the old pointer test jumps straight to
the header update without changing memory. -/
theorem skipRelease (s : State)
    (copy : Copied base vec src fresh fs w before op n s)
    (hm : Mapped base coreAMD64GetOp s.mem) (null : readLE s.mem vec 8 = 0) :
    Arrives s (Prepared base vec fresh fs w s.mem op n) := by
  obtain ⟨pc, a, flags, heap, seg⟩ := s
  obtain ⟨atTest, held, segment, code, size, length, data, _⟩ := copy
  dsimp only at atTest held segment code size length data hm null ⊢
  subst pc seg
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.2, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, rfl, rfl, held, rfl, code, size, length, data⟩

/-- If deletion preserves the two spills, the continuation reloads
them before the first vector store. -/
theorem afterRelease (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (held : HeldAt vec w r) (opcode : r 14 = word op.toNat) (size : r 15 = word n)
    (length : readLE m w.sp 8 = word n) (data : readLE m (w.sp + 8) 8 = fresh) :
    Arrives ⟨base + 479, r, f, m, fs⟩ (Prepared base vec fresh fs w m op n) := by
  x86_block hm 488
  simp only [zeroAdd, addZero, held.1, length, data]
  exact ⟨_, .refl, rfl, rfl, held, rfl, opcode, size, rfl, rfl⟩

/-- After updating all three fields, the reader has the cursor and
length it needs to publish the parsed token. -/
theorem install (s : State) (ready : Prepared base vec fresh fs w m op n s)
    (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (apart : DisjointRead vec 24 w.iter 8) (cursor : readLE m w.iter 8 = src) :
    Arrives s fun t =>
      t.pc = base + 262 ∧ t.mem = Output.install m vec fresh n ∧ HeldAt vec w t.regs ∧
      t.fsBase = fs ∧ t.regs 14 = word op.toNat ∧ t.regs 15 = word n ∧ t.regs 13 = src := by
  obtain ⟨pc, a, flags, heap, seg⟩ := s
  obtain ⟨atStore, mem, held, segment, opcode, size, length, data⟩ := ready
  dsimp only at atStore mem held segment opcode size length data
  subst pc heap seg
  have one := hm.afterStore (a := vec) 8 fresh (Output.narrow safe (by decide))
  have two := mapped_store (off := 8) (n := 8) (v := fresh + word n) safe (by decide) one
  have three := mapped_store (off := 16) (n := 8) (v := fresh + word n) safe (by decide) two
  have reload := ((Output.narrow apart (by decide : 8 ≤ 24)).read_store m fresh).trans cursor
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.2, data]
  x86_block one
  simp only [zeroAdd, addZero, held.2.2.2, held.2.1, data, length, reload]
  x86_block two
  simp only [zeroAdd, held.2.2.2]
  x86_block three
  exact ⟨_, .refl, rfl, rfl, held, rfl, opcode, size, rfl⟩

end BtcLean.Impl.ISA.X86.GetOp
