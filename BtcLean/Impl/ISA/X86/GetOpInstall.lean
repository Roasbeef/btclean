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
  * A map checks the old pointer, spills, header stores and cursor reload.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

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

/-- A checked load of a null old pointer skips the runtime call. -/
theorem skipReleaseWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (read : Need mode (fun a => UserSpan a.readable vec 8))
    (s : State)
    (copy : Copied base vec src fresh fs w before op n s)
    (hm : Mapped base coreAMD64GetOp s.mem) (null : readLE s.mem vec 8 = 0) :
    ArrivesWith mode s (Prepared base vec fresh fs w s.mem op n) := by
  obtain ⟨pc, a, flags, heap, seg⟩ := s
  obtain ⟨atTest, held, segment, code, size, length, data, _⟩ := copy
  dsimp only at atTest held segment code size length data hm null ⊢
  subst pc seg
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.2, null, beq_self_eq_true, ↓reduceIte]
  refine ⟨read, ArrivesWith.refl ?_ ⟨rfl, rfl, held, rfl, code, size, length, data⟩⟩
  exact fun a h => ((ex a h).2 488 (by decide +kernel)).1

/-- With no previous allocation, the old pointer test jumps straight to
the header update without changing memory. -/
theorem skipRelease (s : State)
    (copy : Copied base vec src fresh fs w before op n s)
    (hm : Mapped base coreAMD64GetOp s.mem) (null : readLE s.mem vec 8 = 0) :
    Arrives s (Prepared base vec fresh fs w s.mem op n) :=
  skipReleaseWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    s copy hm null

/-- A supplied map checks both spill reloads after sized delete. -/
theorem afterReleaseWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (read : Need mode (fun a => UserSpan a.readable w.sp 16))
    (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (held : HeldAt vec w r) (opcode : r 14 = word op.toNat) (size : r 15 = word n)
    (length : readLE m w.sp 8 = word n) (data : readLE m (w.sp + 8) 8 = fresh) :
    ArrivesWith mode ⟨base + 479, r, f, m, fs⟩ (Prepared base vec fresh fs w m op n) := by
  x86_block hm 488
  simp only [zeroAdd, addZero, held.1, length, data]
  refine ⟨fun a h => (read a h).field 8 8 (by decide),
    fun a h => by simpa using (read a h).field 0 8 (by decide), ?_⟩
  refine ArrivesWith.refl ?_ ⟨rfl, rfl, held, rfl, opcode, size, rfl, rfl⟩
  exact fun a h => ((ex a h).2 488 (by decide +kernel)).1

/-- If deletion preserves the two spills, the continuation reloads
them before the first vector store. -/
theorem afterRelease (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (held : HeldAt vec w r) (opcode : r 14 = word op.toNat) (size : r 15 = word n)
    (length : readLE m w.sp 8 = word n) (data : readLE m (w.sp + 8) 8 = fresh) :
    Arrives ⟨base + 479, r, f, m, fs⟩ (Prepared base vec fresh fs w m op n) :=
  afterReleaseWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    f hm held opcode size length data

/-- The reader checks all header stores and the iterator reload before
reaching the final cursor update with the original opcode and length. -/
theorem installWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => UserSpan a.readable w.iter 8 ∧ UserSpan a.writable vec 24))
    (s : State) (ready : Prepared base vec fresh fs w m op n s)
    (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (apart : DisjointRead vec 24 w.iter 8) (cursor : readLE m w.iter 8 = src) :
    ArrivesWith mode s fun t =>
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
  refine ⟨fun a h => by simpa using (access a h).2.field 0 8 (by decide), ?_⟩
  x86_block one
  simp only [zeroAdd, addZero, held.2.2.2, held.2.1, data, length, reload]
  refine ⟨fun a h => (access a h).1, fun a h => (access a h).2.field 8 8 (by decide), ?_⟩
  x86_block two
  simp only [zeroAdd, held.2.2.2]
  refine ⟨fun a h => (access a h).2.field 16 8 (by decide), ?_⟩
  x86_block three
  refine ArrivesWith.refl ?_ ⟨rfl, rfl, held, rfl, opcode, size, rfl⟩
  exact fun a h => ((ex a h).2 262 (by decide +kernel)).1

/-- After updating all three fields, the reader has the cursor and
length it needs to publish the parsed token. -/
theorem install (s : State) (ready : Prepared base vec fresh fs w m op n s)
    (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (apart : DisjointRead vec 24 w.iter 8) (cursor : readLE m w.iter 8 = src) :
    Arrives s fun t =>
      t.pc = base + 262 ∧ t.mem = Output.install m vec fresh n ∧ HeldAt vec w t.regs ∧
      t.fsBase = fs ∧ t.regs 14 = word op.toNat ∧ t.regs 15 = word n ∧ t.regs 13 = src :=
  installWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    s ready hm safe apart cursor

end BtcLean.Impl.ISA.X86.GetOp
