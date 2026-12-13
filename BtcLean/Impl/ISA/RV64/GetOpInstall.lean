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
  * With a map the caller checks all loads and header stores.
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

/-- The checked read of a null old pointer leads directly to the header
update with no runtime call. -/
theorem skipReleaseWithAccess {mode : Option Permissions}
    (s : State)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (read : Need mode (fun p => DataAccess p.readable vec 8))
    (copy : Copied base vec src fresh w initial before op n s)
    (hm : Mapped base coreRV64GetOp s.mem) (null : readLE s.mem vec 8 = 0) :
    ArrivesWith mode s (Prepared base vec fresh w initial s.mem op n) := by
  obtain ⟨pc, a, heap⟩ := s
  obtain ⟨atTest, held, code, size, length, data, _⟩ := copy
  dsimp only at atTest held code size length data hm null ⊢
  subst pc
  rv_block hm
  rw [held.2.2.2.1, null, ite_eq_left (by decide)]
  exact ⟨read, _, .refl, rfl, rfl, held, code, size, length, data⟩

/-- With no previous allocation, the old pointer test jumps straight to
the header update without changing memory. -/
theorem skipRelease (s : State)
    (copy : Copied base vec src fresh w initial before op n s)
    (hm : Mapped base coreRV64GetOp s.mem) (null : readLE s.mem vec 8 = 0) :
    Arrives s (Prepared base vec fresh w initial s.mem op n) :=
  skipReleaseWithAccess (mode := none) s (by simp [Need]) (by simp [Need]) copy hm null

/-- The continuation reads the two aligned spills before the header update
when a map is supplied. -/
theorem afterReleaseWithAccess {mode : Option Permissions}
    (hm : Mapped base coreRV64GetOp m)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (reload : Need mode (fun p => DataAccess p.readable w.sp 8 ∧
      DataAccess p.readable (w.sp + 8) 8))
    (held : HeldAt vec w initial (put (put r 12 w.dst) 13 vec))
    (dst : readLE m (w.sp + 8) 8 = w.dst) (hdr : readLE m w.sp 8 = vec)
    (opcode : r 19 = word op.toNat) (size : r 20 = word n)
    (length : r 21 = word n) (data : r 22 = fresh) :
    ArrivesWith mode ⟨base + 370, r, m⟩ (Prepared base vec fresh w initial m op n) := by
  rv_block hm 374
  have stack : r 2 = w.sp := held.1
  rw [stack, dst, hdr]
  refine ⟨fun p h => (reload p h).2, fun p h => (reload p h).1, ?_⟩
  exact ⟨_, .refl, rfl, rfl, held, opcode, size, length, data⟩

/-- If deletion preserves the two spills, the continuation reloads
them before the first vector store. -/
theorem afterRelease (hm : Mapped base coreRV64GetOp m)
    (held : HeldAt vec w initial (put (put r 12 w.dst) 13 vec))
    (dst : readLE m (w.sp + 8) 8 = w.dst) (hdr : readLE m w.sp 8 = vec)
    (opcode : r 19 = word op.toNat) (size : r 20 = word n)
    (length : r 21 = word n) (data : r 22 = fresh) :
    Arrives ⟨base + 370, r, m⟩ (Prepared base vec fresh w initial m op n) :=
  afterReleaseWithAccess (mode := none) hm (by simp [Need]) (by simp [Need])
    held dst hdr opcode size length data

/-- The three vector stores and the cursor load check the supplied access
permissions and retain the operands of the final cursor update. -/
theorem installWithAccess {mode : Option Permissions}
    (s : State) (ready : Prepared base vec fresh w initial m op n s)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun p => DataAccess p.readable w.iter 8 ∧
      Span p.writable vec 24 ∧ vec.toNat % 8 = 0))
    (hm : Mapped base coreRV64GetOp m)
    (safe : DisjointRead vec 24 base coreRV64GetOp.size)
    (cursor : readLE m w.iter 8 = src) :
    ArrivesWith mode s fun t =>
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
  refine ⟨fun p h => (access p h).1, fun p h => ⟨(access p h).2.2,
    by simpa using (access p h).2.1.field 0 8 (by decide)⟩, ?_⟩
  rv_block one
  rw [held.2.2.2.1]
  refine ⟨fun p h => Spend.rvSlot (access p h).2.1 (access p h).2.2
    (by decide) (by decide) (by decide), ?_⟩
  rv_block two
  rw [held.2.2.2.1]
  refine ⟨fun p h => Spend.rvSlot (access p h).2.1 (access p h).2.2
    (by decide) (by decide) (by decide), ?_⟩
  rv_block three
  exact ⟨_, .refl, rfl, rfl, held, opcode, size, rfl⟩

/-- After updating all three fields, the reader has the cursor and
length it needs to publish the parsed token. -/
theorem install (s : State) (ready : Prepared base vec fresh w initial m op n s)
    (hm : Mapped base coreRV64GetOp m)
    (safe : DisjointRead vec 24 base coreRV64GetOp.size)
    (cursor : readLE m w.iter 8 = src) :
    Arrives s fun t =>
      t.pc = base + 182 ∧ t.mem = Output.install m vec fresh n ∧ HeldAt vec w initial t.regs ∧
      t.regs 19 = word op.toNat ∧ t.regs 20 = word n ∧ t.regs 9 = src :=
  installWithAccess (mode := none) s ready (by simp [Need]) (by simp [Need]) hm safe cursor

end BtcLean.Impl.ISA.RV64.GetOp
