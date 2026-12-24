import BtcLean.Impl.ISA.RV64.DeletionOwned

/-!
  # The entry of RV64 findAndDelete

  The routine takes a script and a pattern as two Go slices in registers.

  Checked claims:
  * The allocation leaves every fact about the caller's memory in place.
  * A byte outside the whole stack area belongs to the caller.
  * The prologue writes only the link slot and the argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Script (findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag findReserve findSaved findSaved_frame)

set_option maxRecDepth 32768

/-- The registers and memory at the entry. -/
structure Entry (p : Permissions) (c : Call) (code pattern : List UInt8) (s : State) :
    Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64FindAndDeleteBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 120
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The script slice. -/
  slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap
  /-- The pattern slice. Its capacity is not used. -/
  needle : s.regs 13 = c.ptr ∧ s.regs 14 = word pattern.length
  /-- The script bytes. -/
  bytes : ∀ i (hi : i < code.length), s.mem (c.src + word i) = code[i].toBitVec
  /-- The pattern bytes. -/
  push : ∀ i (hi : i < pattern.length), s.mem (c.ptr + word i) = pattern[i].toBitVec
  /-- The stack has room for the routine and the opcode reader. -/
  guard : (readLE s.mem (c.thread + 16) 8).toNat < c.sp.toNat
  /-- The processor flag selects the scalar comparison. -/
  flag : s.mem vectorFlag = 0
  /-- All linked code is loaded. -/
  loaded : ∀ t ∈ texts ++ allocTexts, Mapped t.1 t.2 s.mem
  /-- The allocation code is executable. -/
  exec : ∀ t ∈ allocTexts, TextAccess p t.1 t.2.size
  /-- The byte type descriptor is loaded and readable. -/
  type : Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem ∧
    Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
    DisjointRead (c.sp - 8) 176 btcdRV64ByteTypeBase btcdRV64ByteType.size

variable {p : Permissions} {lib : Library} {c : Call} {code pattern : List UInt8}
  {H : GoHeap} {m old heap : Memory} {s : State}

/-- The allocation leaves every fact about the caller's memory in place. -/
theorem Held.kept (held : Held c code pattern m)
    (kept : ∀ x, H.Safe c.sp old x → heap x = m x)
    (owned : Owned H old c code.length pattern.length) : Held c code pattern heap := by
  have slot (off : Nat) (inside : off + 8 ≤ 168) := read_kept kept (owned.slots.field off 8 inside)
  exact {
    script := fun i hi => (kept _ (owned.script.2 i hi)).trans (held.script i hi)
    push := fun i hi => (kept _ (owned.pattern.2 i hi)).trans (held.push i hi)
    link := by simpa using (slot 0 (by decide)).trans (by simpa using held.link)
    srcSlot := (slot 128 (by decide)).trans held.srcSlot
    sizeSlot := (slot 136 (by decide)).trans held.sizeSlot
    capSlot := (slot 144 (by decide)).trans held.capSlot
    ptrSlot := (slot 152 (by decide)).trans held.ptrSlot
    widthSlot := (slot 160 (by decide)).trans held.widthSlot
    guard := by rw [read_kept kept owned.guard]; exact held.guard
    flag := (kept _ owned.flag).trans held.flag
    loaded := fun t mem i hi =>
      (kept _ ((owned.code t mem).2 i hi)).trans (held.loaded t mem i hi) }

/-- A byte that the call leaves to its caller. It lies outside the frame area
and the argument slots. The caller's own link slot, between the frame and the
argument slots, is such a byte. -/
def Spared (c : Call) (x : Word) : Prop :=
  128 ≤ (x - (c.sp - 8)).toNat ∧ 40 ≤ (x - (c.sp + 128)).toNat

/-- A byte outside the whole stack area belongs to the caller. -/
theorem Spared.outer {x : Word} (off : 176 ≤ (x - (c.sp - 8)).toNat) : Spared c x := by
  have bound := c.sp.isLt
  have place := x.isLt
  unfold Spared
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at off ⊢
  omega

/-- The prologue writes the link slot of the frame and the argument slots. -/
theorem findSaved_writes {sp : Word} {r : Nat → Word} :
    Changes [(sp, 8), (sp + 128, 40)] m (findSaved m sp r) := by
  have slot (off : Nat) (fits : off + 8 ≤ 40) (m : Memory) (v : Word) :
      Changes [(sp, 8), (sp + 128, 40)] m (storeLE 8 m (sp + 128 + BitVec.ofNat 64 off) v) :=
    .store (by simp) fits rfl _ _
  have a : Changes [(sp, 8), (sp + 128, 40)] m (storeLE 8 m (sp + 0) (r 1)) :=
    .store (by simp) (by decide : 0 + 8 ≤ 8) rfl _ _
  have b := a.trans (slot 0 (by decide) _ (r 10))
  have c := b.trans (slot 24 (by decide) _ (r 13))
  have d := c.trans (slot 8 (by decide) _ (r 11))
  have e := d.trans (slot 0 (by decide) _ (r 10))
  have f := e.trans (slot 32 (by decide) _ (r 14))
  have g := f.trans (slot 24 (by decide) _ (r 13))
  have h := g.trans (slot 16 (by decide) _ (r 12))
  simpa only [findSaved, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using h

end BtcLean.Impl.ISA.RV64.Deletion
