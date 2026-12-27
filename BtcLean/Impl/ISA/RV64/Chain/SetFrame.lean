import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.KeySet
import BtcLean.Impl.ISA.RV64.Chain.SetFrame.InsertSaved
import BtcLean.Impl.ISA.RV64.Chain.SetFrame.InsertSite
import BtcLean.Impl.ISA.RV64.Chain.SetFrame.SetCover

/-!
  # The frame of the insertion into a set in Core on RV64

  `std::set<COutPoint>::insert` walks from the root to the place of the new
  outpoint. If the set does not have it yet, the function makes a node and adds it
  to the tree.

  Checked claims:
  * `insertExit`: the end of the function returns the registers 8 and 14. The
    lowest byte of the second one tells whether the outpoint is new.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell h : Word} {t : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat}

/-- The frame survives a call that keeps its bytes. -/
theorem InsertSaved.copied (h : InsertSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 72#64) (r 2 - 72#64) 72)
    (guard : Copy mid heap cell cell 8) : InsertSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := h
  constructor <;> rv_fact

/-- The registers of the function. -/
structure InsertRegs (cell h : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 96#64
  /-- The outpoint. -/
  u9 : u 9 = r 11
  /-- The set. -/
  u19 : u 19 = r 10
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The header. -/
  u21 : u 21 = h
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r

/-- The lowest byte of a number in memory is the first one. -/
theorem lowest_byte (m : Memory) (a : Word) (n : Nat) :
    (readLE m a (n + 1)).setWidth 8 = m a := by
  induction n with
  | zero =>
    rw [readByte]
    simp
  | succ n ih =>
    rw [readLE, BitVec.setWidth_or, ih]
    refine Eq.trans (congrArg (m a ||| ·) ?_) (BitVec.or_zero)
    ext i lt
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getElem_zero]
    rw [show decide (i < 8 * (n + 1)) = true by simp; omega]
    simp

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem insertExit {post : State → Prop}
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (saved : InsertSaved p lib cell r heap) (regs : InsertRegs cell h r u)
    (next : ∀ q fin, q 10 = u 8 → (q 11).setWidth 8 = (u 14).setWidth 8 → q 2 = r 2 →
      Keeps CoreSha.saved q r → Changes [(r 2 - 80#64, 8)] heap fin →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, fin⟩ post) :
    Leads p lib ⟨coreRV64SetInsertBase + 340#64, u, heap⟩ post := by
  obtain ⟨u2, u9, u19, u20, u21, kept⟩ := regs
  have code' := saved.code .setInsert
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ _ ?_ ?_ ?_ ?_ ?_
  · rv_fact
  · simp only [↓readPut]
    rw [show (8 : Nat) = 7 + 1 from rfl, lowest_byte]
    simp [storeLE]
  · rv_fact
  · rv_keeps
  · region

end BtcLean.Impl.ISA.RV64.Chain
