import BtcLean.Impl.ISA.RV64.CoreEvalGrowCall
import BtcLean.Impl.ISA.RV64.CoreEvalInsertPlan

/-!
  # The code of an insertion into a full stack on RV64

  This is what the code must do between two calls to the storage functions.
  The new element goes to place `i` of a full stack with `n` elements.

  Checked claims:
  * The definitions use the same steps for both copies of the code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open X86 (Slots)

/-- The saved words of the frame. -/
def insertFrame (sp : Word) : Word × Nat := (sp + 8#64, 104)

/-- The two loops move the headers around the place of the new one. -/
def Parted (m heap : Memory) (out array : Word) (i n : Nat) : Prop :=
  ∃ mid, Relocated m mid out array i ∧
    Relocated mid heap (out + word (24 * i)) (array + word (24 * (i + 1))) (n - i)

/-- The code between the calls of an insertion. `Code` says that the code is
in the memory. The caller's registers are `g`. -/
structure InsertCode (p : Permissions) (Code : Memory → Prop) (P : InsertPlan)
    (cell sp vec out item ptr guard back : Word) (g : Nat → Word) (i n len : Nat) : Prop where
  /-- The new header starts with null pointers, and the code requests a block
  for the contents. -/
  request : ∀ {m : Memory} {r : Nat → Word} {array : Word}, Code m → r 2 = sp →
    (∀ j ∈ saved, r j = P.outerRegs j) → r 10 = array →
    Span p.writable (array + word (24 * i)) 24 → (array + word (24 * i)).toNat % 8 = 0 →
    Span p.readable item 24 → item.toNat % 8 = 0 →
    readLE m item 8 = ptr → readLE m (item + 8#64) 8 = ptr + word len →
    CheckedArrives p ⟨P.outerBack, r, m⟩ (fun t =>
      Changes [(array + word (24 * i), 24)] m t.mem ∧
      if len = 0 then CallSite sp (P.filledRegs array 0) P.filled t ∧
        readLE t.mem (array + word (24 * i)) 8 = 0 ∧
        readLE t.mem (array + word (24 * i) + 16#64) 8 = 0
      else Calling sp (P.itemRegs array) t.mem (HeapService.new).base P.itemBack t ∧
        t.regs 10 = word len)
  /-- The new header gets the block, and the copy starts. -/
  copy : ∀ {m : Memory} {r : Nat → Word} {array a : Word}, Code m → r 2 = sp →
    (∀ j ∈ saved, r j = P.itemRegs array j) → r 10 = a →
    Span p.writable (array + word (24 * i)) 24 → (array + word (24 * i)).toNat % 8 = 0 →
    Span p.readable item 24 → item.toNat % 8 = 0 →
    readLE m item 8 = ptr → readLE m (item + 8#64) 8 = ptr + word len → 0 < len →
    DataAccess p.readable ptr 1 → DataAccess p.writable a 1 →
    CheckedArrives p ⟨P.itemBack, r, m⟩ (fun t => ∃ heap,
      Changes [(array + word (24 * i), 24)] m heap ∧
      readLE heap (array + word (24 * i)) 8 = a ∧
      readLE heap (array + word (24 * i) + 16#64) 8 = a + word len ∧
      if len = 1 then CallSite sp (P.filledRegs array a) P.filled t ∧
        t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp (P.filledRegs array a) heap (HeapService.move).base P.filled t ∧
        t.regs 10 = a ∧ t.regs 11 = ptr ∧ t.regs 12 = word len)
  /-- The headers move, and the code releases the old block. -/
  move : ∀ {m : Memory} {r : Nat → Word} {array a : Word},
    (∀ heap, Changes [(array, 24 * (n + 1))] m heap → Code heap) → r 2 = sp →
    (∀ j ∈ saved, r j = P.filledRegs array a j) → array.toNat % 8 = 0 → out.toNat % 8 = 0 →
    vec.toNat % 8 = 0 →
    Span p.writable array (24 * (n + 1)) → Span p.readable out (24 * n) →
    DisjointRead array (24 * (n + 1)) out (24 * n) → (n = 0 ↔ out = 0) →
    Span p.readable vec 24 → DisjointRead array (24 * (n + 1)) (vec + 16#64) 8 →
    readLE m (vec + 16#64) 8 = out + word (24 * n) →
    CheckedArrives p ⟨P.filled, r, m⟩ (fun t =>
      Parted (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) t.mem out array i n ∧
      if n = 0 then CallSite sp (P.freedRegs array a) P.freed t
      else Calling sp (P.freedRegs array a) t.mem (HeapService.delete).base P.freed t ∧
        t.regs 10 = out ∧ t.regs 11 = word (24 * n))
  /-- The code stores the new header of the stack and returns. -/
  leave : ∀ {m : Memory} {r : Nat → Word} {array a : Word}, Code m → r 2 = sp →
    (∀ j ∈ saved, r j = P.freedRegs array a j) → Slots m sp P.vals →
    readLE m cell 8 = guard → Span p.writable vec 24 → vec.toNat % 8 = 0 →
    Apart (growRange sp) (vec, 24) →
    CheckedArrives p ⟨P.freed, r, m⟩ (fun t => CallSite (sp + 112#64) g back t ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n))
  /-- The return addresses are even. -/
  even : P.outerBack.toNat % 2 = 0 ∧ P.itemBack.toNat % 2 = 0 ∧ P.filled.toNat % 2 = 0 ∧
    P.freed.toNat % 2 = 0
  /-- The saved words are in the frame. -/
  fits : ∀ v ∈ P.vals, (v.1 - 8#64).toNat + 8 ≤ 104

end BtcLean.Impl.ISA.RV64.CoreEval
