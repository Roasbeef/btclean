import BtcLean.Impl.ISA.X86.InterpreterGrowCall
import BtcLean.Impl.ISA.X86.InterpreterInsertPlan

/-!
  # The code of an insertion into a full stack on x86-64

  This is what the code must do between two calls to the storage functions.
  The new element goes to place `i` of a full stack with `n` elements.

  Checked claims:
  * The definitions use the same steps for both copies of the code.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

/-- The frame of the insertion without the calls that it makes. -/
def insertFrame (sp : Word) : Word × Nat := (sp + 18446744073709551608#64, 112)

/-- The state after the copy of the contents. -/
def InsertSite (P : InsertPlan) (fs sp array a : Word) (len : Nat) (t : State) : Prop :=
  t.pc = P.filled ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
    (∀ j ∈ calleeSaved, t.regs j = P.filledRegs array j) ∧ t.regs 1 = a ∧
    t.regs P.sizeAt = word len

/-- The two loops move the headers around the place of the new one. -/
def Parted (m heap : Memory) (out array : Word) (i n : Nat) : Prop :=
  ∃ mid, Relocated m mid out array i ∧
    Relocated mid heap (out + word (24 * i)) (array + word (24 * (i + 1))) (n - i)

/-- The code between the calls of an insertion. `Code` says that the code is
in the memory. The caller's registers are `g`, and the frame has `size` bytes. -/
structure InsertCode (p : Permissions) (Code : Memory → Prop) (P : InsertPlan)
    (fs sp vec out item ptr guard back : Word) (g : Nat → Word) (size i n len : Nat) : Prop where
  /-- The new header starts with null pointers, and the code requests a block
  for the contents. -/
  request : ∀ {m : Memory} {r : Nat → Word} {f : Flags} {array : Word}, Code m → r 4 = sp →
    (∀ j ∈ calleeSaved, r j = P.outerRegs j) → r 0 = array → Slots m sp P.outerVals →
    UserSpan p.writable (array + word (24 * i)) 24 →
    Apart (growRange sp) (array + word (24 * i), 24) → UserSpan p.readable item 16 →
    Apart (array + word (24 * i), 24) (item, 24) →
    readLE m item 8 = ptr → readLE m (item + 8#64) 8 = ptr + word len →
    CheckedArrives p ⟨P.outerBack, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(array + word (24 * i), 24), insertFrame sp] m t.mem ∧
      if len = 0 then InsertSite P fs sp array 0 0 t ∧ Slots t.mem sp P.filledVals ∧
        readLE t.mem (array + word (24 * i)) 8 = 0 ∧
        readLE t.mem (array + word (24 * i) + 16#64) 8 = 0
      else Calling sp fs (P.itemRegs array) heap (HeapService.new).base P.itemBack t ∧
        t.regs 7 = word len ∧ Slots t.mem sp P.itemVals)
  /-- The new header gets the block, and the copy starts. -/
  copy : ∀ {m : Memory} {r : Nat → Word} {f : Flags} {array a : Word}, Code m → r 4 = sp →
    (∀ j ∈ calleeSaved, r j = P.itemRegs array j) → r 0 = a → Slots m sp P.itemVals →
    UserSpan p.writable (array + word (24 * i)) 24 →
    Apart (growRange sp) (array + word (24 * i), 24) → UserSpan p.readable item 16 →
    readLE m item 8 = ptr → readLE m (item + 8#64) 8 = ptr + word len → 0 < len →
    UserSpan p.readable ptr 1 → UserSpan p.writable a 1 →
    CheckedArrives p ⟨P.itemBack, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(array + word (24 * i), 24), insertFrame sp] m heap ∧
      readLE heap (array + word (24 * i)) 8 = a ∧
      readLE heap (array + word (24 * i) + 16#64) 8 = a + word len ∧
      if len = 1 then InsertSite P fs sp array a len t ∧ Slots heap sp P.filledVals ∧
        t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp fs (P.copyRegs array) heap (HeapService.move).base P.copyBack t ∧
        t.regs 7 = a ∧ t.regs 6 = ptr ∧ t.regs 2 = word len ∧ Slots heap sp P.copyVals)
  /-- memmove returns the start of the copy. -/
  copied : ∀ {m : Memory} {r : Nat → Word} {f : Flags} {array a : Word}, Code m → r 4 = sp →
    (∀ j ∈ calleeSaved, r j = P.copyRegs array j) → r 0 = a → Slots m sp P.copyVals →
    CheckedArrives p ⟨P.copyBack, r, f, m, fs⟩ (fun t =>
      InsertSite P fs sp array a len t ∧ t.mem = m ∧ Slots m sp P.filledVals)
  /-- The headers move, and the code releases the old block. -/
  move : ∀ {m : Memory} {r : Nat → Word} {f : Flags} {array a : Word}, Code m →
    InsertSite P fs sp array a len ⟨P.filled, r, f, m, fs⟩ →
    UserSpan p.writable (array + word (24 * i) + 8#64) 8 →
    UserSpan p.writable array (24 * (n + 1)) → UserSpan p.readable out (24 * n) →
    DisjointRead array (24 * (n + 1)) out (24 * n) → (n = 0 ↔ out = 0) →
    UserSpan p.readable (vec + 16#64) 8 →
    DisjointRead array (24 * (n + 1)) (vec + 16#64) 8 →
    readLE m (vec + 16#64) 8 = out + word (24 * n) →
    CheckedArrives p ⟨P.filled, r, f, m, fs⟩ (fun t => ∃ heap,
      Parted (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) heap out array i n ∧
      if n = 0 then t.pc = P.freed ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = P.freedRegs array j) ∧ t.mem = heap
      else Calling sp fs (P.freedRegs array) heap (HeapService.delete).base P.freed t ∧
        t.regs 7 = out ∧ t.regs 6 = word (24 * n))
  /-- The code stores the new header of the stack and returns. -/
  leave : ∀ {m : Memory} {r : Nat → Word} {f : Flags} {array : Word}, Code m → r 4 = sp →
    (∀ j ∈ calleeSaved, r j = P.freedRegs array j) → Slots m sp P.filledVals →
    readLE m (fs + 40#64) 8 = guard → UserSpan p.writable vec 24 →
    Apart (growRange sp) (vec, 24) →
    CheckedArrives p ⟨P.freed, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + BitVec.ofNat 64 size ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧
      t.fsBase = fs ∧ Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n))
  /-- The return addresses are in the user's half of the address space. -/
  user : P.outerBack.toNat < 2 ^ 47 ∧ P.itemBack.toNat < 2 ^ 47 ∧ P.copyBack.toNat < 2 ^ 47 ∧
    P.freed.toNat < 2 ^ 47 ∧ back.toNat < 2 ^ 47
  /-- The spilled words are in the frame. -/
  fits : ∀ v ∈ P.outerVals ++ (P.itemVals ++ (P.copyVals ++ P.filledVals)),
    (v.1 - 0#64).toNat + 8 ≤ 112

end BtcLean.Impl.ISA.X86.Interpreter
