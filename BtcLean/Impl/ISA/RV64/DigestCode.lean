import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.RV64.DigestLayout
import BtcLean.Impl.ISA.RV64.HandlerExit

/-!
  # The code between the calls of a hash opcode on RV64

  btcd's functions for the hash opcodes have one shape. They remove the top item
  of the stack, allocate an array, call the hash function, copy the digest from
  the stack to the array and push a slice of the array. This module names the
  straight-line parts.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA (Changes)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code at `base` of a hash opcode with the layout `q`. The array has the
type at `type`, and the hash function starts at `entry`. -/
structure DigestCode (p : Permissions) (base : Word) (code : Array (BitVec 8)) (q : DigestLayout)
    (type entry : Word) : Prop where
  /-- The function opens its frame and calls for the removal of the top item. -/
  start : ∀ {r : Nat → Word} {m : Memory} {f vm : Word}, Mapped base code m →
    r 2 = f + word q.size → r 14 = vm → DataAccess p.readable vm 1 →
    DataAccess p.readable (r 27 + 16) 8 →
    (readLE m (r 27 + 16) 8).toNat + q.size ≤ (f + word q.size).toNat →
    f.toNat + q.size < 2 ^ 64 → Span p.writable f (q.size + 48) → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base, r, m⟩ (fun t => t.pc = btcdRV64NipNBase ∧
      t.regs 1 = base + word q.popped ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
      t.mem = puts m f [(0, 8, r 1), (0, 8, r 1), (q.size + 40, 8, vm)])
  /-- It returns the error of an empty stack. -/
  fail : ∀ {r : Nat → Word} {m : Memory} {f link : Word}, Mapped base code m → r 2 = f →
    r 13 ≠ 0 → readLE m f 8 = link → link &&& ~~~1 = link → DataAccess p.readable f 8 →
    Leaves p f q.size link (· ≠ 0) ⟨base + word q.popped, r, m⟩
  /-- It keeps the item and allocates the array. -/
  make : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base code m → r 2 = f → r 13 = 0 →
    Span p.writable f (q.size + 48) → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word q.popped, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectTrampolineBase ∧ t.regs 1 = base + word q.made ∧ t.regs 2 = f ∧
      t.regs 27 = r 27 ∧ t.regs 10 = type ∧ t.mem = puts m f
        [(q.size - 24, 8, r 12), (q.size - 32, 8, r 11), (q.size - 16, 8, r 10)])
  /-- It keeps the array and passes the item to the hash function. -/
  hash : ∀ {r : Nat → Word} {m : Memory} {f ptr len cap : Word}, Mapped base code m → r 2 = f →
    readLE m (f + word (q.size - 16)) 8 = ptr → readLE m (f + word (q.size - 32)) 8 = len →
    readLE m (f + word (q.size - 24)) 8 = cap → Span p.readable f (q.size + 48) →
    Span p.writable f (q.size + 48) → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word q.made, r, m⟩ (fun t => t.pc = entry ∧
      t.regs 1 = base + word q.hashed ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧
      t.regs 11 = len ∧ t.regs 12 = cap ∧ t.mem = puts m f [(q.size - 8, 8, r 10)])
  /-- It copies the digest to the array. The code for the short digest keeps the
  address of the array in register 6. -/
  copy : ∀ {r : Nat → Word} {m : Memory} {f obj : Word}, Mapped base code m → r 2 = f →
    readLE m (f + word (q.size - 8)) 8 = obj → Span p.readable f (q.size + 48) →
    Span p.writable f (q.size + 48) → f.toNat % 8 = 0 →
    Span p.writable obj q.wide → DisjointRead obj q.wide f (q.size + 48) →
    CheckedArrives p ⟨base + word q.hashed, r, m⟩ (fun t => t.pc = base + word q.copied ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ (q.wide = 20 → t.regs 6 = obj) ∧
      Changes [(f + word 8, q.size - 40), (obj, q.wide)] m t.mem ∧
      ∀ i < q.wide, t.mem (obj + word i) = m (f + word 8 + word i))
  /-- It pushes a slice of the array. -/
  push : ∀ {r : Nat → Word} {m : Memory} {f vm main obj : Word} {d rows : Nat}, Mapped base code m →
    r 2 = f → readLE m (f + word (q.size + 40)) 8 = vm → readLE m (f + word (q.size - 8)) 8 = obj →
    (q.wide = 20 → r 6 = obj) → Span p.readable f (q.size + 48) → f.toNat % 8 = 0 →
    Span p.readable vm 440 → vm.toNat % 8 = 0 →
    SliceAt m (vm + 288) main (word d) (word rows) → d < rows → rows < 2 ^ 31 →
    DataAccess p.writable (vm + 296) 8 → Span p.writable (StackPush.slot main d) 24 →
    (StackPush.slot main d).toNat % 8 = 0 → DataAccess p.readable btcdRV64Barrier 4 →
    readLE m btcdRV64Barrier 4 = 0 → DisjointRead (vm + 296) 8 btcdRV64Barrier 4 →
    DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4 →
    DisjointRead (vm + 296) 8 f (q.size + 48) →
    DisjointRead (StackPush.slot main d) 24 f (q.size + 48) →
    CheckedArrives p ⟨base + word q.copied, r, m⟩ (fun t => t.pc = base + word q.pushed ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write m vm main d obj (word q.wide) (word q.wide))
  /-- It returns nil. -/
  done : ∀ {r : Nat → Word} {m : Memory} {f link : Word}, Mapped base code m → r 2 = f →
    readLE m f 8 = link → link &&& ~~~1 = link → DataAccess p.readable f 8 →
    Leaves p f q.size link (· = 0) ⟨base + word q.pushed, r, m⟩
  /-- The sizes. -/
  fits : 112 ≤ q.size ∧ q.size ≤ 176 ∧ q.size % 8 = 0 ∧ q.wide ≤ 32
  /-- The return points are even. -/
  even : ∀ e ∈ [q.popped, q.made, q.hashed], (base + word e) &&& ~~~1 = base + word e

end BtcLean.Impl.ISA.RV64
