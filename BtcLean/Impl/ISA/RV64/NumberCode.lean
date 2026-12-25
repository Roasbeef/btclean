import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.RV64.NumberPop
import BtcLean.Impl.ISA.RV64.PushNumber

/-!
  # The code between the calls of a numeric opcode on RV64

  btcd's functions for the arithmetic and comparison opcodes all have one
  shape. They pop their numbers one after the other, keep all but the last one
  in the frame, push the result and return nil. An error of a pop goes straight
  to the caller. This module names the straight-line parts between the calls.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The slot of the number that was popped as number `k`, in the frame of an
opcode with `n` numbers. The slot above the first one has the stack. -/
def numberSlot (n k : Nat) : Nat := 8 + 8 * n - 8 * k

/-- The code at `base` of an opcode that pops `n` numbers and pushes `value` of
them. The pops return to `first` and every twelve bytes after it. The pushes
return to one of the offsets `exits`. -/
structure NumberCode (p : Permissions) (base : Word) (code : Array (BitVec 8)) (n first : Nat)
    (value : List Int → Int) (exits : List Nat) : Prop where
  /-- The function opens its frame and asks for the first number. -/
  start : ∀ {r : Nat → Word} {m : Memory} {f vm : Word}, Mapped base code m →
    r 2 = f + word (24 + 8 * n) → r 14 = vm → DataAccess p.readable vm 1 →
    DataAccess p.readable (r 27 + 16) 8 →
    (readLE m (r 27 + 16) 8).toNat < (f + word (24 + 8 * n)).toNat →
    Span p.readable f (24 + 8 * n) → Span p.writable f (24 + 8 * n) → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base, r, m⟩ (fun t => t.pc = btcdRV64StackPopIntBase ∧
      t.regs 1 = base + word first ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧
      t.mem = puts m f [(0, 8, r 1), (0, 8, r 1), (16 + 8 * n, 8, vm + 288)])
  /-- It keeps a number and asks for the next one. -/
  more : ∀ {k : Nat} {r : Nat → Word} {m : Memory} {f self : Word}, k + 1 < n →
    Mapped base code m → r 2 = f → r 11 = 0 → readLE m (f + word (16 + 8 * n)) 8 = self →
    Span p.readable f (24 + 8 * n) → Span p.writable f (24 + 8 * n) → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word (first + 12 * k), r, m⟩ (fun t =>
      t.pc = btcdRV64StackPopIntBase ∧ t.regs 1 = base + word (first + 12 * (k + 1)) ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = self ∧
      t.mem = puts m f [(numberSlot n k, 8, r 10)])
  /-- An error of a pop is the error of the opcode. -/
  fail : ∀ {k : Nat} {r : Nat → Word} {m : Memory} {f link : Word}, k < n → Mapped base code m →
    r 2 = f → r 11 ≠ 0 → readLE m f 8 = link → link &&& ~~~1 = link → DataAccess p.readable f 8 →
    CheckedArrives p ⟨base + word (first + 12 * k), r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = f + word (24 + 8 * n) ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧
      t.mem = m)
  /-- It pushes the result. -/
  push : ∀ {k : Nat} {r : Nat → Word} {m : Memory} {f self : Word} {got : List Int} {last : Int},
    k + 1 = n → Mapped base code m → r 2 = f → r 11 = 0 →
    readLE m (f + word (16 + 8 * n)) 8 = self → Span p.readable f (24 + 8 * n) →
    f.toNat % 8 = 0 → got.length = k → (∀ i ∈ got ++ [last], i.natAbs < 2 ^ 31) →
    (∀ i < k, readLE m (f + word (numberSlot n i)) 8 = BitVec.ofInt 64 got[i]!) →
    r 10 = BitVec.ofInt 64 last →
    CheckedArrives p ⟨base + word (first + 12 * k), r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase ∧ (∃ e ∈ exits, t.regs 1 = base + word e) ∧ t.regs 2 = f ∧
      t.regs 27 = r 27 ∧ t.regs 10 = self ∧
      t.regs 11 = BitVec.ofInt 64 (value (got ++ [last])) ∧ t.mem = m)
  /-- It returns nil. -/
  done : ∀ {e : Nat} {r : Nat → Word} {m : Memory} {f link : Word}, e ∈ exits → Mapped base code m →
    r 2 = f → readLE m f 8 = link → link &&& ~~~1 = link → DataAccess p.readable f 8 →
    CheckedArrives p ⟨base + word e, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = f + word (24 + 8 * n) ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = m)
  /-- The return points are even. -/
  even : (∀ k < n, (base + word (first + 12 * k)) &&& ~~~1 = base + word (first + 12 * k)) ∧
    ∀ e ∈ exits, (base + word e) &&& ~~~1 = base + word e
  /-- The result fits a 64-bit word. -/
  small : ∀ got : List Int, got.length = n → (∀ i ∈ got, i.natAbs < 2 ^ 31) →
    (value got).natAbs < 2 ^ 63

end BtcLean.Impl.ISA.RV64
