import BtcLean.Impl.ISA.RV64.HandlerExit
import BtcLean.Impl.ISA.RV64.NumberBlocks
import BtcLean.Impl.ISA.TimeWords

/-!
  # The code between the calls of a timelock opcode on RV64

  btcd's functions for OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY have
  one shape. They test a script flag, read the top item in place, parse it as a
  number of at most five bytes, and compare it with the transaction. This module
  names the straight-line parts.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code at `base` of a timelock opcode with the flag `bit` and the check
`passes`. Without the flag it goes to the offset `off`. The number parser returns
to the offset 182, and the errors of the function itself return to one of the
offsets `exits`. -/
structure TimeCode (p : Permissions) (base : Word) (code : Array (BitVec 8)) (bit : Word)
    (passes : Nat → Nat → Nat → Int → Bool) (off : Nat) (exits : List Nat) : Prop where
  /-- The function opens its frame and tests its script flag. -/
  start : ∀ {r : Nat → Word} {m : Memory} {f vm : Word}, Mapped base code m →
    r 2 = f + word 72 → r 14 = vm → DataAccess p.readable vm 4 →
    DataAccess p.readable (r 27 + 16) 8 →
    (readLE m (r 27 + 16) 8).toNat < (f + word 72).toNat →
    Span p.readable f 120 → Span p.writable f 120 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base, r, m⟩ (fun t => t.regs 5 = readLE t.mem vm 4 ∧
      t.pc = (if t.regs 5 &&& bit = 0 then base + word off else base + word 58) ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 14 = vm ∧
      t.mem = puts m f [(0, 8, r 1), (0, 8, r 1)])
  /-- Without the flag it returns nil. -/
  skip : ∀ {r : Nat → Word} {m : Memory} {f link : Word}, Mapped base code m → r 2 = f →
    r 5 &&& 4 = 0 → readLE m f 8 = link → link &&& ~~~1 = link →
    DataAccess p.readable f 8 → Leaves p f 72 link (· = 0) ⟨base + word off, r, m⟩
  /-- With the flag it keeps the engine in the frame. -/
  keep : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base code m → r 2 = f →
    Span p.readable f 120 → Span p.writable f 120 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word 58, r, m⟩ (fun t => t.pc = base + word 60 ∧ t.regs 2 = f ∧
      t.regs 27 = r 27 ∧ t.regs 14 = r 14 ∧ t.mem = puts m f [(112, 8, r 14)])
  /-- An empty stack is an error. -/
  empty : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base code m → r 2 = f →
    DataAccess p.readable (r 14 + 296) 8 → readLE m (r 14 + 296) 8 = 0 →
    Span p.readable f 120 → Span p.writable f 120 → f.toNat % 8 = 0 →
    Refuses p base [146] 48 ⟨base + word 60, r, m⟩
  /-- The top item goes to the number parser with the limit of five bytes. -/
  peek : ∀ {r : Nat → Word} {m : Memory} {f vm main ptr len cap : Word} {n : Nat},
    Mapped base code m → r 2 = f → r 14 = vm → Span p.readable vm 440 → vm.toNat % 8 = 0 →
    readLE m (vm + 288) 8 = main → readLE m (vm + 296) 8 = word (n + 1) → n + 1 < 2 ^ 31 →
    readLE m (vm + 312) 1 = 0 → Span p.readable (StackPush.slot main n) 24 →
    (StackPush.slot main n).toNat % 8 = 0 → SliceAt m (StackPush.slot main n) ptr len cap →
    readLE m (f + word 112) 8 = vm → Span p.readable f 120 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word 60, r, m⟩ (fun t => t.pc = btcdRV64MakeScriptNumBase ∧
      t.regs 1 = base + word 182 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧
      t.regs 11 = len ∧ t.regs 13 &&& 255 = 0 ∧ t.regs 14 = word 5 ∧ t.mem = m)
  /-- It returns the error of an empty stack. -/
  missing : ∀ {r : Nat → Word} {m : Memory} {f link : Word}, Mapped base code m → r 2 = f →
    readLE m f 8 = link → link &&& ~~~1 = link → Span p.readable f 120 → f.toNat % 8 = 0 →
    Leaves p f 72 link (· ≠ 0) ⟨base + word 146, r, m⟩
  /-- It returns the error of the parser. -/
  bad : ∀ {r : Nat → Word} {m : Memory} {f link : Word}, Mapped base code m → r 2 = f →
    r 11 ≠ 0 → readLE m f 8 = link → link &&& ~~~1 = link → DataAccess p.readable f 8 →
    Leaves p f 72 link (· ≠ 0) ⟨base + word 182, r, m⟩
  /-- A negative number is an error. -/
  negative : ∀ {r : Nat → Word} {m : Memory} {f : Word} {n : Int}, Mapped base code m → r 2 = f →
    r 11 = 0 → r 10 = BitVec.ofInt 64 n → n.natAbs < 2 ^ 39 → n < 0 →
    Span p.readable f 120 → Span p.writable f 120 → f.toNat % 8 = 0 →
    Refuses p base exits 48 ⟨base + word 182, r, m⟩
  /-- It returns nil if the check passes. -/
  accept : ∀ {r : Nat → Word} {m : Memory} {f vm link : Word} {n : Int}
    {i lock version sequence : Nat}, Mapped base code m → r 2 = f → r 11 = 0 →
    r 10 = BitVec.ofInt 64 n → n.natAbs < 2 ^ 39 → 0 ≤ n → readLE m (f + word 112) 8 = vm →
    TimeWords p m vm i lock version sequence → passes lock version sequence n = true →
    readLE m f 8 = link → link &&& ~~~1 = link → Span p.readable f 120 → f.toNat % 8 = 0 →
    Leaves p f 72 link (· = 0) ⟨base + word 182, r, m⟩
  /-- It makes an error if the check fails. -/
  refuse : ∀ {r : Nat → Word} {m : Memory} {f vm : Word} {n : Int}
    {i lock version sequence : Nat}, Mapped base code m → r 2 = f → r 11 = 0 →
    r 10 = BitVec.ofInt 64 n → n.natAbs < 2 ^ 39 → 0 ≤ n → readLE m (f + word 112) 8 = vm →
    TimeWords p m vm i lock version sequence → passes lock version sequence n = false →
    Span p.readable f 120 → Span p.writable f 120 → f.toNat % 8 = 0 →
    Refuses p base exits 48 ⟨base + word 182, r, m⟩
  /-- It returns the errors that it made. -/
  refused : ∀ {e : Nat} {r : Nat → Word} {m : Memory} {f link : Word}, e ∈ exits →
    Mapped base code m → r 2 = f → readLE m f 8 = link → link &&& ~~~1 = link →
    Span p.readable f 120 → f.toNat % 8 = 0 →
    Leaves p f 72 link (· ≠ 0) ⟨base + word e, r, m⟩
  /-- The return points are even. -/
  even : (base + word 182) &&& ~~~1 = base + word 182 ∧
    ∀ e ∈ 146 :: exits, (base + word e) &&& ~~~1 = base + word e

end BtcLean.Impl.ISA.RV64
