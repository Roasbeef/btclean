import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TimeWords
import BtcLean.Impl.ISA.X86.GoBoxes
import BtcLean.Impl.ISA.X86.GoPrologue

/-!
  # The shape of btcd's timelock functions on x86-64

  OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY have the same calls. The
  function tests its script flag, hands the top item to MakeScriptNum and
  compares the number with the transaction. Each failure makes an error with
  convT.
-/

namespace BtcLean.Impl.ISA.X86.Timelock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (TimeWords)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame of a timelock function. -/
abbrev layout : Layout := ⟨72, 40⟩

/-- The function has written an error to its frame and calls convT. The call
returns to one of the offsets `exits`. -/
def Refuses (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (base : Word)
    (exits : List Nat) (sp g link : Word) (depth cost : Nat) (first : Memory) (s : State) : Prop :=
  CheckedArrives p s fun u => ∃ e ∈ exits, ∃ (m : Memory) (code ptr len : Word),
    Kept p H layout sp g depth I start first
      [(56, 8, len), (48, 8, ptr), (40, 8, code), (72, 8, link)] cost m ∧
    Enters btcdAMD64ConvTBase (base + word e) sp g m u ∧
    u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 40

/-- The function returns to its caller, and the first result fulfils
`result`. -/
def Leaves (p : Permissions) (sp g link : Word) (result : Word → Prop) (s : State) : Prop :=
  CheckedArrives p s fun u => Runs link (sp + word 80) g u ∧ u.mem = s.mem ∧ result (u.regs 0)

/-- The code at `base` of a timelock function with the script flag `bit`. The
check of the number is `passes`. Without the flag the function continues at the
offset `off`. The errors of the number return to one of the offsets `exits`. -/
structure TimeCode (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (base : Word)
    (bit : Word) (passes : Nat → Nat → Nat → Int → Bool) (off : Nat) (exits : List Nat) :
    Prop where
  /-- The function opens its frame and tests its script flag. -/
  opens : ∀ {sp g link vm flags : Word} {depth : Nat} {first : Memory} {s : State},
    Kept p H layout sp g depth I start first [(72, 8, link)] 0 s.mem →
    Runs base (sp + word 72) g s → s.regs 6 = vm → UserSpan p.readable vm 4 → Span I vm 4 →
    readLE start vm 4 = flags → CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first [(72, 8, link)] 0 u.mem ∧
      Runs (if flags &&& bit = 0 then base + word off else base + word 30) sp g u ∧
      u.regs 6 = vm ∧ u.regs 2 = flags
  /-- Without the flag it returns nil. -/
  skip : ∀ {sp g link : Word} {depth cost : Nat} {first : Memory} {s : State} {l : Fields},
    Kept p H layout sp g depth I start first l cost s.mem → (72, 8, link) ∈ l →
    link.toNat < 2 ^ 47 → Runs (base + word off) sp g s → s.regs 2 &&& 4 = 0 →
    Leaves p sp g link (· = 0) s
  /-- With the flag it keeps the engine in its frame. -/
  keep : ∀ {sp g link vm : Word} {depth cost : Nat} {first : Memory} {s : State},
    Kept p H layout sp g depth I start first [(72, 8, link)] cost s.mem →
    Runs (base + word 30) sp g s → s.regs 6 = vm → CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost u.mem ∧
      Runs (base + word 35) sp g u ∧ u.regs 6 = vm
  /-- An empty stack is an error. -/
  empty : ∀ {sp g link vm : Word} {depth cost : Nat} {first : Memory} {s : State},
    Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem →
    8 ≤ depth → Runs (base + word 35) sp g s → s.regs 6 = vm →
    UserSpan p.readable (vm + 296) 8 → readLE s.mem (vm + 296) 8 = 0 →
    Refuses p H I start base [138] sp g link depth cost first s
  /-- The top item goes to the number parser with the limit of five bytes. -/
  peek : ∀ {sp g link vm main ptr len cap : Word} {n depth cost : Nat} {first : Memory}
    {s : State}, Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost
      s.mem → 8 ≤ depth → Runs (base + word 35) sp g s → s.regs 6 = vm →
    UserSpan p.readable (vm + 288) 32 → readLE s.mem (vm + 288) 8 = main →
    readLE s.mem (vm + 296) 8 = word (n + 1) → n + 1 < 2 ^ 31 →
    UserSpan p.readable (main + word (24 * n)) 24 →
    SliceAt s.mem (main + word (24 * n)) ptr len cap → readLE s.mem (vm + 312) 1 = 0 →
    CheckedArrives p s fun u => Enters btcdAMD64MakeScriptNumBase (base + word 197) sp g s.mem u ∧
      u.regs 0 = ptr ∧ u.regs 3 = len ∧ u.regs 6 = word 5 ∧ (u.regs 7).truncate 8 = 0
  /-- It returns the error of the parser. -/
  bad : ∀ {sp g link : Word} {depth cost : Nat} {first : Memory} {s : State} {l : Fields},
    Kept p H layout sp g depth I start first l cost s.mem → (72, 8, link) ∈ l →
    link.toNat < 2 ^ 47 → Runs (base + word 197) sp g s → s.regs 3 ≠ 0 →
    Leaves p sp g link (· ≠ 0) s
  /-- A negative number is an error. -/
  negative : ∀ {sp g link vm : Word} {depth cost : Nat} {first : Memory} {s : State} {n : Int},
    Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem →
    8 ≤ depth → Runs (base + word 197) sp g s → s.regs 3 = 0 → s.regs 0 = BitVec.ofInt 64 n →
    n.natAbs < 2 ^ 39 → n < 0 → Refuses p H I start base exits sp g link depth cost first s
  /-- It returns nil if the check passes. -/
  accept : ∀ {sp g link vm : Word} {depth cost i lock version sequence : Nat} {first : Memory}
    {s : State} {n : Int},
    Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem →
    link.toNat < 2 ^ 47 → Runs (base + word 197) sp g s → s.regs 3 = 0 →
    s.regs 0 = BitVec.ofInt 64 n → n.natAbs < 2 ^ 39 → 0 ≤ n →
    TimeWords p s.mem vm i lock version sequence → passes lock version sequence n = true →
    Leaves p sp g link (· = 0) s
  /-- It makes an error if the check fails. -/
  refuse : ∀ {sp g link vm : Word} {depth cost i lock version sequence : Nat} {first : Memory}
    {s : State} {n : Int},
    Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem →
    8 ≤ depth → Runs (base + word 197) sp g s → s.regs 3 = 0 →
    s.regs 0 = BitVec.ofInt 64 n → n.natAbs < 2 ^ 39 → 0 ≤ n →
    TimeWords p s.mem vm i lock version sequence → passes lock version sequence n = false →
    Refuses p H I start base exits sp g link depth cost first s
  /-- It returns the errors that it made. -/
  refused : ∀ {e : Nat} {sp g link : Word} {depth cost : Nat} {first : Memory} {s : State}
    {l : Fields}, e ∈ 138 :: exits → Kept p H layout sp g depth I start first l cost s.mem →
    (72, 8, link) ∈ l → link.toNat < 2 ^ 47 → Runs (base + word e) sp g s →
    Leaves p sp g link (· ≠ 0) s
  /-- The return points are canonical. -/
  canonical : (base + word 197).toNat < 2 ^ 47 ∧ ∀ e ∈ 138 :: exits, (base + word e).toNat < 2 ^ 47

end BtcLean.Impl.ISA.X86.Timelock
