import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # The code of a numeric opcode on x86-64

  Each numeric opcode of btcd pops one, two or three numbers with PopInt and
  pushes a function of them with PushInt. This module states what the code
  between these calls has to do. The opcodes differ only there.

  Checked claims:
  * The known words of the frame grow by one slot for every number, and the
    slots lie above the argument slots of the next call.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame of an opcode with `n` numbers. The Go prologue has five argument
registers to save. -/
abbrev layout (n : Nat) : Layout := ⟨24 + 8 * n, 40⟩

/-- The slots of the numbers. The first number is in the slot at `8 * n`, and
the others lie below it. -/
def slots : Nat → List Int → Fields
  | _, [] => []
  | n, v :: rest => (8 * n, 8, BitVec.ofInt 64 v) :: slots (n - 1) rest

/-- The known words of the frame after some pops: the numbers, the address of
the stack and the return address. -/
abbrev words (n : Nat) (link stk : Word) (got : List Int) : Fields :=
  slots n got ++ [(8 + 8 * n, 8, stk), (24 + 8 * n, 8, link)]

/-- The code at `base` of an opcode that pops `n` numbers and pushes `value` of
them. The pushes return to one of the offsets `exits`. -/
structure Code (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (base : Word)
    (n : Nat) (value : List Int → Int) (exits : List Nat) : Prop where
  /-- The function opens its frame and asks for the first number. -/
  opens : ∀ {sp g link vm : Word} {depth : Nat} {first : Memory} {s : State},
    Kept p H (layout n) sp g depth I start first [(24 + 8 * n, 8, link)] 0 s.mem → 8 ≤ depth →
    Runs base (sp + word (24 + 8 * n)) g s → s.regs 6 = vm → UserSpan p.readable vm 1 →
    CheckedArrives p s fun u => ∃ m,
      Kept p H (layout n) sp g depth I start first (words n link (vm + 288) []) 0 m ∧
      Enters btcdAMD64StackPopIntBase (base + word 37) sp g m u ∧ u.regs 0 = vm + 288
  /-- It keeps a number and asks for the next one. -/
  more : ∀ {sp g link stk : Word} {depth cost : Nat} {first : Memory} {s : State} {got : List Int}
      {v : Int}, got.length + 1 < n →
    Kept p H (layout n) sp g depth I start first (words n link stk got) cost s.mem → 8 ≤ depth →
    Runs (base + word (37 + 20 * got.length)) sp g s → s.regs 3 = 0 →
    s.regs 0 = BitVec.ofInt 64 v →
    CheckedArrives p s fun u => ∃ m,
      Kept p H (layout n) sp g depth I start first (words n link stk (got ++ [v])) cost m ∧
      Enters btcdAMD64StackPopIntBase (base + word (37 + 20 * (got.length + 1))) sp g m u ∧
      u.regs 0 = stk
  /-- An error of a pop is the error of the opcode. -/
  fail : ∀ {sp g link : Word} {depth cost k : Nat} {first : Memory} {s : State} {l : Fields},
    k < n →
    Kept p H (layout n) sp g depth I start first l cost s.mem → (24 + 8 * n, 8, link) ∈ l →
    link.toNat < 2 ^ 47 → Runs (base + word (37 + 20 * k)) sp g s → s.regs 3 ≠ 0 →
    CheckedArrives p s fun u => Runs link (sp + word (32 + 8 * n)) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 3
  /-- It pushes the result. -/
  push : ∀ {sp g link stk : Word} {depth cost : Nat} {first : Memory} {s : State} {got : List Int}
      {last : Int}, got.length + 1 = n →
    Kept p H (layout n) sp g depth I start first (words n link stk got) cost s.mem → 8 ≤ depth →
    (∀ i ∈ got ++ [last], i.natAbs < 2 ^ 31) →
    Runs (base + word (37 + 20 * got.length)) sp g s → s.regs 3 = 0 →
    s.regs 0 = BitVec.ofInt 64 last →
    CheckedArrives p s fun u => ∃ e ∈ exits, ∃ m,
      Kept p H (layout n) sp g depth I start first (words n link stk got) cost m ∧
      Enters btcdAMD64PushIntBase (base + word e) sp g m u ∧ u.regs 0 = stk ∧
      u.regs 3 = BitVec.ofInt 64 (value (got ++ [last]))
  /-- It returns nil. -/
  done : ∀ {sp g link : Word} {depth cost e : Nat} {first : Memory} {s : State} {l : Fields},
    e ∈ exits → Kept p H (layout n) sp g depth I start first l cost s.mem →
    (24 + 8 * n, 8, link) ∈ l → link.toNat < 2 ^ 47 → Runs (base + word e) sp g s →
    CheckedArrives p s fun u => Runs link (sp + word (32 + 8 * n)) g u ∧ u.mem = s.mem ∧
      u.regs 0 = 0
  /-- The return points are canonical. -/
  canonical : (∀ k < n, (base + word (37 + 20 * k)).toNat < 2 ^ 47) ∧
    ∀ e ∈ exits, (base + word e).toNat < 2 ^ 47
  /-- The result fits a 64-bit word. -/
  small : ∀ got : List Int, got.length = n → (∀ i ∈ got, i.natAbs < 2 ^ 31) →
    (value got).natAbs < 2 ^ 63

/-- A slot of the numbers. -/
theorem slots_mem {n : Nat} {got : List Int} (few : got.length < n) :
    ∀ q ∈ slots n got, q.2.1 = 8 ∧ q.1 ≤ 8 * n ∧ 8 * (n - got.length) + 8 ≤ q.1 := by
  induction got generalizing n with
  | nil => nofun
  | cons v rest ih =>
    intro q mem
    rw [List.length_cons] at few
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨rfl, le_rfl, by dsimp only [List.length_cons]; omega⟩
    have := ih (by omega) q mem
    rw [List.length_cons]
    omega

/-- A callee may use the argument slots at the bottom of the frame. -/
theorem words_avoid {n k : Nat} {link stk : Word} {got : List Int} (few : got.length < n)
    (fits : k ≤ 8 * (n - got.length) + 8) :
    Avoid (words n link stk got) [(0, k)] (layout n).top := by
  have some' : 1 ≤ n := by omega
  intro q mem
  have at_ : q.2.1 = 8 ∧ q.1 ≤ 24 + 8 * n ∧ k ≤ q.1 := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨width, high, low⟩ := slots_mem few q mem
      exact ⟨width, by omega, by omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;> omega
  refine ⟨by dsimp only [Layout.top]; omega, fun r one => ?_⟩
  obtain rfl := List.mem_singleton.mp one
  dsimp only [Layout.top]
  omega

end BtcLean.Impl.ISA.X86.Numeric
