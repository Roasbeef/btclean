import BtcLean.Impl.ISA.X86.InterpreterBody
import BtcLean.Impl.ISA.X86.InterpreterReached

/-!
  # What the code that copies one element does on x86-64

  The compiler put the copy constructor of a vector in line at each use. The
  code asks for a block, writes the start and the end of the block to the new
  header, and copies the contents. A single byte is copied without a call.
  These definitions say what each part of that code does. They hold for all
  uses, with other registers and other addresses.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The code asks for a block with room for `n` bytes. Nothing is asked for an
empty element, and RCX is zero instead of the block. One handler uses another
register `reg`. -/
def Requested (fs sp : Word) (g : Nat → Word) (hold got n : Nat) (m : Memory) (t : State)
    (reg : Nat := 1) : Prop :=
  if n = 0 then Reached fs sp g hold m t ∧ t.regs reg = 0
  else Calling sp fs g m (HeapService.new).base (evalEntry + BitVec.ofNat 64 got) t ∧
    t.regs 7 = word n

/-- After the request the address of the block goes from RAX to RCX or to the
other register. -/
def GotCode (p : Permissions) (got hold : Nat) (reg : Nat := 1) : Prop :=
  ∀ ⦃m : Memory⦄ ⦃fs sp : Word⦄ ⦃r g : Nat → Word⦄ ⦃f : Flags⦄, Linked p m → r 4 = sp →
    (∀ j ∈ calleeSaved, r j = g j) →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 got, r, f, m, fs⟩ (fun t =>
      Reached fs sp g hold m t ∧ t.regs reg = r 0)

/-- The code with the block at `b` in the register. It writes the new header at `D`
and starts to copy the `n` bytes at `a`, which it finds through the header at
`src`. The registers are then those of `g'`, and `cx` says what else holds.
The word `w` is in the spill slot. -/
def HoldCode (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (src a D w : Word)
    (n : Nat) (g : Nat → Word) (hold back done : Nat) (g' : Word → Nat → Word)
    (cx : Word → State → Prop) (reg : Nat := 1) : Prop :=
  ∀ ⦃m : Memory⦄ ⦃b : Word⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄, Body p m sp vec out count cap →
    r 4 = sp → (∀ j ∈ calleeSaved, r j = g j) → r reg = b → readLE m (sp + 56#64) 8 = w →
    readLE m src 8 = a → readLE m (src + 8#64) 8 = a + word n →
    (n ≠ 0 → UserSpan p.readable a 1) → (n ≠ 0 → UserSpan p.writable b 1) →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 hold, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(D, 24)] m heap ∧ readLE heap D 8 = b ∧ readLE heap (D + 16#64) 8 = b + word n ∧
      if n ≤ 1 then Reached fs sp (g' b) done
        (if n = 0 then heap else storeLE 1 heap b (readLE heap a 1)) t ∧ cx b t
      else Calling sp fs (g' b) heap (HeapService.move).base (evalEntry + BitVec.ofNat 64 back) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n)

/-- After the copy the address of the block goes from RAX to RCX again. -/
def BackCode (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g' : Word → Nat → Word)
    (back done : Nat) (cx : Word → State → Prop) : Prop :=
  ∀ ⦃m : Memory⦄ ⦃b : Word⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄, Body p m sp vec out count cap →
    r 4 = sp → (∀ j ∈ calleeSaved, r j = g' b j) → r 0 = b →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 back, r, f, m, fs⟩ (fun t =>
      Reached fs sp (g' b) done m t ∧ cx b t)

end BtcLean.Impl.ISA.X86.Interpreter
