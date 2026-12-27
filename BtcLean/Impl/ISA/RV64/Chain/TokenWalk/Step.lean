import BtcLean.Impl.ISA.RV64.Chain.TokenWalk

/-!
  # One call of the reader in a walk over a script

  Checked claims:
  * `TokenStep` states what the caller knows after the call: its registers and
    the rest of its stack are the same, and the walk is at the next token.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open CoreSha (saved)
open CoreSpend (Data)
open Wide

/-- The reader was called with the registers `w` and the memory `heap`. The
walk was at the bytes `rest`. -/
structure TokenStep (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (cur vec stop : Word)
    (sig : List UInt8) (m : Memory) (rest : List UInt8) (w : Nat → Word) (heap : Memory)
    (t : State) : Prop where
  /-- The function has returned. -/
  pc : t.pc = w 1
  /-- The stack pointer. -/
  top : t.regs 2 = w 2
  /-- The saved registers. -/
  kept : Keeps saved t.regs w
  /-- Fixed bytes have their old values. -/
  same : Frozen p heap t.mem
  /-- So has the rest of the stack. -/
  copy : ∀ a k, Part (a, k) S → Apart (w 10, 8) (a, k) → Apart (w 12, 4) (a, k) →
    Apart (w 13, 24) (a, k) → Apart (w 2 - 4208#64, 4208) (a, k) → Copy heap t.mem a a k
  /-- The local vector. -/
  held : ∃ spent next d e, spent ≤ sig.length ∧ HeldVector p H S vec m spent next d e t.mem
  /-- The next token. -/
  next : (t.regs 10 = 0#64 ∧ pushOnlyLastData sig [] = none) ∨ ∃ tk tail,
    tail.length < rest.length ∧ t.regs 10 = 1#64 ∧
    readLE t.mem (w 12) 4 = BitVec.ofNat 64 tk ∧ tk < 256 ∧
      if tk ≤ 0x60 then ∃ next ptr d e, TokenWalk p H S cur vec stop sig m tail next ptr d e t.mem
      else pushOnlyLastData sig [] = none

end BtcLean.Impl.ISA.RV64.Chain
