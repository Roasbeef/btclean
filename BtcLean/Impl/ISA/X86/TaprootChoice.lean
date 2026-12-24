import BtcLean.Impl.ISA.TaprootChosen
import BtcLean.Impl.ISA.X86.GoCalls

/-!
  # One option of the btcd BIP341 signature hash on x86-64

  An option is a closure that takes the options object. The function calls the
  options of its caller in their order.

  Checked claims:
  * The contract names the registers of the call and the new selection.

  The garbage collector is not marking during the call, so the write barrier
  flag is off.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The write barrier flag is an input, and it is off. -/
def Quiet (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4 ∧ readLE start btcdAMD64Barrier 4 = 0

/-- The closure at `c` changes the selection by `f`. It may use `depth` bytes
of stack below its return address and takes at most `price` from the heap. The
stack area is the one of its caller. -/
structure Choice (p : Permissions) (lib : Library) (H : GoHeap) (depth price : Nat)
    (I : Word → Prop) (start : Memory) (c : Word) (f : Picked → Picked) : Prop where
  /-- The closure is an input. -/
  closure : Span p.readable c 8 ∧ Span I c 8
  /-- Its code starts at a canonical address. -/
  canonical : (readLE start c 8).toNat < 2 ^ 47
  /-- A call of the code returns with the new selection. -/
  run : ∀ (a : StackArea) (first : Memory) (os : List (Word × Nat)) (q ret g : Word) (x : Picked)
    (s : State), Calls (readLE start c 8) ret a.sp g s → s.regs 2 = c → s.regs 0 = q →
    8 + depth ≤ a.depth → 16 ≤ a.top → GoFrame p H a g I start s.mem →
    writerAssert.Cached p H s.mem → Chosen p H a I first os q x s.mem →
    (∀ x, H.live first x → H.live s.mem x) → price ≤ H.room s.mem →
    Served p lib (fun t => Runs ret a.sp g t ∧ ∃ os', Chosen p H a I first os' q (f x) t.mem ∧
      GoEffect p writerAssert H a.sp (os ++ GoLocals.parts a [(0, 16)]) price s.mem t.mem) s

end BtcLean.Impl.ISA.X86.Taproot
