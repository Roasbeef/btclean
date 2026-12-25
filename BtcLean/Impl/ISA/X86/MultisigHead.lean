import BtcLean.Impl.ISA.X86.MultisigWalked
import BtcLean.Impl.ISA.X86.MultisigWalking

/-!
  # The head of the walk in btcd's opcodeCheckMultiSig on x86-64

  The walk goes through the keys. It stops when no signature is left or when
  fewer keys than signatures are left.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The head of the walk after `j` keys and `i` matched signatures. -/
structure Head (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost i j : Nat)
    (s : State) : Prop where
  /-- Execution is at the head of the walk. -/
  run : Runs (here + 2252) sp c.thread s
  /-- The registers. -/
  regs : Walking c t i j s.regs
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start first t cost (walkWords c t) s.mem
  /-- The limits of the walk. -/
  limit : i ≤ c.sigs.length ∧ j ≤ c.keys.length

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp : Word} {depth cost more i j : Nat}
  {c : Call} {flags : Script.Flags} {start first : Memory} {t : Taken} {s : State}

/-- A higher bound on the heap use. -/
theorem Head.weaken (h : Head p H I sp depth c flags start first t cost i j s)
    (le : cost ≤ more) : Head p H I sp depth c flags start first t more i j s :=
  { h with memory := h.memory.weaken le }

end BtcLean.Impl.ISA.X86.Multisig
