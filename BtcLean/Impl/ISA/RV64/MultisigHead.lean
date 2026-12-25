import BtcLean.Impl.ISA.RV64.MultisigWalked
import BtcLean.Impl.ISA.RV64.MultisigWalking

/-!
  # The head of the walk of btcd's RV64 opcodeCheckMultiSig

  The walk goes through the keys. It stops when no signature is left or when
  fewer keys than signatures are left.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The head of the walk after `j` keys and `i` matched signatures. -/
structure Head (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost i j : Nat) (s : State) : Prop where
  /-- Execution is at the head of the walk. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 1570
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The registers of the walk. -/
  walking : Walking sp c.vm src (word code.length) (word cap) keys sigs (word c.keys.length)
    (word c.sigs.length) (word i) (word (c.sigs.length - i)) (word (c.keys.length - j + 1)) s.regs
  /-- The number of used keys, less one. -/
  used : s.regs 13 + 1 = word j
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start keys sigs recs src cap code cost
    (walkWords c keys sigs src cap code.length) s.mem
  /-- The limits of the walk. -/
  limit : i ≤ c.sigs.length ∧ j ≤ c.keys.length

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp keys sigs src : Word}
  {depth cap cost more i j : Nat} {c : Call} {flags : Script.Flags} {start : Memory}
  {recs : List Word} {code : List UInt8} {s : State}

/-- A higher bound on the heap use. -/
theorem Head.raise (h : Head p H I sp depth c flags start keys sigs recs src cap code cost i j s)
    (le : cost ≤ more) : Head p H I sp depth c flags start keys sigs recs src cap code more i j s :=
  { h with memory := h.memory.raise le }

end BtcLean.Impl.ISA.RV64.Multisig
