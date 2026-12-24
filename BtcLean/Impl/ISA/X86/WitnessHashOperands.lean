import BtcLean.Impl.ISA.X86.WitnessHashFrame
import BtcLean.Impl.ISA.Core.Bip143.Operands
import BtcLean.Impl.ISA.Core.Bip143.OutputRow
import BtcLean.Impl.ISA.Core.Bip143.Cached
import BtcLean.Impl.ISA.Core.Bip143.Blank

/-!
  # The caller's objects in an x86-64 SignatureHash call

  The object layout is shared with RV64. Here every caller range has
  canonical user addresses and lies outside the x86-64 stack block.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

export Core.Bip143 (put32 argument_add argument_word argument_words put32_words put32_copy
  put32_zero put32_changes fetch Slots hashes hash_changes hash_block blank
  blank_spec fetch_changes fetch_copy)

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The caller's transaction, script and amount in an x86-64 call. -/
abbrev Operands (p : Permissions) (sp : Word) :=
  Core.Bip143.Operands (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp

/-- One output record in an x86-64 call. -/
abbrev OutputRow (p : Permissions) (sp : Word) :=
  Core.Bip143.OutputRow (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp

/-- The prepared transaction hashes in an x86-64 call. -/
abbrev Cached (p : Permissions) (sp : Word) :=
  Core.Bip143.Cached (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
