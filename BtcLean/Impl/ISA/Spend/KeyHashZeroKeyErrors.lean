import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyObserved

/-!
  # The exact btcd error for an empty key

  The two Go interfaces use different registers, and the descriptions
  can have different linked addresses. The caller reads the same error
  code and message length on each target.

  Checked claims:
  * The two boxes describe the first failing check in execution order.
  * Their error numbers agree even when the constructor rejects first.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer TokenizerImages
open RV64.EngineWitness (window)

set_option autoImplicit false
set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature : Token} {op : UInt8}
  {flags : Flags}

variable {rv : Btcd.RiscV.State} {x : X86.State} {ok : Bool}

/-- Both callers receive the error for the unexpected witness, the
mismatched hash, the selected DER fault or the false stack top, with
the exact code, description address and length for each binary. -/
theorem GoZeroKeyObserved.errors
    (run : GoZeroKeyObserved flags tx i input coin hash signature op ok rv x) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      ErrorAt rv.mem (rv.regs 12) 63 0x5aa906 40 ∧ ErrorAt x.mem (x.regs 1) 63 0xad21c8 40
    else if Hash160.hash160 [] = hash then
      match zeroKeyFault flags signature with
      | none =>
        ErrorAt rv.mem (rv.regs 11) 10 0x5ae763 44 ∧ ErrorAt x.mem (x.regs 3) 10 0xad607b 44
      | some fault =>
        ErrorAt rv.mem (rv.regs 11) (word fault.code) fault.message.1 fault.message.2.2 ∧
        ErrorAt x.mem (x.regs 3) (word fault.code) fault.message.2.1 fault.message.2.2
    else
      ErrorAt rv.mem (rv.regs 11) 21 (window 6) 21 ∧ ErrorAt x.mem (x.regs 3) 21 (window 6) 21 := by
  have path := run.engines
  unfold GoZeroKeyAt at path
  dsimp only at path
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at path ⊢
    obtain ⟨_, _, _, _, _, r, g, _⟩ := path
    exact ⟨r, g⟩
  rw [ite_eq_right early] at path ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, g⟩ := path
  have er := r.fields
  have ex := g.fields
  by_cases same : Hash160.hash160 [] = hash
  · rw [ite_eq_left same] at er ex ⊢
    cases h : zeroKeyFault flags signature <;> rw [h] at er ex <;> exact ⟨er, ex⟩
  rw [ite_eq_right same] at er ex ⊢
  exact ⟨er, ex⟩

/-- The error code and description length read from the selected
return objects agree across the two architectures. -/
theorem GoZeroKeyObserved.sameError
    (run : GoZeroKeyObserved flags tx i input coin hash signature op ok rv x) :
    let early := flags.witness = true ∧ tx.inputWitness i ≠ []
    let r := if early then rv.regs 12 else rv.regs 11
    let g := if early then x.regs 1 else x.regs 3
    readLE rv.mem r 8 = readLE x.mem g 8 ∧
      readLE rv.mem (r + 16) 8 = readLE x.mem (g + 16) 8 := by
  have errors := run.errors
  dsimp only
  split_ifs at errors ⊢ <;> try split at errors
  all_goals exact ⟨errors.1.1.trans errors.2.1.symm, errors.1.2.2.trans errors.2.2.2.symm⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
