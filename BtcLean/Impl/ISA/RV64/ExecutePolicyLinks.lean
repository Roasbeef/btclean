import BtcLean.Impl.ISA.RV64.ExecutePolicyReturn

/-!
  # The RV64 parser after each encoding check

  Checked claims:
  * A nil first return selects the linked public-key encoding call.
  * A nil second return selects the public-key parser.
  * Both calls use the key header reloaded from the parser's frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {ptr len cap : Word}

/-- After the nil signature error, the parser reloads the original
receiver and key slice and calls the public-key encoding method. -/
theorem policyNext
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (nil : r 10 = 0)
    (engine : readLE m (sp + 136) 8 = vm) (key : readLE m (sp + 88) 8 = ptr)
    (length : readLE m (sp + 96) 8 = len) (capacity : readLE m (sp + 104) 8 = cap)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 222, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckPubKeyEncodingBase ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 238 ∧ t.mem = m ∧
      t.regs 10 = vm ∧ t.regs 11 = ptr ∧ t.regs 12 = len ∧ t.regs 13 = cap) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, engine, key, length, capacity]
  refine ⟨?_, ?_, ?_, ?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

/-- A second nil error leaves the original key slice as the three
arguments of the linked ECDSAPubKeyParses call. -/
theorem policyParse
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (nil : r 10 = 0)
    (key : readLE m (sp + 88) 8 = ptr)
    (length : readLE m (sp + 96) 8 = len) (capacity : readLE m (sp + 104) 8 = cap)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 238, r, m⟩ (fun t =>
      t.pc = btcdRV64ECDSAPubKeyParsesBase ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧ t.mem = m ∧
      t.regs 10 = ptr ∧ t.regs 11 = len ∧ t.regs 12 = cap) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, key, length, capacity]
  refine ⟨?_, ?_, ?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
