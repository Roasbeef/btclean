import BtcLean.Impl.ISA.RV64.ExecuteParserSaved

/-!
  # The RV64 hash-type read and linked encoding call

  Checked claims:
  * The parser reads the byte at the last offset and spills its zero
    extension as a 32-bit word.
  * With bit 11 clear, the checked call passes the signature with just
    that byte removed, leaving its capacity unchanged.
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

/-- The linked instructions read the signature's final byte. The
clear bit 11 selects the legacy branch to the encoding checker. -/
theorem encodingLinkWith {bits : Word} {method : UInt8}
    (mapped :
    Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (safe : DisjointRead sp 144
      btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp)
    (access : DataAccess p.readable (r 13 + r 5) 1)
    (last : readLE m (r 13 + r 5) 1 = method.toBitVec.zeroExtend 64)
    (engine : DataAccess p.readable (r 16) 4)
    (flags : readLE m (r 16) 4 = bits)
    (clear : bits &&& 2048 = 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 78, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckSignatureEncodingBase ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 222 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 16 ∧ t.regs 11 = r 13 ∧
      t.regs 12 = r 5 ∧ t.regs 13 = r 15 ∧
      t.mem = storeLE 4 m (sp + 44) (method.toBitVec.zeroExtend 64)) := by
  rv_block mapped
  simp only [last, stack, flags]
  refine ⟨access, engine, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 4 (method.toBitVec.zeroExtend 64)
    (safe.storeField 44 4 (by decide))
  rv_block saved
  rw [ite_eq_left (by rw [beq_iff_eq]; exact clear)]
  rv_block saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The all-clear flag word takes the same branch after reading the last byte. -/
theorem encodingLink {method : UInt8} (mapped :
    Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (safe : DisjointRead sp 144
      btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp)
    (access : DataAccess p.readable (r 13 + r 5) 1)
    (last : readLE m (r 13 + r 5) 1 = method.toBitVec.zeroExtend 64)
    (engine : DataAccess p.readable (r 16) 4)
    (flags : readLE m (r 16) 4 = 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 78, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckSignatureEncodingBase ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 222 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 16 ∧ t.regs 11 = r 13 ∧
      t.regs 12 = r 5 ∧ t.regs 13 = r 15 ∧
      t.mem = storeLE 4 m (sp + 44) (method.toBitVec.zeroExtend 64)) :=
  encodingLinkWith mapped ex safe write aligned stack access last engine flags rfl

end BtcLean.Impl.ISA.RV64.Execute
