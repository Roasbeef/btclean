import BtcLean.Impl.ISA.X86.EngineWitnessSigningOutputsRead

/-!
  # The x86-64 output loop continuation

  Checked claims:
  * The next comparison reloads the original vector and incremented index.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {output : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The successful return path after one output increments the saved
cursor and reloads all three working pointers and counts. -/
theorem OutputHeld.resume (held : OutputHeld tx i hash sig method ptr q n s.mem)
    (ready : WireWriter s.mem (SerializerOutputs.bytes held.ctx.effective (n + 1)))
    (pc : s.pc = btcdAMD64TxEncodeBodyBase + 679) (ok : s.regs 0 = 0)
    (caller : s.regs 4 = bodySP ∧ s.regs 5 = bodySP + 112 ∧ s.regs 14 = 0x6000 ∧
      s.fsBase = q.fsBase ∧ s.regs 46 = 0 ∧ s.regs 47 = 0) :
    ∃ t, CheckedTrace (hashAccess held.ctx.space.outputs.grant) s t ∧
      OutputCursor tx i hash sig method ptr q (n + 1) t := by
  obtain ⟨top, base, gor, seg, low, high⟩ := caller
  have img := SigningSerial.bodyEncoder ready.linked
  obtain ⟨_, t, step, loc, sp, bp, g, fs, lo, hi, dx, tab, count, idx, mem⟩ :=
    serializerOutputsBack (p := held.ctx.space.outputs.grant) (f := s.flags) (fs := s.fsBase)
      img.1 img.2.1 (cloneRead (CloneOutput.prior held.ctx.space) (by decide)) top ok
  rw [← pc] at step
  rw [held.index, word] at idx
  refine ⟨t, hashAccess_trace step, mem.symm ▸ held.ctx, held.regular, ?_, ?_, held.active, loc,
    ⟨sp, bp.trans base, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩,
    ⟨dx.trans held.ctx.saved.2.2.1, ?_, count.trans held.slots.2⟩, ?_⟩
  · change WireWriter t.mem (SerializerOutputs.bytes held.ctx.effective (n + 1))
    rw [mem]; exact ready
  · change LoopOutputs t.mem held.ctx.effective.outputs.val.length
    rw [mem]; exact held.slots
  · rw [mem]; exact tab.trans held.slots.1
  rw [idx, word, BitVec.ofNat_add]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
