import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireCountLinks

/-!
  # The three RV64 count return sites

  Checked claims:
  * The selected epilogue restores the prior link and nil error.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

private theorem countReturn (n : Nat) (link : Word) {r : Nat → Word}
    (mapped : BtcLean.Impl.Btcd.RiscV.Text.Mapped
      btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess permissions btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (read : DataAccess permissions.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives permissions ⟨wireCountLink n, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 40 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  unfold wireCountLink
  split
  · exact compactReturn (word n) link mapped ex read saved even
  exact compactWideReturn link mapped ex read saved even

/-- Each modeled writer response gives a checked callee return with
the measured count appended and the original caller link intact. -/
theorem WireCountSend.finish (sent : WireCountSend sp link n s t)
    (entry : WireCountEntry sp link n s) (ready : WireWriter t.mem prior)
    (reply : ShaWriteGrant scratch (wireCountLink n) prior payload t u) :
    ∃ v, CompactExit sp link u v ∧ WireWriter v.mem (prior ++ payload) ∧
      CompactLinks sp link s.mem v.mem := by
  have links := sent.after entry reply
  have full := ready.afterWrite reply sent.caller.1 sent.args.1
    (by have := entry.room.1; omega) (by have := entry.room.2.1; omega)
  have code := SigningSerial.compact full.linked
  have stack := reply.caller.1.trans sent.caller.1
  have thread := reply.caller.2.trans sent.caller.2
  have hi := entry.room.2.1.trans (by decide : serializerSP.toNat ≤ 0x9000)
  obtain ⟨v, run, pc, top, g, tag, obj, mem⟩ :=
    countReturn n link (r := u.regs) code.1 code.2.1
      (by rw [stack]; exact ⟨entry.room.2.2, readable (by omega)⟩)
      (by rw [stack]; exact links.1) entry.linkWord.2
  rw [← reply.pc] at run
  rw [stack] at top
  exact ⟨v, ⟨run, pc, ⟨top, g.trans thread⟩, ⟨tag.trans reply.result.2.1,
    obj.trans reply.result.2.2⟩, mem⟩, mem.symm ▸ full, mem.symm ▸ links⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
