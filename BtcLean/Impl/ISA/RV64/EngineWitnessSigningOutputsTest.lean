import BtcLean.Impl.ISA.RV64.EngineWitnessSigningOutputsStart

/-!
  # Branching on the RV64 output count

  Checked claims:
  * The signed test skips all slot reads when the effective vector ends.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior : List UInt8} {n : Nat}

/-- The live index is signed-smaller than the measured count exactly
on active iterations. The branch leaves the whole state except PC intact. -/
theorem OutputCursor.test (cursor : OutputCursor baseMem tx i h sig method ptr n t)
    (le : n ≤ outputCount tx.body i method) :
    ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
      u.pc = btcdRV64TxEncodeBodyBase +
        (if n < outputCount tx.body i method then 434 else 476) ∧
      u.regs = t.regs ∧ u.mem = t.mem := by
  have img := SigningSerial.bodyMethod cursor.ready.linked
  obtain ⟨u, run, loc, regs, mem⟩ := serializerOutputsTest
    (p := cursor.ctx.space.outputs.grant) (r := t.regs) img.1 img.2.1
  rw [← cursor.pc] at run
  refine ⟨u, run, ?_, regs, mem⟩
  rw [loc, cursor.index, cursor.count]
  rcases le.eq_or_lt with eq | lt
  · rw [eq, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  have bound : outputCount tx.body i method ≤ 2 ^ 17 :=
    cursor.ctx.outputLength.1.ge.trans cursor.ctx.outputLength.2
  rw [ite_eq_left (cloneBounds bound lt).1, ite_eq_left lt]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
