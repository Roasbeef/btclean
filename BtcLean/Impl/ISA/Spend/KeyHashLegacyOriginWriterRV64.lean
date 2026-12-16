import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginCopyRV64
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerUpper

/-!
  # The RV64 writer continuation during ordinary signing

  Checked claims:
  * The protected verifier and its original caller fields survive all transaction edits and the
    selected driver invocation.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {method : UInt8} {verdict : Bool}

/-- The protected verifier and its original caller fields survive all
transaction edits and the selected driver invocation. -/
theorem RVWriterThrough.linked
    {P Q : Word → State → State → State → Prop}
    (path : RVWriterThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j u w b x : State},
      RVSignerOrigin tx i input hash signature key method verdict j u →
      Core.Heap.Preserved live old 296 u.mem x.mem → SigningUpper u.mem x.mem →
      P (u.regs 10) w b x → Q (u.regs 10) w b x) :
    RVWriterThrough tx i input hash signature key method verdict Q := by
  unfold RVWriterThrough RVBufferThrough RVInputSliceThrough RVSequencesThrough
    RVBlankedThrough RVModeThrough RVScriptsThrough at path ⊢
  apply RVOutputThrough.linked path unlock
  rintro j u v t c y origin cut exit entry
    ⟨p, z, a, d, r, copy, start, cursor, loop, full, step, pc, regs, mem, m, mode, choice,
      active, p1, x1, b1, blanks, done, work, next, p2, x2, b2, series, fin, edited, target,
      w, walk, ready, reads, k, req, replies⟩
  refine ⟨p, z, a, d, r, copy, start, cursor, loop, full, step, pc, regs, mem, m, mode,
    choice, active, p1, x1, b1, blanks, done, work, next, p2, x2, b2, series, fin, edited,
    target, w, walk, ready, reads, k, req, ?_⟩
  intro scratch
  obtain ⟨b, grant, held, prior, x, writer, rest⟩ := replies scratch
  have saved := (SigningReady.kept entry copy exit cut ready).trans writer.held.kept
  exact ⟨b, grant, held, prior, x, writer,
    more origin saved (writer.upper cut exit entry copy ready) rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
