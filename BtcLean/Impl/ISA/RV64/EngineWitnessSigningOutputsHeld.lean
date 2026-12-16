import BtcLean.Impl.ISA.RV64.EngineWitnessSigningOutputsTest

/-!
  # The active output in the RV64 caller

  Checked claims:
  * The table cursor, length and row index occupy the same words as the input loop.
  * The entire working body and those words survive lower calls.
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

/-- The count and two saved cursors remain live during the output call. -/
structure OutputHeld (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (m : Memory) : Prop where
  /-- All caller data and edited outputs remain available. -/
  ctx : WireBody baseMem tx i h sig method ptr m
  /-- The original cursor points to a real output. -/
  active : n < ctx.effective.outputs.val.length
  /-- The lowest local holds the index before the call. -/
  index : readLE m (bodySP + 80) 8 = word n
  /-- The next word holds the effective count. -/
  count : readLE m (bodySP + 88) 8 = word (outputCount tx.body i method)
  /-- The saved slot pointer is relative to the actual vector header. -/
  address : readLE m (bodySP + 104) 8 = readLE m (signingSP + 104) 8 + word (8 * n)

/-- Each nested call may change the outgoing argument area beneath the
three words, provided it preserves the actual caller link and edited data. -/
theorem OutputHeld.after (held : OutputHeld baseMem tx i h sig method ptr n m)
    (keep : Core.Heap.Preserved live old 296 m heap)
    (above : WireAbove m heap (bodySP + 80).toNat)
    (saved : readLE heap bodySP 8 = readLE m bodySP 8)
    (data : SerializerData tx.body i method ptr
      (LegacyInputs.keyHashScript h sig held.ctx.size) heap) :
    OutputHeld baseMem tx i h sig method ptr n heap := by
  have upper : WireAbove m heap serializerSP.toNat := by
    intro a k lo hi
    exact above ((by decide : (bodySP + 80).toNat ≤ serializerSP.toNat).trans lo) hi
  have ctx := held.ctx.restore keep upper saved (above (by decide) (by decide)) data
  refine ⟨ctx, ?_, ?_, ?_, ?_⟩
  · exact held.active
  all_goals simp (disch := decide) only [above.read]
  exacts [held.index, held.count, held.address]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
