import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireEnter

/-!
  # Both live RV64 input frames at the previous-hash write

  Checked claims:
  * The outpoint receiver spills preserve both earlier callers.
  * All saved fields are outside the suffix used by the SHA service.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The outpoint save uses its own 40-byte frame and the input
writer's outgoing argument slots. Neither older link is touched. -/
theorem PointInvocation.saved (inv : PointInvocation baseMem tx i h sig method ptr n t) :
    let out := outpointSaved t.mem wirePointSP t.regs
    WirePointSlots out (t.regs 14) ∧ WireInputSlots out (t.regs 14) ∧
      readLE out bodySP 8 = readLE t.mem bodySP 8 := by
  have shift : ∀ m : Memory, WireInputSlots m (t.regs 14) ↔
      readLE m (wirePointSP + 40) 8 = btcdRV64TxEncodeBodyBase + 350 ∧
      readLE m (wirePointSP + 128) 8 = writerPtr ∧ readLE m (wirePointSP + 136) 8 = hashPtr ∧
      (readLE m (wirePointSP + 144) 4).truncate 32 = 0 ∧
      readLE m (wirePointSP + 152) 8 = t.regs 14 ∧ readLE m (wirePointSP + 160) 8 = buffer ∧
      readLE m (wirePointSP + 168) 8 = 8 ∧ readLE m (wirePointSP + 176) 8 = 8 := fun _ => Iff.rfl
  have link : ∀ m : Memory, readLE m bodySP 8 = readLE m (wirePointSP + 120) 8 := fun _ => rfl
  intro out
  rw [shift, link out, link t.mem]
  dsimp only [WirePointSlots, out, outpointSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight,
    inv.link, inv.writer.1, inv.writer.2, inv.slice.1, inv.slice.2.2, and_self,
    and_true, true_and]
  exact inv.slots

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
