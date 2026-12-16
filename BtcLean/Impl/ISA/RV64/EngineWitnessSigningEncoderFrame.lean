import BtcLean.Impl.ISA.RV64.EngineWitnessSigningEncoderCall

/-!
  # Preserving the writer and callback through the encoder call

  Checked claims:
  * The measured stack area touches neither heap object.
  * Every initial digest word and all four method table words survive.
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

/-- The callback's entire clobber range fits inside the driver's
private span and original argument slots. -/
theorem EncoderCall.lower (call : EncoderCall method f g) : TableFrame f.mem g.mem := by
  intro a n stack _
  exact call.frame a n (stack.storeField (encoderSP.toNat - 0x7000) 88 (by decide))

/-- All bytes not in the driver and heap ranges remain as they were
when the selected transaction entered the driver. -/
theorem EncoderCall.fromDriver (call : EncoderCall method f g)
    (start : CallbackAt tx i h sig method ptr e f) (state : TableState x e) :
    TableFrame x.mem g.mem := by
  intro a n stack data
  rw [call.lower a n stack data, start.call.mem]
  exact state.frame a n stack data

/-- All four installed words at the actual received table argument
are retained, including the concrete digest's Write method. -/
theorem EncoderCall.writerWords (call : EncoderCall method f g)
    (start : CallbackAt tx i h sig method ptr e f) : WriterWords g.mem (g.regs 11) := by
  have words := start.table
  rw [start.call.args.1] at words
  rw [call.writer.1]
  have keep := call.frame
  unfold Framed at keep
  unfold WriterWords
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [keep]
  exact words

/-- The serializer receives the same eight independent initial words,
empty block, cleared counters and zero variant byte. -/
theorem EncoderCall.initial (call : EncoderCall method f g)
    (start : CallbackAt tx i h sig method ptr e f) : HashInitial g.mem (g.regs 12) := by
  have init := start.initial
  rw [start.call.args.2] at init
  rw [call.writer.2]
  have gap : DisjointRead encoderSP 88 hashPtr 120 :=
    separate (by decide) (by decide) (by decide)
  constructor
  · intro j
    rw [call.frame _ _ (gap.field (4 * j.val) 4 (by omega))]
    exact init.1 j
  intro j lo hi
  exact (call.frame.byte gap hi).trans (init.2 j lo hi)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
