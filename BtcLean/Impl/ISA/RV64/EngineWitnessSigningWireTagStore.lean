import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagPrologue

/-!
  # The RV64 binary writer across the method stores

  Checked claims:
  * The four method bytes leave the saved links, writer record and SHA stream unchanged.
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

/-- Only the four newly allocated bytes change. All active caller
and receiver fields precede the allocation. -/
theorem FastLive.tagged (live : FastLive baseMem method prior m) (frame : Framed m heap tagPtr 4) :
    FastLive baseMem method prior heap := by
  have read {a : Word} {k : Nat} (hi : a.toNat + k ≤ tagPtr.toNat) :
      readLE heap a k = readLE m a k :=
    frame _ _ (separate (by decide) (hi.trans (by decide)) (.inr hi))
  have held := live.held
  refine ⟨⟨held.ready.tagged frame, held.support.after (tagKept frame) ?_, ?_, held.fresh,
    (read (by decide)).trans held.count, (read (by decide)).trans held.ptr⟩,
    (read (by decide)).trans live.link⟩
  · intro a k _ hi
    exact read (hi.trans (by decide))
  unfold TagSlots
  simp (disch := decide) only [read]
  exact held.slots

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
