import BtcLean.Impl.ISA.RV64.EngineWitnessSigningScratchGrant

/-!
  # The two private serializer calls preserve the caller

  Checked claims:
  * Each service can choose its private stack independently.
  * Both links, all five arguments and the saved method survive the responses.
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

variable {second : Memory}

/-- Both private stacks end at the saved callback link. The fresh
eight-byte buffer accounts for the only other changes. -/
def ScratchFrame (m heap : Memory) : Prop :=
  ∀ x n, DisjointRead 0x7000 (serializerSP.toNat - 0x7000) x n →
    DisjointRead buffer 8 x n → readLE heap x n = readLE m x n

/-- A failed receive and the new allocation preserve every read
outside both regions, even with unrelated private stack contents. -/
theorem ScratchGrant.frame (answer : Received scratch k e) (call : ScratchCall e a)
    (grant : ScratchGrant second a b) : ScratchFrame k.mem b.mem := by
  intro x n low clear
  rw [grant.mem]
  have first := answer.frame x n low
  have next := serializerPrivate_frame (m := a.mem) (scratch := second) x n low
  exact (LegacyBuffer.clear_frame (serializerPrivate second a.mem) buffer 8 x n clear).trans
    (next.trans (by rw [call.mem, first]))

/-- Every byte in the caller interval between the two effects is stable. -/
theorem ScratchFrame.read (held : ScratchFrame m heap) {x : Word} {n : Nat}
    (lo : serializerSP.toNat ≤ x.toNat) (hi : x.toNat + n ≤ buffer.toNat) :
    readLE heap x n = readLE m x n := by
  have first : (0x7000 : Word).toNat + (serializerSP.toNat - 0x7000) ≤ serializerSP.toNat :=
    by decide
  have last := buffer.isLt
  exact held x n (separate (by decide) (by omega) (.inl (first.trans lo)))
    (separate (by decide) (by omega) (.inr hi))

/-- The actual saved arguments, links and method are still in the
encoder frame after both replies. -/
theorem ScratchFrame.slots (held : ScratchFrame m heap) (prior : SerializerSlots method m) :
    SerializerSlots method heap := by
  constructor
  all_goals rw [held.read (by decide) (by decide)]
  exacts [prior.link, prior.outer, prior.tx, prior.table, prior.receiver, prior.protocol,
    prior.mode, prior.tag]

/-- The runtime stack and the fresh allocation are outside the
installed text and runtime metadata. -/
theorem ScratchFrame.kept (held : ScratchFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine held x n (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ buffer.toNat := by decide
  have size : buffer.toNat + 8 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
