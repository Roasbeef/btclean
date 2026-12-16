import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactUpdate

/-!
  # The serializer fields beyond the count frame

  Checked claims:
  * The checked count request retains the real saved body arguments and the marker byte.
  * The copied transaction and release closure remain available in the next iteration.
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
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The body slots exclude the reused SHA call word and retain the
actual BP, outer link, transaction pointer, writer and scratch arguments. -/
def WireSlots (m : Memory) : Prop :=
  readLE m (bodySP + 112) 8 = serializerSP + 152 ∧
  readLE m (bodySP + 120) 8 = btcdAMD64TxEncodeBase + 319 ∧
  readLE m (bodySP + 128) 8 = signingSP + 72 ∧
  readLE m (bodySP + 136) 8 = writerPtr ∧ readLE m (bodySP + 144) 8 = hashPtr ∧
  (readLE m (bodySP + 152) 4).truncate 32 = 0 ∧
  (readLE m (bodySP + 156) 4).truncate 32 = 1 ∧
  readLE m (bodySP + 160) 8 = buffer ∧ readLE m (bodySP + 168) 8 = 8 ∧
  readLE m (bodySP + 176) 8 = 8

/-- The fields available at each ordinary serializer iteration come
from a single retained body entry and its bounded writes. -/
structure WireBody (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (m : Memory) : Prop where
  /-- The same incoming fields and body address remain live. -/
  saved : WireSlots m
  /-- The base serialization path installed the no-witness byte. -/
  flag : readLE m (bodySP + 79) 1 = 0
  /-- The serializer's outer slots and method remain in memory. -/
  slots : SerializerSlots method m
  /-- The actual deferred release is armed. -/
  active : ActiveDefer m
  /-- The original guard applies to either signing script. -/
  size : hash.length = 20
  /-- All four measured grants remain available to subsequent record loads. -/
  space : TxCopy.Buffers permissions tx.body
  /-- The entry transaction was measured at this exact caller. -/
  data : SerializerData tx i hash sig method ptr q.mem
  /-- All intervening writes preserve the working header, arrays and scripts. -/
  frame : HashFrame q.mem m 392

/-- The nil reply, marker branch and pushed count link bring the
earlier saved words and edited transaction into the count helper. -/
theorem InputCountAt.toWire (state : InputCountAt tx.body method q t d)
    (written : VersionWritten method tx.body.version q t)
    (entry : SerializerAt tx i hash sig method ptr x r q)
    (size : hash.length = 20) (space : TxCopy.Buffers permissions tx.body) :
    WireBody tx i hash sig method ptr q d.mem := by
  refine ⟨?_, ?_, state.slots, state.active, size, space, entry.data, state.frame⟩
  · unfold WireSlots
    rw [state.call.mem]
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [DisjointRead.read_store]
    exact written.saved.noWitness.2
  rw [state.call.mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    noWitness, Btcd.RiscV.readByte]
  simp [storeLE]

/-- An upper frame through the spill limit preserves the serializer's
live slots, while the full frame records the effect on the transaction. -/
theorem WireBody.after (ctx : WireBody tx i hash sig method ptr q m)
    (frame : WireFrame m heap n) (low : n ≤ (bodySP + 112).toNat)
    (flag : readLE heap (bodySP + 79) 1 = readLE m (bodySP + 79) 1) :
    WireBody tx i hash sig method ptr q heap := by
  have keep {a : Word} {k : Nat} (lo : (bodySP + 112).toNat ≤ a.toNat)
      (hi : a.toNat + k ≤ hashPtr.toNat) := frame.upper (low.trans lo) hi
  refine ⟨?_, flag.trans ctx.flag, ?_, ?_, ctx.size, ctx.space, ctx.data, ?_⟩
  · unfold WireSlots
    simp (disch := decide) only [keep]
    exact ctx.saved
  · constructor
    case upper =>
      unfold CallbackSlots
      simp (disch := decide) only [keep]
      exact ctx.slots.upper
    all_goals rw [keep (by decide) (by decide)]
    exacts [ctx.slots.saved, ctx.slots.link, ctx.slots.tx, ctx.slots.table, ctx.slots.receiver,
      ctx.slots.protocol, ctx.slots.mode, ctx.slots.tag]
  · unfold ActiveDefer
    simp (disch := decide) only [keep]
    exact ctx.active
  exact fun a k stack area =>
    (frame.driver a k stack area).trans (ctx.frame a k stack area)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
