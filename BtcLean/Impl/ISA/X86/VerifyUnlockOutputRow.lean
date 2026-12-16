import BtcLean.Impl.ISA.X86.VerifyUnlockOutputReturn

/-!
  # A complete SIGHASH_ALL output iteration

    Each row carries four independent scratch choices. Short lengths and
  empty payloads ignore the choices for calls they do not perform. The
  linked helper resumes at the measured caller before the next decision.

  Checked claims:
  * The amount, length and script come from one unmodified output.
  * Their three calls yield the exact next prefix and preserve the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

open Eval.RowWriter

open Core.Legacy (OutputAt)

/-- A finite linked iteration from an output choice through the actual
call, amount, length, payload, checked RET and loop increment. -/
def OutputRow (body : TxBody) (s out : State) (j : Nat) (bytes : List UInt8)
    (scratch : Fin 4 → Memory) : Prop :=
  ∃ x call start amount length last back, body.outputs.val[j]? = some x ∧
    OutputCall s call j body.outputs.val.length ∧ CheckedTrace permissions call start ∧
    RowWrite start amount (coreAMD64OutputWriterBase + 45) bytes (Codec.encode x.value)
      (scratch 0) ∧
    RowLength amount length x.scriptPubKey.code.val.length
      (bytes ++ Codec.encode x.value) (scratch 1) (scratch 2) ∧
    RowPayload length last (bytes ++ Codec.encode x.value ++
      CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length))
      x.scriptPubKey.code.val (scratch 3) ∧
    Returns permissions last (· = back) ∧ back.pc = coreAMD64SignatureHashBase + 2089 ∧
    CheckedTrace permissions back out

/-- For each active record, the three writes extend the SHA receiver
to the next independent prefix. Every scratch selection reaches the
same next iteration or the lock time. -/
theorem OutputPosition.write (h : OutputPosition body i coin hash signature size j s)
    (active : j < body.outputs.val.length) (scratch : Fin 4 → Memory) :
    ∃ out, OutputRow body s out j (outputBytes body i hash signature size j) scratch ∧
      OutputFrame s.mem out.mem ∧ OutputPosition body i coin hash signature size (j + 1) out := by
  let x := body.outputs.val[j]
  let script := x.scriptPubKey.code.val
  let bytes := outputBytes body i hash signature size j
  let amount := bytes ++ Codec.encode x.value
  let head := amount ++ CompactSize.encode (UInt64.ofNat script.length)
  have step : outputBytes body i hash signature size (j + 1) = head ++ script :=
    Core.Legacy.outputs_step _ active
  have fits : (head ++ script).length ≤ 2 ^ 24 := by
    rw [← step]
    exact Spend.SerializerOutputs.bound (i := i) (sig := signature) (method := 1)
      h.live.source.limits size _
  have room : bytes.length + (Codec.encode x.value).length < 2 ^ 64 ∧
      amount.length + 5 < 2 ^ 64 ∧ head.length + script.length < 2 ^ 64 := by
    simp only [head, amount, List.length_append] at fits ⊢
    omega
  obtain ⟨call, start, enter, save, pc, receiver, count, copied, frame, live⟩ := h.save active
  obtain ⟨value, a, atValue, f, one⟩ :=
    live.amount pc receiver count h.live.source copied room.1 (scratch 0)
  obtain ⟨length, b, atSize, g, two⟩ := one.length atValue room.2.1 (scratch 1) (scratch 2)
  obtain ⟨last, c, atEnd, k, three⟩ := two.payload atSize room.2.2 (scratch 3)
  obtain ⟨back, out, ret, link, next, mem, pos⟩ := three.advance atEnd step.symm
  refine ⟨out, ⟨x, call, start, value, length, last, back, List.getElem?_eq_getElem active,
    enter, save, a, b, c, ret, link, next⟩, ?_, pos⟩
  rw [mem]
  exact frame.trans ((f.trans g).trans k).outer

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
