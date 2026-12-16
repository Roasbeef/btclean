import BtcLean.Impl.ISA.X86.VerifyUnlockOutputFields

/-!
  # The raw script bytes of a Core output

    Empty scripts take the direct jump without submitting a zero-length
  Write. All other scripts use their own external storage and return to
  the same local guard.

  Checked claims:
  * The script lies above both the nested scratch area and the SHA receiver.
  * The linked branch adds exactly its payload to the previous signing bytes.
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

/-- The script is readable and entirely separate from the live SHA
receiver, scratch area and nested link. -/
theorem RowLive.payloadAccess (h : RowLive body i coin j bytes s) :
    let n := (word (body.outputs.val[j]'h.active).scriptPubKey.code.val.length).toNat
    let ptr := rowScript body j
    UserSpan permissions.readable ptr n ∧ DisjointRead writerContext 104 ptr n ∧
      DisjointRead (scratchAt rowLink) 4104 ptr n := by
  intro n ptr
  have low : 0x3000000 ≤ ptr.toNat :=
    (Core.Legacy.outputBounds h.source.limits h.active).1
  have high : ptr.toNat + n ≤ 0x3500000 := by
    exact le_trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
      (Core.Legacy.outputBounds h.source.limits h.active).2.1
  refine ⟨readable (by omega), separate (by decide) (by omega) (.inl ?_),
    separate (by decide) (by omega) (.inl ?_)⟩
  · exact le_trans (by decide) low
  exact le_trans (by decide) low

/-- A zero length skips the payload. Otherwise the recorded Write has
its own scratch reply and returns to the linked jump back to the guard. -/
def RowPayload (s out : State) (bytes data : List UInt8) (scratch : Memory) : Prop :=
  if data.length = 0 then CheckedTrace permissions s out
  else ∃ mid, RowWrite s mid (coreAMD64OutputWriterBase + 122) bytes data scratch ∧
    CheckedTrace permissions mid out

/-- The reached payload branch adds every script byte in its original
order. The empty case performs no SHA call. -/
theorem RowLive.payload (h : RowLive body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 66)
    (fits : bytes.length + (body.outputs.val[j]'h.active).scriptPubKey.code.val.length < 2 ^ 64)
    (scratch : Memory) :
    let script := (body.outputs.val[j]'h.active).scriptPubKey.code.val
    ∃ out, RowPayload s out bytes script scratch ∧ out.pc = coreAMD64OutputWriterBase + 78 ∧
      RowFrame s.mem out.mem ∧ RowLive body i coin j (bytes ++ script) out := by
  intro script
  obtain ⟨code, ex⟩ := h.source.images.1
  obtain ⟨size, ptr, bound, _⟩ := h.script
  have read : UserSpan permissions.readable (s.regs 3) 8 := by
    rw [h.args.1]
    exact (rowReadable (h.active.trans_le h.source.limits.outputs)).field 8 8 (by decide)
  obtain ⟨_, call, path, step⟩ := Eval.RowWriter.payload (f := s.flags) (fs := s.fsBase)
    code ex h.kept.1 size bound h.readSize read (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  by_cases empty : script.length = 0
  · rw [ite_eq_left empty] at step
    obtain ⟨site, mem, fs, top, count, ctx, flag, tx, bx, bp⟩ := step
    obtain ⟨_, total, obj, off, txPtr, tls, df⟩ := h.kept
    refine ⟨call, by rw [RowPayload, ite_eq_left empty]; exact path, site,
      by rw [mem]; exact fun _ _ _ _ => rfl, ?_⟩
    rw [List.length_eq_zero_iff.mp empty, List.append_nil]
    exact ⟨h.active, mem.symm ▸ h.source, mem.symm ▸ h.saved,
      ⟨bx.trans h.args.1, bp.trans h.args.2⟩, ⟨top, count.trans total, ctx.trans obj,
      by rw [flag, off], tx.trans txPtr, fs.trans tls, path.direction.trans df⟩,
      mem.symm ▸ h.data⟩
  rw [ite_eq_right empty, ptr] at step
  have src := h.source.after (h.push step).1.outer
  have actual : ShaReply.argument call.mem (rowScript body j) (word script.length) = script :=
    Core.Legacy.outputPayload (src.fields.2.output j h.active).2
  obtain ⟨span, high, low⟩ := h.payloadAccess
  obtain ⟨mid, write, ret, frame, live⟩ :=
    h.write path step (by decide) span high low actual fits scratch
  obtain ⟨mapped, exec⟩ := live.source.images.1
  have jump := Eval.RowWriter.resume (r := mid.regs) (fs := mid.fsBase) (f := mid.flags)
    mapped exec
  rw [← ret] at jump
  refine ⟨{ mid with pc := coreAMD64OutputWriterBase + 78 }, ?_, rfl, frame, ?_⟩
  · rw [RowPayload, ite_eq_right empty]
    exact ⟨mid, write, jump⟩
  exact ⟨live.active, live.source, live.saved, live.args, live.kept, live.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
