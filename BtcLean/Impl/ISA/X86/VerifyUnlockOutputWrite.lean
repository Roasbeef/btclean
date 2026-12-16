import BtcLean.Impl.ISA.X86.VerifyUnlockOutputSave

/-!
  # Nested SHA calls in the output writer

    The amount and optional script payload share a stack depth. The live
  local words remain above the full 4 KiB scratch region in each call.

  Checked claims:
  * The pushed link preserves the SHA state and returns the actual continuation.
  * Both direct calls retain the live output across an arbitrary scratch reply.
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

/-- A nested Write reaches its actual target with the caller's argument
and extends the prior bytes under the declared scratch reply. -/
def RowWrite (s out : State) (link : Word) (bytes data : List UInt8)
    (scratch : Memory) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ WriterReceipt bytes data rowLink link scratch call out

/-- The pushed return preserves the current SHA prefix and leaves a
readable link immediately below the amount. -/
theorem RowLive.push {dest link ptr len : Word}
    (h : RowLive body i coin j bytes s)
    (step : AtCall s.mem rowSP s.fsBase s.regs dest link ptr len call) :
    RowFrame s.mem call.mem ∧ Core.Sha.Buffered call.mem writerContext bytes ∧
      readLE call.mem rowLink 8 = link := by
  rw [step.2.2.1]
  refine ⟨RowFrame.push _ _, h.data.after (base := rowLink) (n := 8) ?_ ?_, ?_⟩
  · exact (show Scan.Framed s.mem (storeLE 8 s.mem rowLink link) rowLink 8 from
      fun _ _ d => d.read_store ..)
  · exact separate (by decide) (by decide) (by decide)
  rw [rowLink, Scan.read_eight]

/-- Every admissible scratch choice extends the exact previous bytes,
preserves the output and restores the local stack pointer. -/
theorem RowLive.write {link ptr len : Word}
    (h : RowLive body i coin j bytes s) (path : CheckedTrace permissions s call)
    (step : AtCall s.mem rowSP s.fsBase s.regs coreAMD64Sha256WriteBase link ptr len call)
    (user : link.toNat < 2 ^ 47)
    (read : UserSpan permissions.readable ptr len.toNat)
    (high : DisjointRead writerContext 104 ptr len.toNat)
    (low : DisjointRead (scratchAt rowLink) 4104 ptr len.toNat)
    (actual : ShaReply.argument call.mem ptr len = data)
    (fits : bytes.length + data.length < 2 ^ 64) (scratch : Memory) :
    ∃ out, RowWrite s out link bytes data scratch ∧ out.pc = link ∧ RowFrame s.mem out.mem ∧
      RowLive body i coin j (bytes ++ data) out := by
  obtain ⟨push, prior, slot⟩ := h.push step
  obtain ⟨code, ex⟩ := h.source.writers.2
  have entry : WriterEntry call rowLink link := by
    obtain ⟨pc, fs, _, top, writer, src, count, _⟩ := step
    obtain ⟨_, _, _, _, _, tls, df⟩ := h.kept
    refine writerEntry (.inr (.inr (.inl rfl))) ⟨pc, Eval.preserve path code ex, ex⟩
      top slot user ⟨fs.trans tls, path.direction.trans df⟩ (writer.trans h.args.2) ?_ ?_ ?_
    · rw [src, count]
      exact read
    · rw [src, count]
      exact high
    rw [src, count]
    exact low
  have slice : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = data := by
    obtain ⟨_, _, _, _, _, src, count, _⟩ := step
    rw [src, count]
    exact actual
  obtain ⟨out, done⟩ := entry.extend prior slice fits scratch
  exact ⟨out, ⟨call, path, done⟩, done.pc, push.trans done.rowFrame,
    h.after step done.rowFrame done.kept done.result.1 done.thread done.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
