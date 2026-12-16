import BtcLean.Impl.ISA.X86.VerifyUnlockOutputLive

/-!
  # The original output amount in the x86-64 writer frame

    The amount and script pointer come from one 40-byte vector element.
  The local stores must preserve the writer, the selected transaction
  and the pushed return to SignatureHash.

  Checked claims:
  * The prologue changes only 40 bytes and saves the actual caller words.
  * The first Write receives the original eight-byte amount from this frame.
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

/-- The four prologue stores stay in the local 40 bytes below the link. -/
theorem rowSavedFrame (s : State) :
    Scan.Framed s.mem (saved s.mem rowSP s.fsBase s.regs) rowSP 40 := by
  have frame := ((Scan.Framed.write (off := 32) (width := 8) (sp := rowSP)
    (size := 40) (m := s.mem) (by decide) (fun _ _ _ => rfl)
    (v := s.regs 5)).write (off := 24) (width := 8) (v := s.regs 3)
      (by decide)).write (off := 8) (width := 8)
        (v := readLE s.mem (s.fsBase + 40) 8) (by decide)
  simpa [Eval.RowWriter.saved] using frame.write (off := 0) (width := 8) (v := s.regs 6) (by decide)

/-- The local guard copy, row number, displacement and return link survive
the last store, which takes its value from the caller's RSI. -/
theorem OutputCall.slots (h : OutputCall s call j n) :
    let heap := saved call.mem rowSP call.fsBase call.regs
    RowSlots heap j ∧ readLE heap rowSP 8 = readLE s.mem (rowAddress j) 8 := by
  obtain ⟨_, _, mem, _, _, amount, _, ⟨bx, bp, _⟩, _, _, _, fs, _⟩ := h
  have frame := rowSavedFrame call
  have d : DisjointRead rowSP 8 (rowSP + 8) 8 := separate (by decide) (by decide) (by decide)
  have e : DisjointRead rowSP 8 (rowSP + 24) 8 := separate (by decide) (by decide) (by decide)
  have f : DisjointRead rowSP 8 (rowSP + 32) 8 := separate (by decide) (by decide) (by decide)
  have g : DisjointRead (rowSP + 8) 8 (rowSP + 24) 8 :=
    separate (by decide) (by decide) (by decide)
  have a : DisjointRead (rowSP + 8) 8 (rowSP + 32) 8 :=
    separate (by decide) (by decide) (by decide)
  have b : DisjointRead (rowSP + 24) 8 (rowSP + 32) 8 :=
    separate (by decide) (by decide) (by decide)
  dsimp only [RowSlots]
  rw [frame 0x6028 8 (separate (by decide) (by decide) (by decide)),
    frame (rowSP + 40) 8 (separate (by decide) (by decide) (by decide))]
  dsimp only [Eval.RowWriter.saved]
  rw [d.read_store, e.read_store, f.read_store, g.read_store, a.read_store, b.read_store,
    Scan.read_eight, Scan.read_eight, Scan.read_eight, Scan.read_eight, fs]
  refine ⟨⟨rfl, bx, bp, ?_⟩, amount⟩
  change readLE call.mem writerLink 8 = _
  rw [mem, Scan.read_eight]

/-- The reached output helper saves the live outer row and places its
measured amount below the guard while preserving the SHA prefix. -/
theorem OutputPosition.save (h : OutputPosition body i coin hash signature size j s)
    (active : j < body.outputs.val.length) :
    ∃ call y, OutputCall s call j body.outputs.val.length ∧ CheckedTrace permissions call y ∧
      y.pc = coreAMD64OutputWriterBase + 37 ∧ y.regs 7 = y.regs 5 ∧ y.regs 2 = 8 ∧
      readLE y.mem rowSP 8 = readLE s.mem (rowAddress j) 8 ∧ OutputFrame s.mem y.mem ∧
      RowLive body i coin j (outputBytes body i hash signature size j) y := by
  obtain ⟨call, enter⟩ := h.enter active
  have invocation := enter
  obtain ⟨slots, value⟩ := enter.slots
  obtain ⟨_, pc, mem, top, context, _, script, ⟨_, _, flag⟩, total, ctx, tx, fs, df⟩ := enter
  have push : OutputFrame s.mem call.mem := by rw [mem]; exact .link _ _
  obtain ⟨code, ex⟩ := (h.live.source.after push).images.1
  obtain ⟨_, y, path, site, tls, heap, sp, bp, bx, len, obj, count, writer, off, ptr⟩ :=
    Eval.RowWriter.save (sp := rowSP) (fs := call.fsBase) (f := call.flags)
      code ex top (writable (by decide) (by decide)) (by rw [fs]; exact readable (by decide))
      (by rw [fs]; exact separate (by decide) (by decide) (by decide))
  rw [← show call.pc = coreAMD64OutputWriterBase + 0 from pc] at path
  have frame : Scan.Framed call.mem y.mem rowSP 40 := by rw [heap]; exact rowSavedFrame _
  have outer : OutputFrame s.mem y.mem := by
    apply push.trans
    intro a k low _
    exact frame _ _ (low.storeField 4168 40 (by decide))
  refine ⟨call, y, invocation, path, site, obj.trans bp.symm, len, by rw [heap]; exact value, outer,
    active, h.live.source.after outer, by rw [heap]; exact slots, ⟨bx.trans script,
      bp.trans context⟩, ⟨sp, count.trans total, writer.trans ctx, by rw [off, flag],
      ptr.trans tx, tls.trans fs, path.direction.trans df⟩, ?_⟩
  have stream := h.live.stream.after
    (inputLinkFrame s.mem (coreAMD64SignatureHashBase + 2089)).2
    (separate (by decide) (by decide) (by decide))
  rw [← mem] at stream
  exact stream.after frame (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
