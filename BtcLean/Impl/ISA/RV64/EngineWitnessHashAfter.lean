import BtcLean.Impl.ISA.RV64.EngineWitnessHashLeave

/-!
  # Restore the active RV64 tokenizer after HASH160

  Checked claims:
  * The closing returns retain the engine fields and saved Step calls.
  * Continuation uses byte offset two with opcode index one and
    charge two. The three published items remain intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q : State} {x : Word}


/-- The hash call's preserved Step link is the one executeOpcode
will actually load. -/
theorem HashKept.step (kept : HashKept q.mem heap)
    (start : HashRunAt m i sig h signature key q) :
    readLE heap (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, _⟩ := start
  exact (kept.read _ _ (by decide) (by decide) (by decide)).trans atCall.links.2

/-- The actual handler path retains all three fields that control
witness and template handling. -/
theorem HashKept.control (kept : HashKept m heap) : PushControl (window 0) m heap := by
  unfold PushControl
  exact ⟨kept.read _ _ (by decide) (by decide) (by decide),
    kept.read _ _ (by decide) (by decide) (by decide),
    kept.read _ _ (by decide) (by decide) (by decide)⟩

/-- The original Step state determines the current tokenizer position,
ordinal and links after all three returns. -/
theorem HashReturns.after (run : HashReturns c t)
    (start : HashRunAt m i sig h signature key q)
    (kept : HashKept q.mem c.mem)
    (stack : PublishedStack m c.mem sig signature key)
    (env : Setup permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 2 25 3 1 2 t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, _⟩ := start
  obtain ⟨_, pc, top, thread, nil, nilData, same⟩ := run
  rw [← same] at stack kept
  have prior := atCall.input
  refine ⟨pc, top, thread, nil, nilData, ?_, ?_, stack.head,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside stack.kept,
      ?_, ?_, (env.after stack.kept).disabled⟩, ?_, stack.index, stack.charge, stack.kept⟩
  · simp (disch := decide) only [PushFields, kept.read]
    exact atCall.fields
  · simp (disch := decide) only [SavedCalls, kept.read]
    exact atCall.calls
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.basePtr
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.size
  · rw [kept.read _ _ (by decide) (by decide) (by decide)]
    exact prior.view.cursor
  · exact fun j hj => (stack.kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.capacity
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.clear
  rw [kept.read _ _ (by decide) (by decide) (by decide)]
  exact atCall.current

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
