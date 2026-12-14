import BtcLean.Impl.ISA.RV64.EngineParseFailure

/-!
  # Carrying a parser error through NewEngine

  Either array element can supply the malformed script. Both calls
  return to the same constructor branch. The parser protects the link
  saved at the base of the constructor frame, even across both calls
  to the error helpers.

  Checked claims:
  * The error helpers, parser and constructor do not overwrite the
    saved link or constructor code.
  * After two allocations, an invalid slice at either parser request
    reaches both error helpers and returns their error with a nil engine.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {respond : State → Option State} {sp data cap : Word} {bytes : List UInt8}

/-- A script in a valid Go slice containing a malformed push. -/
structure InvalidInput (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data cap : Word)
    (bytes : List UInt8) : Prop where
  /-- Both linked functions have the needed permissions and separation. -/
  access : Parse.Readable p (child sp) g data bytes
  /-- The script and opcode metadata are outside the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The script bytes are live through allocation. -/
  backing : Span live data bytes.length
  /-- The original memory holds the represented script. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- The script fits within its capacity. -/
  fits : bytes.length ≤ cap.toNat
  /-- The Go capacity is a nonnegative signed integer. -/
  limit : cap.toNat < 2 ^ 63
  /-- The independent token reader stops before the end. -/
  invalid : ¬Spend.Parses bytes

/-- From each parser call reached after the two object allocations,
concatstring4 and convT satisfy their respective runtime contracts. -/
def ErrorResponses (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (sp : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ vm pair s, ViaPair p live respond sp vm pair r m s →
    s.pc = btcdRV64CheckScriptParsesBase →
    Next.ErrorRuntime respond protect p.readable s (Next.frame (child sp)) (r 27)

/-- A checked path through two allocations and both error helpers
ends in a nil engine and the packed error for the failed read.
The caller skips Execute regardless of the continuation. -/
def RejectedParse (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (sp : Word) (r : Nat → Word) (m : Memory)
    (data : Word) (bytes : List UInt8) (verdict : Bool) : Prop :=
  ∃ (vm pair : Word) (j : Nat) (_hj : j < bytes.length) (why : PushFailure) (active s u : State),
    Script.Token.read bytes[j] (bytes.drop (j + 1)) = none ∧
    ViaPair p live respond sp vm pair r m active ∧
    FailedAt active.mem data bytes[j] j bytes.length why ∧ CheckedTrace p active s ∧
    Next.ConcatArgs s.mem (Next.frame (child sp)) (r 27) bytes[j] why s.regs ∧
    Next.ViaError p respond why s u ∧
    Returns p u (fun t => t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
      PackedError protect p.readable t.mem (t.regs 12)
        (message s.mem (Next.strings s.regs)) ∧
      ∀ execute : Word → Bool, (if t.regs 11 = 0 then execute (t.regs 10) else false) = verdict)

private theorem codeAway (env : Setup p live sp m) (err : ErrorImage p live protect m sp)
    (layout : Parse.Layout p (child sp)) :
    (Next.writes (child sp) (child sp + 112)).Away
      btcdRV64NewEngineBase btcdRV64NewEngine.size := by
  have ex := env.engine.2.1.2
  refine ⟨Eval.writableApart (err.support.access 0).write ex, ?_,
    Eval.writableApart (layout.write.field 112 88 (by decide)) ex⟩
  have same : Next.frame (child sp) + 112 = child sp + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  unfold Next.writes
  dsimp only
  rw [same]
  exact Eval.writableApart (layout.write.field 8 8 (by decide)) ex

/-- A reached parser request for an invalid slice returns through
NewEngine with the error allocated for the first failed token. -/
theorem InvalidInput.run {vm pair cursor script sigLen sigCap : Word} {i : Nat} {s : State}
    (ctx : InvalidInput p live m sp (r 27) data cap bytes)
    (image : ParserImage p live m sp (r 27))
    (err : ErrorImage p live protect m sp) (env : Setup p live sp m)
    (responses : ErrorResponses p live protect respond sp r m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (saved : Spills heap sp r script sigLen sigCap) (callerStack : r 2 = sp + 200)
    (even : r 1 &&& ~~~1 = r 1)
    (objects : ViaPair p live respond sp vm pair r m s)
    (req : ParseRequest heap sp (r 27) cursor data (word bytes.length) cap i s) :
    RejectedParse p live protect respond sp r m data bytes false := by
  have runtime := responses vm pair s objects req.1
  obtain ⟨pc, rs, out⟩ := s
  obtain ⟨dest, link, stack, thread, version, ptr, len, capacity, mem⟩ := req
  dsimp only at dest link stack thread version ptr len capacity mem
  subst pc out
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap sp cursor i))
  have size : bytes.length < 2 ^ 31 := by omega
  have top : rs 2 = child sp + 224 := stack.trans (child_top sp).symm
  have guard : (readLE (saveIteration heap sp cursor i) (rs 27 + 16) 8).toNat <
      (child sp).toNat := by
    rw [thread, prev _ _ image.guard image.apart]
    exact image.room
  have access : Parse.Readable p (child sp) (rs 27) (rs 11) bytes := by
    rw [thread, ptr]
    exact ctx.access
  have contents : ∀ j (hj : j < bytes.length),
      saveIteration heap sp cursor i (rs 11 + word j) = bytes[j].toBitVec := by
    intro j hj
    rw [ptr]
    exact (prev.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  have support := err.after env image ctx.outside prev
  rw [← thread] at runtime
  obtain ⟨j, hj, why, active, s, u, failed, path, held, reason, trace, actual, calls,
    before, ⟨pc, out, result⟩, run, _, ret, back, rsp, tg, itab, ne, protectedMem, boxed⟩ :=
    Parse.returns_malformed access support top version len (by rw [link]; decide +kernel)
      guard (env.after prev).disabled contents (image.afterTables ctx.outside prev) size
      (by rw [capacity]; exact ctx.fits) (by rw [capacity]; exact ctx.limit) ctx.invalid runtime
  dsimp only at back rsp tg itab ne protectedMem boxed
  rw [ptr] at reason
  rw [thread] at actual
  rw [link] at back
  subst pc
  have loaded := (env.after prev).engine
  have code : Mapped btcdRV64NewEngineBase btcdRV64NewEngine result :=
    Footprint.Image.after ⟨CheckedTrace.mapped path loaded.1 loaded.2.1.2, err.engine,
      codeAway env err ctx.access.layout⟩ protectedMem
  have caller : readLE result sp 8 = r 1 := by
    have safe := held.1
    rw [child_top] at safe
    rw [protectedMem _ _ err.link (childAway sp), safe]
    have same : readLE (saveIteration heap sp cursor i) (sp + 0) 8 =
        readLE heap (sp + 0) 8 := by
      simp (disch := decide) only [saveIteration, DisjointRead.read_field]
    simpa using same.trans saved.link
  obtain ⟨pre, t, tail, dec, step, addr, restored, g, nil, tab, value, mem⟩ :=
    rejectParse code loaded.2.1 ⟨env.aligned, by simpa using env.read.field 0 8 (by decide)⟩
      (rsp.trans stack) ne caller even
  refine ⟨vm, pair, j, hj, why, active, s, u, failed, objects.append path, reason, trace,
    actual, calls, pre, t, (run.tail ret).trans tail, dec, step, addr,
    restored.trans callerStack.symm, g.trans (tg.trans thread), nil, tab.trans itab,
    by rwa [tab], ?_, ?_⟩
  · rwa [mem, value]
  · intro execute
    exact ite_eq_right (by rwa [tab])

end BtcLean.Impl.ISA.RV64.NewEngine
