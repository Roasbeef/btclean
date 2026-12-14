import BtcLean.Impl.ISA.X86.EngineParseFailure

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

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {f : Flags} {respond : State → Option State}
  {sp fs data cap : Word} {bytes : List UInt8}

/-- A script in a valid Go slice containing a malformed push. -/
structure InvalidInput (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data cap : Word)
    (bytes : List UInt8) : Prop where
  /-- Both linked functions have the needed permissions and separation. -/
  access : Parse.CompleteAccess p (child sp) g data bytes
  /-- The script and opcode metadata are outside the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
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

/-- At a parser call reached after the two object allocations, the
runtime constructs the concatenated string and boxed error. -/
def ErrorResponses (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (sp fs : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) : Prop :=
  ∀ vm pair s, ViaPair p live respond sp fs vm pair r f m s →
    s.pc = btcdAMD64CheckScriptParsesBase →
    Next.ErrorRuntime respond protect (Next.ErrorReadable p) s (Next.frame (child sp))
      (child sp - 8) (r 14) fs

/-- A checked path through two allocations and both error helpers
returns a nil engine and the boxed error for the failed read. The
caller skips Execute regardless of the continuation. -/
def RejectedParse (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (data : Word) (bytes : List UInt8) (verdict : Bool) : Prop :=
  ∃ (vm pair : Word) (j : Nat) (_hj : j < bytes.length) (why : PushFailure)
      (active s u : State) (entry : Memory),
    Script.Token.read bytes[j] (bytes.drop (j + 1)) = none ∧
    ViaPair p live respond sp fs vm pair r f m active ∧
    FailedAt active.mem data bytes[j] j bytes.length why ∧ CheckedTrace p active s ∧
    s.mem = store64 entry (Next.frame (child sp) - 8) (Next.afterConcat why) ∧
    Next.ConcatArgs entry (Next.frame (child sp)) (child sp - 8) (r 14) 0 0 bytes[j] why s.regs ∧
    Next.ViaError p respond why s u ∧
    Returns p u (fun t => t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
      PackedError protect (Next.ErrorReadable p) t.mem (t.regs 1)
        (message s.mem (Next.strings s.regs)) ∧
      ∀ execute : Word → Bool, (if t.regs 3 = 0 then execute (t.regs 0) else false) = verdict)

/-- A reached parser request for an invalid slice returns through
NewEngine with the boxed error for the failed token. -/
theorem InvalidInput.run {vm pair cursor script sigLen sigCap : Word} {i : Nat} {s : State}
    (ctx : InvalidInput p live m sp (r 14) data cap bytes)
    (image : ParserImage p live m sp (r 14))
    (err : ErrorImage p live protect m sp) (env : Setup p live sp m)
    (responses : ErrorResponses p live protect respond sp fs r f m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (saved : Spills m heap sp r script sigLen sigCap) (callerStack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (objects : ViaPair p live respond sp fs vm pair r f m s)
    (req : ParseRequest heap sp (r 14) fs cursor data (word bytes.length) cap i s) :
    RejectedParse p live protect respond sp fs r f m data bytes false := by
  have runtime := responses vm pair s objects req.1
  have link := req.saved.1
  obtain ⟨pc, rs, flags, out, tls⟩ := s
  obtain ⟨dest, stack, base, thread, seg, lo, hi, version, ptr, len, capacity, mem⟩ := req
  dsimp only at dest stack base thread seg lo hi version ptr len capacity mem link
  subst pc out tls
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap sp cursor i))
  have size : bytes.length < 2 ^ 31 := by omega
  have top : rs 4 = child sp + 232 := stack.trans (child_top sp).symm
  have guard : (readLE (saveIteration heap sp cursor i) (rs 14 + 16) 8).toNat <
      (child sp).toNat := by
    rw [thread, prev _ _ image.guard image.apart]
    exact image.room
  have access : Parse.CompleteAccess p (child sp) (rs 14) (rs 3) bytes := by
    rw [thread, ptr]
    exact ctx.access
  have contents : ∀ j (hj : j < bytes.length),
      saveIteration heap sp cursor i (rs 3 + word j) = bytes[j].toBitVec := by
    intro j hj
    rw [ptr]
    exact (prev.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  have support := err.after env image ctx.outside prev
  have helpers : Next.ErrorRuntime respond protect (Next.ErrorReadable p)
      ⟨btcdAMD64CheckScriptParsesBase, rs, flags, saveIteration heap sp cursor i, fs⟩
      (Next.frame (child sp)) (child sp - 8) (rs 14) fs := by
    rw [thread]
    exact runtime
  obtain ⟨j, hj, why, active, s, u, entry, failed, path, held, reason, trace, pushed,
      actual, calls, before, ⟨pc, out, fl, result, seg⟩, run, _, ret, back, rsp, _, tg,
      base', low, high, itab, ne, protectedMem, boxed⟩ :=
    Parse.returns_malformed access support top version len lo hi (by rw [child_top, link]; decide)
      guard (env.after prev).disabled contents (image.afterTables ctx.outside prev) size
      (by rw [capacity]; exact ctx.fits) (by rw [capacity]; exact ctx.limit) ctx.invalid helpers
  dsimp only at back rsp tg base' low high itab ne protectedMem boxed
  rw [ptr] at reason
  rw [thread] at actual
  rw [child_top, link] at back
  subst pc seg
  have loaded := (env.after prev).engine
  have code : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine result :=
    Footprint.Image.after ⟨Eval.preserve path loaded.1 loaded.2.1, err.engine.2⟩ protectedMem
  have prior : AfterParseAt true sp cursor i heap active.mem := held
  have fields := prior.spills saved
  have bpSpan : Span protect (sp + 192) 8 := by simpa using err.caller.field 0 8 (by decide)
  have raSpan : Span protect (sp + 200) 8 := by
    simpa [BitVec.add_assoc] using err.caller.field 8 8 (by decide)
  have bp := (protectedMem _ _ bpSpan (childAway sp (by decide) (by decide))).trans fields.bp
  have address : readLE result (sp + 200) 8 = readLE m (r 4) 8 := by
    rw [callerStack]
    exact (protectedMem _ _ raSpan (childAway sp (by decide) (by decide))).trans fields.link
  have restore : child sp + 240 = sp + 8 := by
    rw [← show child sp + 232 + 8 = child sp + 240 by rw [BitVec.add_assoc]; rfl, child_top]
  obtain ⟨pre, t, tail, dec, step, addr, restored, rbp, g, segment, l, h, mem, nil, tab, value⟩ :=
    rejectParse (f := fl) (fs := fs) code loaded.2.1 env.read
      (rsp.trans restore) ne bp address canonical
  refine ⟨vm, pair, j, hj, why, active, s, u, entry, failed, objects.append path, reason, trace,
    pushed, actual, calls, pre, t, (run.tail ret).trans tail, dec, step, addr,
    ?_, rbp, g.trans (tg.trans thread), segment, l.trans low, h.trans high, nil, tab.trans itab,
    by rwa [tab], ?_, ?_⟩
  · rw [restored, callerStack, BitVec.add_assoc]
    rfl
  · rwa [mem, value]
  · intro execute
    exact ite_eq_right (by rwa [tab])

end BtcLean.Impl.ISA.X86.NewEngine
