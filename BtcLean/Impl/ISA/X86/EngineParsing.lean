import BtcLean.Impl.ISA.X86.EngineParserImage

/-!
  # Carrying script bytes and tables into the x86-64 parser

  The object allocator protects the scripts, opcode records, success
  flags and code. The constructor writes only to its own stack and the
  two fresh objects before the parser runs. Thus each parser input is
  derived from the original caller memory.

  Checked claims:
  * Script bytes and all 256 table records survive the constructor writes.
  * The actual linked parser call on a sequence of width-one opcodes
    returns nil and preserves the constructor's loop state.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {g sp data : Word}
  {bytes : List UInt8}

/-- The protected ranges outside the constructor frame must also
miss the nested parser and tokenizer slots. -/
def StackClear (live : Word → Prop) (sp : Word) : Prop :=
  ∀ a n, Span live a n → DisjointRead sp 296 a n → Clear sp a n

/-- Live reads outside the constructor also miss all active parser
slots, including the record spill when prefixes are admitted. -/
def StackClearAt (record : Bool) (live : Word → Prop) (sp : Word) : Prop :=
  ∀ a n, Span live a n → DisjointRead sp 296 a n → ClearAt record sp a n

/-- The script, table, code and stack conditions for one successful
width-one parse from the original caller memory. -/
structure Parsing (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data : Word)
    (bytes : List UInt8) : Prop where
  /-- Both linked functions have the needed permissions and separation. -/
  access : Parse.Readable p (child sp) g data bytes
  /-- The linked parser is loaded and protected. -/
  parser : Loaded live sp m btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses
    (UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
  /-- The linked tokenizer is loaded and protected. -/
  next : Loaded live sp m btcdAMD64NextBase btcdAMD64Next
    (UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
  /-- The guard is stable at the calls. -/
  guard : Span live (g + 16) 8
  /-- The guard is outside the constructor spills. -/
  apart : DisjointRead sp 296 (g + 16) 8
  /-- There is enough stack for the nested Next call. -/
  room : (readLE m (g + 16) 8).toNat < (child sp).toNat
  /-- The script and opcode metadata are outside the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The script bytes are live through allocation. -/
  backing : Span live data bytes.length
  /-- The initialized table pointer is live through allocation. -/
  pointer : Span live btcdAMD64Slot 8
  /-- All records are live through allocation. -/
  records : Span live btcdAMD64OpcodesBase (256 * 32)
  /-- The success flags are live through allocation. -/
  hits : Span live btcdAMD64SuccessBase 256
  /-- The original memory holds the represented script. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- The initialized linked tables match the tokenizer. -/
  tables : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- Each opcode has width one. -/
  width : RV64.Parse.WidthOne bytes

/-- The code, guard and tables in a width-one proof give the same
shared image used for parsing scripts containing pushes. -/
theorem Parsing.image (ctx : Parsing p live m sp g data bytes) :
    ParserImage p live m sp g :=
  ⟨ctx.parser, ctx.next, ctx.guard, ctx.apart, ctx.room, ctx.pointer, ctx.records, ctx.hits,
    ctx.tables⟩

/-- The table pointer and every opcode record and success byte are
unchanged after the constructor's stores and external responses. -/
theorem Parsing.afterTables (ctx : Parsing p live m sp g data bytes)
    (kept : Preserved live sp 296 m heap) :
    LiveTables heap btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  exact ctx.image.afterTables ctx.outside kept

/-- The live reads outside the reserved stack are still protected after
the constructor saves its loop variables and calls the parser. -/
theorem AfterParse.preserved {out : Memory} {cursor : Word} {i : Nat}
    (h : AfterParse sp cursor i heap out) (clear : StackClear live sp)
    (kept : Preserved live sp 296 m heap) :
    Preserved live sp 296 m out :=
  fun a n alive sep => (h.read (clear a n alive sep)).trans (kept a n alive sep)

/-- Both parser paths retain the protected ranges after the loop stores. -/
theorem AfterParseAt.preserved {record : Bool} {out : Memory} {cursor : Word} {i : Nat}
    (h : AfterParseAt record sp cursor i heap out) (clear : StackClearAt record live sp)
    (kept : Preserved live sp 296 m heap) :
    Preserved live sp 296 m out :=
  fun a n alive sep => (h.read (clear a n alive sep)).trans (kept a n alive sep)

/-- The script contents are unchanged at any state preserving the
original live reads outside the constructor frame. -/
theorem Parsing.afterBytes (ctx : Parsing p live m sp g data bytes)
    (kept : Preserved live sp 296 m heap) (i : Nat) (hi : i < bytes.length) :
    heap (data + word i) = bytes[i].toBitVec :=
  (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)

/-- The reached parser call returns a nil error through the link
pushed by NewEngine, retaining the loop state. -/
theorem Parsing.run {cursor cap fs : Word} {i : Nat} {s : State}
    (ctx : Parsing p live m sp g data bytes) (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (req : ParseRequest heap sp g fs cursor data (word bytes.length) cap i s) :
    Returns p s (fun t => t.pc = btcdAMD64NewEngineBase + 1212 ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = sp + 192 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ AfterParse sp cursor i heap t.mem) := by
  have link := req.saved.1
  obtain ⟨pc, rs, f, out, tls⟩ := s
  obtain ⟨dest, stack, base, thread, seg, lo, hi, version, ptr, len, _, mem⟩ := req
  dsimp only at dest stack base thread seg lo hi version ptr len mem link
  subst pc out tls
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap sp cursor i))
  have size : bytes.length < 2 ^ 31 := by omega
  have top : rs 4 = child sp + 232 := stack.trans (child_top sp).symm
  have guard : (readLE (saveIteration heap sp cursor i) (rs 14 + 16) 8).toNat <
      (child sp).toNat := by
    rw [thread, prev _ _ ctx.guard ctx.apart]
    exact ctx.room
  have access : Parse.Readable p (child sp) (rs 14) (rs 3) bytes := by
    rw [thread, ptr]
    exact ctx.access
  obtain ⟨before, after, path, ret, last, ⟨back, rsp, bp, tg, segment, low, high, zero, nil⟩,
    saved⟩ :=
    Parse.returns_widthOne (f := f) (fs := fs) access (ctx.parser.after prev).1
      (ctx.next.after prev).1 top version len lo hi (by rw [child_top, link]; decide)
      guard (env.after prev).disabled (by rw [ptr]; exact ctx.afterBytes prev)
      (ctx.afterTables prev) size ctx.width
  rw [child_top, link] at back
  have restore : child sp + 240 = sp + 8 := by
    rw [← show child sp + 232 + 8 = child sp + 240 by rw [BitVec.add_assoc]; rfl, child_top]
  exact ⟨before, after, path, ret, last, back, rsp.trans restore, bp.trans base,
    tg.trans thread, segment, low, high, zero, nil, saved⟩

/-- One checked loop iteration reads a slice, makes the parser call
and reloads the saved variables to reach the next slice. -/
def ParseStep (record : Bool) (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word)
    (args : Nat → Word) (data cap : Word) (bytes : List UInt8) : Prop :=
  ∀ {heap : Memory} {cursor pair script sigLen sigCap fs : Word} {i : Nat} {r : Nat → Word}
    {f : Flags}, Preserved live sp 296 m heap → bytes.length ≤ 10000 →
    UserSpan p.readable cursor 24 → DisjointRead sp 296 cursor 24 →
    SliceAt heap cursor data (word bytes.length) cap →
    Spills m heap sp args script sigLen sigCap → readLE heap (sp + 176) 8 = pair →
    r 4 = sp + 8 → r 5 = sp + 192 → r 14 = args 14 → r 46 = 0 → r 47 = 0 →
    r 0 = cursor → r 3 = word i → i < 2 →
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1159, r, f, heap, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧
      t.regs 14 = args 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 1 = sigLen ∧ t.regs 0 = cursor + 24 ∧ t.regs 3 = word i + 1 ∧
      t.regs 11 = pair ∧ AfterParseAt record sp cursor i heap t.mem)

/-- Returning to the saved link after a checked parser call suffices
to advance the linked constructor by one iteration. -/
theorem stepOfReturn {record : Bool} {cap : Word} {args : Nat → Word}
    (env : Setup p live sp m)
    (parse : ∀ {heap : Memory} {cursor fs : Word} {i : Nat} {s : State},
      Preserved live sp 296 m heap → bytes.length ≤ 10000 →
      ParseRequest heap sp (args 14) fs cursor data (word bytes.length) cap i s →
      Returns p s (fun t => t.pc = btcdAMD64NewEngineBase + 1212 ∧ t.regs 4 = sp + 8 ∧
        t.regs 5 = sp + 192 ∧ t.regs 14 = args 14 ∧ t.fsBase = fs ∧
        t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
        AfterParseAt record sp cursor i heap t.mem)) :
    ParseStep record p live m sp args data cap bytes := by
  intro heap cursor pair script sigLen sigCap fs i r f kept limit read apart slice saved array
    top base thread low high ptr index range
  have image := (env.after kept).engine
  obtain ⟨user, s, call, req⟩ := requestParse (f := f) (fs := fs) image.1 image.2.1 image.2.2.2
    env.write read apart slice top base low high ptr index range limit
  rw [thread] at req
  obtain ⟨before, ⟨pc, rs, flags, out, tls⟩, path, _, ret, dest, rsp, rbp, tg, seg,
    lo, hi, ok, _, done⟩ := parse kept limit req
  dsimp only at dest rsp rbp tg seg lo hi ok done
  subst pc tls
  have run := call.trans (path.tail ret)
  have mapped := Eval.preserve run image.1 image.2.1
  have length := (done.spills saved).length
  have addr : readLE out (sp + 176) 8 = pair := by
    rw [done.slot (by decide) (by decide)]
    simp (disch := decide) only [saveIteration, DisjointRead.read_field]
    exact array
  obtain ⟨_, t, trace, atLoop, stack, bp, goroutine, segment, l, h, len, next, inc, arr, mem⟩ :=
    advanceParse (f := flags) (fs := fs) mapped image.2.1 env.read rsp ok
      done.iteration.1 done.iteration.2 length addr
  exact ⟨user, t, run.trans trace, atLoop, stack, bp.trans rbp, goroutine.trans tg, segment,
    l.trans lo, h.trans hi, len, next, inc, arr, by rwa [mem]⟩

/-- Each bounded script of width-one opcodes passes the size check,
returns from the parser and advances the constructor loop. -/
theorem Parsing.step {cursor cap pair script sigLen sigCap fs : Word} {i : Nat}
    {r args : Nat → Word} {f : Flags}
    (ctx : Parsing p live m sp (args 14) data bytes) (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (read : UserSpan p.readable cursor 24) (apart : DisjointRead sp 296 cursor 24)
    (slice : SliceAt heap cursor data (word bytes.length) cap)
    (saved : Spills m heap sp args script sigLen sigCap) (array : readLE heap (sp + 176) 8 = pair)
    (top : r 4 = sp + 8) (base : r 5 = sp + 192) (thread : r 14 = args 14)
    (low : r 46 = 0) (high : r 47 = 0) (ptr : r 0 = cursor)
    (index : r 3 = word i) (range : i < 2) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1159, r, f, heap, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧
      t.regs 14 = args 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 1 = sigLen ∧ t.regs 0 = cursor + 24 ∧ t.regs 3 = word i + 1 ∧
      t.regs 11 = pair ∧ AfterParse sp cursor i heap t.mem) := by
  have step : ParseStep false p live m sp args data cap bytes :=
    stepOfReturn (record := false) env (fun kept limit req => ctx.run env kept limit req)
  exact step kept limit read apart slice saved array top base thread low high ptr index range

end BtcLean.Impl.ISA.X86.NewEngine
