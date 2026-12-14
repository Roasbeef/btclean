import BtcLean.Impl.ISA.RV64.EngineParserImage

/-!
  # Carrying script bytes and tables into the RV64 parser

  The object allocator protects the scripts, opcode records, success
  flags and code. The constructor writes only to its own stack and the
  two fresh objects before the parser runs. Thus each parser input is
  derived from the original caller memory.

  Checked claims:
  * Script bytes and all 256 table records survive the constructor writes.
  * The actual linked parser call on a sequence of width-one opcodes
    returns nil and preserves the constructor's loop state.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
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

/-- The script, table, code and stack conditions for one successful
width-one parse from the original caller memory. -/
structure Parsing (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data : Word)
    (bytes : List UInt8) : Prop where
  /-- Both linked functions have the needed permissions and separation. -/
  access : Parse.Readable p (child sp) g data bytes
  /-- The linked parser is loaded and protected. -/
  parser : Loaded live sp m btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses
    (TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
  /-- The linked tokenizer is loaded and protected. -/
  next : Loaded live sp m btcdRV64NextBase btcdRV64Next
    (TextAccess p btcdRV64NextBase btcdRV64Next.size)
  /-- The guard is stable at the calls. -/
  guard : Span live (g + 16) 8
  /-- The guard is outside the constructor spills. -/
  apart : DisjointRead sp 296 (g + 16) 8
  /-- There is enough stack for the nested Next call. -/
  room : (readLE m (g + 16) 8).toNat < (child sp).toNat
  /-- The script and opcode metadata are outside the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The script bytes are live through allocation. -/
  backing : Span live data bytes.length
  /-- The initialized table pointer is live through allocation. -/
  pointer : Span live btcdRV64Slot 8
  /-- All records are live through allocation. -/
  records : Span live btcdRV64OpcodesBase (256 * 32)
  /-- The success flags are live through allocation. -/
  hits : Span live btcdRV64SuccessBase 256
  /-- The original memory holds the represented script. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- The initialized linked tables match the tokenizer. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- Each opcode has width one. -/
  width : Parse.WidthOne bytes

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
    LiveTables heap btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
  exact ctx.image.afterTables ctx.outside kept

/-- The live reads outside the reserved stack are still protected after
the constructor saves its loop variables and calls the parser. -/
theorem AfterParse.preserved {out : Memory} {cursor : Word} {i : Nat}
    (h : AfterParse sp cursor i heap out) (clear : StackClear live sp)
    (kept : Preserved live sp 296 m heap) :
    Preserved live sp 296 m out :=
  fun a n alive sep => (h.read (clear a n alive sep)).trans (kept a n alive sep)

/-- The script contents are unchanged at any state preserving the
original live reads outside the constructor frame. -/
theorem Parsing.afterBytes (ctx : Parsing p live m sp g data bytes)
    (kept : Preserved live sp 296 m heap) (i : Nat) (hi : i < bytes.length) :
    heap (data + word i) = bytes[i].toBitVec :=
  (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)

/-- The reached parser call returns a nil interface with the original
loop index and cursor safely stored. -/
theorem Parsing.run {cursor cap : Word} {i : Nat} {s : State}
    (ctx : Parsing p live m sp g data bytes) (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (req : ParseRequest heap sp g cursor data (word bytes.length) cap i s) :
    Returns p s (fun t => t.pc = btcdRV64NewEngineBase + 930 ∧ t.regs 2 = sp ∧
      t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ AfterParse sp cursor i heap t.mem) := by
  obtain ⟨pc, rs, out⟩ := s
  obtain ⟨dest, link, stack, thread, version, ptr, len, _, mem⟩ := req
  dsimp only at dest link stack thread version ptr len mem
  subst pc out
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap sp cursor i))
  have size : bytes.length < 2 ^ 31 := by omega
  have top : rs 2 = child sp + 224 := stack.trans (child_top sp).symm
  have guard : (readLE (saveIteration heap sp cursor i) (rs 27 + 16) 8).toNat <
      (child sp).toNat := by
    rw [thread, prev _ _ ctx.guard ctx.apart]
    exact ctx.room
  have access : Parse.Readable p (child sp) (rs 27) (rs 11) bytes := by
    rw [thread, ptr]
    exact ctx.access
  obtain ⟨before, after, path, ret, last, ⟨back, rsp, tg, zero, nil⟩, saved⟩ :=
    Parse.returns_widthOne access (ctx.parser.after prev).1 (ctx.next.after prev).1 top version len
      (by rw [link]; decide +kernel) guard (env.after prev).disabled
      (by rw [ptr]; exact ctx.afterBytes prev) (ctx.afterTables prev) size ctx.width
  exact ⟨before, after, path, ret, last, back.trans link, rsp.trans (child_top sp),
    tg.trans thread, zero, nil, saved⟩

/-- One iteration starts with a live slice header at the indicated
cursor and ends back at the loop with the next cursor and index. -/
def ParseStep (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word)
    (args : Nat → Word) (data cap : Word) (bytes : List UInt8) : Prop :=
  ∀ {heap : Memory} {cursor pair script sigLen sigCap : Word} {i : Nat} {r : Nat → Word},
    Preserved live sp 296 m heap → bytes.length ≤ 10000 →
    Span p.readable cursor 24 → cursor.toNat % 8 = 0 →
    DisjointRead sp 296 cursor 24 →
    SliceAt heap cursor data (word bytes.length) cap →
    Spills heap sp args script sigLen sigCap → readLE heap (sp + 184) 8 = pair →
    r 2 = sp → r 27 = args 27 → r 10 = cursor → r 11 = word i → i < 2 →
    CheckedArrives p ⟨btcdRV64NewEngineBase + 894, r, heap⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = args 27 ∧
      t.regs 5 = sigLen ∧ t.regs 10 = cursor + 24 ∧ t.regs 11 = word i + 1 ∧
      t.regs 15 = pair ∧ AfterParse sp cursor i heap t.mem)

/-- A checked return to the saved constructor link joins the linked
size check and call to the reloads that advance the loop. -/
theorem stepOfReturn {cap : Word} {args : Nat → Word} (env : Setup p live sp m)
    (parse : ∀ {heap : Memory} {cursor : Word} {i : Nat} {s : State},
      Preserved live sp 296 m heap → bytes.length ≤ 10000 →
      ParseRequest heap sp (args 27) cursor data (word bytes.length) cap i s →
      Returns p s (fun t => t.pc = btcdRV64NewEngineBase + 930 ∧ t.regs 2 = sp ∧
        t.regs 27 = args 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ AfterParse sp cursor i heap t.mem)) :
    ParseStep p live m sp args data cap bytes := by
  intro heap cursor pair script sigLen sigCap i r kept limit read aligned apart slice saved array
    top thread ptr index range
  have image := (env.after kept).engine
  obtain ⟨s, call, req⟩ := requestParse image.1 image.2.1 image.2.2.2 env.write env.aligned
    read aligned apart slice top ptr index range limit
  rw [thread] at req
  obtain ⟨before, ⟨pc, rs, out⟩, path, _, ret, dest, rsp, tg, ok, _, done⟩ :=
    parse kept limit req
  dsimp only at dest rsp tg ok done
  subst pc
  have run := call.trans (path.tail ret)
  have mapped := CheckedTrace.mapped run image.1 image.2.1.2
  have length := (done.spills saved).length
  have addr : readLE out (sp + 184) 8 = pair := by
    rw [done.slot (by decide) (by decide)]
    simp (disch := decide) only [saveIteration, DisjointRead.read_field]
    exact array
  obtain ⟨t, trace, atLoop, stack, goroutine, len, next, inc, base, mem⟩ :=
    advanceParse mapped image.2.1 env.read env.aligned rsp ok
      done.iteration.1 done.iteration.2 length addr
  exact ⟨t, run.trans trace, atLoop, stack, goroutine.trans tg, len, next, inc, base,
    by rwa [mem]⟩

/-- Each bounded width-one script passes the size check, is accepted
by the linked parser and advances the two-element constructor loop. -/
theorem Parsing.step {cursor cap pair script sigLen sigCap : Word} {i : Nat}
    {r args : Nat → Word}
    (ctx : Parsing p live m sp (args 27) data bytes) (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (read : Span p.readable cursor 24) (aligned : cursor.toNat % 8 = 0)
    (apart : DisjointRead sp 296 cursor 24)
    (slice : SliceAt heap cursor data (word bytes.length) cap)
    (saved : Spills heap sp args script sigLen sigCap) (array : readLE heap (sp + 184) 8 = pair)
    (top : r 2 = sp) (thread : r 27 = args 27) (ptr : r 10 = cursor)
    (index : r 11 = word i) (range : i < 2) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 894, r, heap⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = args 27 ∧
      t.regs 5 = sigLen ∧ t.regs 10 = cursor + 24 ∧ t.regs 11 = word i + 1 ∧
      t.regs 15 = pair ∧ AfterParse sp cursor i heap t.mem) := by
  have step : ParseStep p live m sp args data cap bytes :=
    stepOfReturn env (fun kept limit req => ctx.run env kept limit req)
  exact step kept limit read aligned apart slice saved array top thread ptr index range

end BtcLean.Impl.ISA.RV64.NewEngine
