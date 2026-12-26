import BtcLean.Impl.ISA.X86.ExecuteHandlingDone
import BtcLean.Impl.ISA.X86.ExecuteReadyPush
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The routine of an opcode beside the Go heap on x86-64

  Checked claims:
  * A counted opcode reaches its routine, which finds its stack area below the
    frames of the loop.
  * If the routine writes only the length of the main stack, one stack slot,
    its argument slots and new objects, then a nil return leads to Step's test
    of the outcome.
  * After an error return, Execute returns the error to its caller.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept field_apart)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {k : Site} {c : Cursor}
  {m heap before : Memory} {old g vm pair main dest link : Word} {depth cost d e : Nat}
  {t u v : State} {byte : UInt8}

/-- The routine of an opcode may write the length of the main stack, one slot
and its argument slots. -/
abbrev opcodeWrites (old vm main : Word) (d : Nat) : List (Word × Nat) :=
  [(vm + 296, 8), (main + word (24 * d), 24), (child old - 72 + 8, 40)]

/-- The stack area of the routine. It ends below the frame of Execute's
caller. -/
abbrev opcodeArea (old : Word) (depth : Nat) : StackArea := ⟨child old - 72, depth - 200, 512⟩

/-- The routine finds its stack area. -/
theorem World.opcode (w : World p H I m old g vm pair main depth) :
    GoFrame p H (opcodeArea old depth) g I m m := by
  have f := w.frame.callee (k := 200) (d := depth - 200) (top := 512)
    (by have := w.deep; dsimp only; omega) (by simp) (by decide)
  have eq : base old - word 200 = child old - 72 := by
    simp only [base, word]
    bv_omega
  simpa only [StackArea.callee, eq] using f

/-- The object lies outside the frames of the loop. -/
theorem World.object {o : Word} {n : Nat} (w : World p H I m old g vm pair main depth)
    (own : GoOwned p H (loopArea old depth) I o n m) :
    GoOwned p H (opcodeArea old depth) I o n m := by
  have f := own.callee w.frame (k := 200) (d := depth - 200) (top := 512)
    (by have := w.deep; dsimp only; omega) (by simp)
  have eq : base old - word 200 = child old - 72 := by
    simp only [base, word]
    bv_omega
  simpa only [StackArea.callee, eq] using f

/-- The array of the main stack lies outside the engine. -/
theorem World.apart (w : World p H I m old g vm pair main depth) :
    DisjointRead main (24 * 1003) vm 440 :=
  w.env.held.items.apart (w.env.held.engine.protectedSpan.mono fun _ ha => .inl ha)

/-- One byte is a range. -/
theorem byte_span {P : Word → Prop} {x : Word} (h : P x) : Span P x 1 :=
  ⟨by have := x.isLt; omega, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using h⟩

/-- Bytes that lie in the frames of the callers, in the engine apart from the
length, in lower slots or among the inputs survive the routine. -/
theorem World.survives (w : World p H I m old g vm pair main depth) (room : d < 1003)
    (e : GoEffect p writerAssert H (child old - 72) (opcodeWrites old vm main d) cost m heap) :
    HandlerKept (Around I old) old vm m heap ∧ (∀ x, I x → heap x = m x) ∧
      ∀ off n : Nat, off + n ≤ 24 * d →
        readLE heap (main + word off) n = readLE m (main + word off) n := by
  have f := w.opcode
  have engine := w.object w.engine
  have items := w.object w.items
  have apart := w.apart
  have reads {b : Word} {n : Nat} (safe : Span (H.Safe (child old - 72) m) b n)
      (size : DisjointRead (vm + 296) 8 b n) (slot : DisjointRead (main + word (24 * d)) 24 b n)
      (args : DisjointRead (child old - 72 + 8) 40 b n) : readLE heap b n = readLE m b n := by
    refine e.read safe fun q one => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact size
    · exact slot
    exact args
  have inputs (x : Word) (mem : I x) : heap x = m x := by
    refine byte_of_read (reads (b := x) (n := 1) (byte_span (f.safe x mem)) ?_ ?_ ?_)
    · exact (at_byte (engine.apart x mem)).storeField 296 8 (by decide)
    · exact (at_byte (items.apart x mem)).storeField (24 * d) 24 (by omega)
    exact at_byte (f.held.off_high (off := 8) (f.off x mem) (by simp))
  refine ⟨⟨fun off n low fits => ?_, fun off n fits gap => ?_, preserved_around inputs⟩, inputs,
    fun off n fits => ?_⟩
  · have at_ : child old + word off = child old - 72 + word (off + 72) := by
      rw [word, word, BitVec.ofNat_add]
      bv_omega
    rw [at_]
    refine reads (f.slot (by dsimp only; omega)) ?_ ?_ ?_
    · exact ((engine.frame f (off := off + 72) (l := n) (by dsimp only; omega)).flip).storeField
        296 8 (by decide)
    · exact ((items.frame f (off := off + 72) (l := n) (by dsimp only; omega)).flip).storeField
        (24 * d) 24 (by omega)
    exact f.clear (l := 8) (n := 40) (off := off + 72) (k := n) (by omega) (by dsimp only; omega)
      (by simp)
  · refine reads (engine.safe.field off n (by omega)) (field_apart fits (by omega) (by decide))
      ((apart.storeField (24 * d) 24 (by omega)).field off n (by omega)) ?_
    exact ((engine.frame f (off := 8) (l := 40) (by simp)).field off n (by omega))
  · refine reads (items.safe.field off n (by omega))
      ((apart.flip.storeField 296 8 (by decide)).field off n (by omega)) ?_ ?_
    · intro i hi
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact ((items.frame f (off := 8) (l := 40) (by simp)).field off n (by omega))

/-- The dispatcher has called the routine of an opcode, and the premises of
the loop hold. -/
structure Entered (p : Permissions) (H : GoHeap) (I : Word → Prop) (k : Site) (c : Cursor)
    (dest link : Word) (before : Memory) (v : State) : Prop where
  /-- The premises of the loop. -/
  world : World p H I v.mem k.old k.g k.vm k.pair k.main k.depth
  /-- The selected script. -/
  script : ParseInput p (Around I k.old) v.mem k.old k.g c.data c.cap c.bytes
  /-- The state at the entry of the routine. -/
  step : Handling (Around I k.old) v.mem k.old k.fs k.vm k.main k.bp k.ra k.g c.data c.index
    c.bytes c.pos c.cap.toNat c.items c.count c.ordinal dest link before v
  /-- The changes since the entry of Step. -/
  since : Since p H I k 0 c.items before v.mem

/-- A counted opcode reaches its routine. -/
theorem Ready.handle (h : Ready p H I k c t) (call : DirectCall byte dest link)
    (bound : c.bytes.length ≤ 10000) (charge : c.count < 201) (few : c.items ≤ 1000)
    (op : c.bytes[c.pos]'h.step.remaining.1 = byte) :
    Spend.Parses (c.bytes.drop (c.pos + 1)) ∧
      CheckedArrives p t (Entered p H I k c dest link t.mem) := by
  obtain ⟨parsed, run⟩ := h.step.handle (h.world.wide h.script) (script_wide h.script) call bound
    charge few op
  refine ⟨parsed, arrives_mono run fun v at_ => ?_⟩
  obtain ⟨frame, grown, world⟩ := h.world.stepped at_.kept h.script
  exact ⟨world, script_after h.script (kept_wide at_.kept), { at_ with kept := fun _ _ _ _ => rfl },
    frame, grown, at_.engine, at_.previous, h.world.cached at_.kept⟩

/-- The premises after the routine. -/
theorem Entered.world_after (h : Entered p H I k c dest link before v) (room : d < 1003)
    (e : GoEffect p writerAssert H (child k.old - 72) (opcodeWrites k.old k.vm k.main d) cost
      v.mem heap) :
    HandlerKept (Around I k.old) k.old k.vm v.mem heap ∧
      World p H I heap k.old k.g k.vm k.pair k.main k.depth ∧
      ParseInput p (Around I k.old) heap k.old k.g c.data c.cap c.bytes := by
  obtain ⟨kept, inputs, -⟩ := h.world.survives room e
  exact ⟨kept, h.world.after (h.world.frame.lifted e.grown inputs) e.grown h.script,
    script_after h.script kept.live⟩

/-- The routine returned nil, and the stack has `e` items now. -/
theorem Entered.done (h : Entered p H I k c dest link before v) (call : DirectCall byte dest link)
    (room : d < 1003) (low : d ≤ c.items)
    (effect : GoEffect p writerAssert H (child k.old - 72) (opcodeWrites k.old k.vm k.main d)
      cost v.mem t.mem)
    (back : Back v t) (segment : t.fsBase = v.fsBase) (nil : t.regs 0 = 0)
    (size : readLE t.mem (k.vm + 296) 8 = word e) :
    CheckedArrives p t fun u => u.mem = t.mem ∧
      Passed p H I k { c with pos := c.pos + 1, items := e, count := c.count + 1 } u ∧
      Since p H I k cost d before u.mem := by
  obtain ⟨kept, world, script⟩ := h.world_after room effect
  obtain ⟨-, inputs, slots⟩ := h.world.survives room effect
  obtain ⟨pc, top, thread, tls, -, -, -⟩ := h.step.entry
  have header : SliceAt t.mem (k.vm + 288) k.main (word e) (word 1003) := by
    have head := h.step.header
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at head ⊢
    exact ⟨(kept.field 288 8 (by decide) (by decide)).trans head.1, size,
      (kept.field 304 8 (by decide) (by decide)).trans head.2.2⟩
  unfold Back at back
  rw [top, h.step.link, thread] at back
  refine arrives_mono (h.step.done h.world.env h.script call kept ⟨back.pc, back.stack.trans ?_,
    back.thread, segment.trans tls, back.low, back.high⟩ nil header) fun u ⟨mem, after⟩ => ?_
  · bv_omega
  refine ⟨mem, ⟨mem ▸ world, mem ▸ script, after.rebase⟩, mem ▸ ?_⟩
  have first := h.since.mono (least := d) low le_rfl
  have second : Since p H I k cost d v.mem t.mem :=
    ⟨h.world.frame.lifted effect.grown inputs, effect.grown,
      fun off n fits _ gap _ => kept.engine off n fits gap, slots, effect.cached⟩
  simpa using first.trans second

/-- The routine returned an error, and Execute returns it. -/
theorem Entered.failed (h : Entered p H I k c dest link before v) (call : DirectCall byte dest link)
    (room : d < 1003)
    (effect : GoEffect p writerAssert H (child k.old - 72) (opcodeWrites k.old k.vm k.main d)
      cost v.mem t.mem)
    (back : Back v t) (segment : t.fsBase = v.fsBase) (tag : t.regs 0 = btcdAMD64ErrorITabBase)
    (canonical : k.ra.toNat < 2 ^ 47) :
    CheckedArrives p t fun u => u.pc = k.ra ∧ u.regs 4 = child k.old + 440 ∧ u.regs 5 = k.bp ∧
      u.regs 14 = k.g ∧ u.fsBase = k.fs ∧ u.regs 0 = btcdAMD64ErrorITabBase ∧
      u.regs 3 = t.regs 3 ∧ u.mem = t.mem := by
  obtain ⟨kept, -, -⟩ := h.world_after room effect
  obtain ⟨pc, top, thread, tls, -, -, -⟩ := h.step.entry
  unfold Back at back
  rw [top, h.step.link, thread] at back
  refine h.step.failed h.world.env h.script call kept ⟨back.pc, back.stack.trans ?_, back.thread,
    segment.trans tls⟩ tag canonical
  bv_omega

/-- The routine of the opcode starts with its stack area. -/
theorem Entered.enter {slots n : Nat} {code : Array (BitVec 8)}
    (h : Entered p H I k c dest link before v)
    (text : Linked p I v.mem (dest, code)) (canonical : link.toNat < 2 ^ 47)
    (deep : n + 200 ≤ k.depth) (fits : slots ≤ 512) :
    GoEnter p H n slots dest code I v.mem v := by
  obtain ⟨pc, top, thread, tls, lo, hi, -⟩ := h.step.entry
  have f := h.world.opcode.enter (d := n) (top := slots) (by dsimp only; omega) fits
  refine ⟨⟨pc, rfl, rfl, lo, hi⟩, text.2.2, ?_, ?_⟩
  · rw [top, h.step.link]
    exact canonical
  rw [top, thread]
  exact f

end BtcLean.Impl.ISA.X86.Execute
