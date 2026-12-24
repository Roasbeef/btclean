import BtcLean.Impl.ISA.X86.EvalPayloadSequenceStep
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRead
import BtcLean.Impl.ISA.X86.EvalDupDispatch

/-!
  # An opcode after a push on an x86-64 stack of any depth

  A push appends its payload at +684. The interpreter then tests the stack
  depth, advances its position, reads the next token and dispatches it. The
  stack can hold items from an earlier script.

  Checked claims:
  * Reading an opcode without data keeps the stack and the reader's buffer.
  * The dispatch charges one operation and follows the linked table.
  * The checker, execution data, script start and flag word stay in place.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m out : Memory} {r : Nat → Word}
  {base sp low fs err ret canary array buf data stop cursor checker first : Word}
  {op : UInt8} {tail rest bytes program : List UInt8} {token : Script.Token}
  {n d cap count k : Nat} {items : Items} {s : State}

/-- The four saved arguments survive every change that keeps their words. -/
theorem slots_after (slots : InputSlots m sp first checker r)
    (same : ∀ (off : Word) (j : Nat), 72 ≤ off.toNat → off.toNat + j ≤ 108 →
      (off.toNat + j ≤ 100 ∨ 104 ≤ off.toNat) → readLE out (sp + off) j = readLE m (sp + off) j) :
    InputSlots out sp first checker r := by
  simp (disch := decide) only [InputSlots, same]
  exact slots

/-- After a push the interpreter accepts the depth, advances its position and
reads the next opcode, on a stack with fewer than 1,000 earlier items. -/
theorem Point.next
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (base + 684) cursor n bytes s)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (env : Inputs p live m r base sp low fs err canary data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (ready : SpareReady base sp fs (r 6) d s) (small : d < 1000) (fit : bytes.length ≤ cap)
    (remaining : Suffix data program cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest)) (none : token.data = [])
    (slots : InputSlots s.mem sp first checker r) :
    ∃ t, CheckedTrace p s t ∧
      Point p live r m low sp fs err ret stop array count items buf cap
        (base + 533) (cursor + word token.byteSize) (n + 1) [] t ∧
      t.regs 0 = 1 ∧ readLE t.mem (sp + 180#64) 4 = word token.opcode.toNat ∧
      InputSlots t.mem sp first checker r := by
  obtain ⟨u, check, point, same⟩ := state.check env prog ready small
  obtain ⟨_, view, _⟩ := remaining.ready point.frame prog env object
  obtain ⟨loop, advance, point, step⟩ := point.advance env prog fit view.live
  obtain ⟨endAt, script, nextEnv, reader, safe⟩ := remaining.ready point.frame prog env object
  obtain ⟨_, call, path, args⟩ := point.invoke prog
    (point.frame.mapped prog.ready.text prog.ready.exec env.reserved.image) endAt script reader
  have payload : Output.payload (op :: tail) = [] := by
    rw [Output.payload, Scan.read, parse]
    exact none
  obtain ⟨dest, t, run, site, seg, regs, keep, yes, opcode, iter, fresh, vec⟩ :=
    readToken (response := fun _ => .none) args path
      (nextEnv.extend (fun _ h => .inl (.inl h))) reader script prog.access prog.write safe
      prog.caller.2.1 (prog.ready.exec.2 533 (by decide +kernel)).1 point.storage.reader
      (fun large => by simp [payload] at large) point.regs parse
  have loaded := point.loaded env prog.caller.2.1 path run site seg regs keep iter fresh vec
  obtain ⟨before, way, dec, last⟩ := run
  rw [none] at way loaded
  rw [List.length_nil, ite_eq_left (Nat.zero_le _)] at way
  obtain ⟨rfl, way⟩ := way
  rw [List.length_nil, Nat.max_zero] at loaded
  refine ⟨t, ((check.trans advance).trans (path.trans way)).tail last, loaded, yes, opcode, ?_⟩
  have kept : Kept live low sp loop.mem t.mem :=
    fun _ _ span gap => keep _ _ (span.mono fun _ x => .inl (.inl x))
      (gap.storeField 16 120 (by decide))
  refine slots_after slots fun off j lo hi _ => ?_
  rw [kept.slot env.reserved env.copy.depth off j (by omega) (by omega) (by omega), step, same,
    increment]
  refine DisjointRead.read_store (DisjointRead.atOffsets sp ?_) _ _
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  norm_num
  omega

/-- The dispatch table survives a push and the next read. -/
theorem Point.table {a pc : Word} {code : Array (BitVec 8)}
    (state : Point p live r m low sp fs err ret stop array count items buf cap pc cursor n bytes s)
    (region : Numeric.Outside live low (r 7) a code.size)
    (safe : Numeric.SeparateData r sp err a code.size) (image : Mapped a code m) :
    Mapped a code s.mem := by
  intro i hi
  have eq := (state.frame.prior _ _ (region.field i 1 hi) (safe.1.field i 1 hi)).trans
    (pending_read m (safe.2.field i 1 hi))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  refine Eq.trans ?_ (image i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The first opcode after a push is charged and reaches the handler that the
linked table names. -/
theorem Point.dispatch {i off : Nat}
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (base + 533) cursor n [] s)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (env : Inputs p live m r base sp low fs err canary data k)
    (yes : s.regs 0 = 1) (opcode : readLE s.mem (sp + 180#64) 4 = word (79 + i))
    (limit : i ≤ 107) (lo : 97 ≤ 79 + i) (mask : 79 + i < 126 ∨ 153 < 79 + i)
    (sep : 79 + i ≠ 171) (offset : 1094#64 + jumpOffset i = word off)
    (inside : off < coreAMD64EvalScript.size)
    (region : Numeric.Outside live low (r 7) (base + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (safe : Numeric.SeparateData r sp err (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + word (4 * i)) 4) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + word off ∧ t.fsBase = fs ∧
      Live sp (r 6) t.regs ∧ t.regs 6 = word (79 + i) ∧ t.mem = charge s.mem sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = 1 := by
  have image := state.frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  have empty : Output.Header s.mem (sp + 288#64) buf buf (buf + word cap) := by
    simpa [word] using state.reader.1
  have run := Eval.Dup.routeWithReader (n := 0) (f := s.flags) (fs := s.fsBase) (regs := s.regs)
    limit lo mask sep offset inside image prog.ready.exec prog.access prog.write state.regs.1
    state.regs.2.1 yes state.frame.version state.active opcode empty state.frame.ops
    (by decide) (state.table region safe table) safe.1 read
  rw [← state.site] at run
  obtain ⟨_, t, path, pc, tls, mem, charged, top, bp, script, rsi⟩ := run
  exact ⟨t, path, pc, tls.trans state.tls, ⟨top, bp, script.trans state.regs.2.2⟩, rsi, mem,
      charged⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
