import BtcLean.Impl.ISA.X86.ExecuteReadAccess
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # A checked token read from x86-64 Step

  The byte cursor, the engine opcode index and the count of non-push
  operations are separate fields. Next increments the tokenizer ordinal
  by one and the byte cursor by the encoded size of the entire token.
  Step has yet to dispatch that opcode or advance its own index.

  Checked claims:
  * Next returns to Step at offset 165 with the opcode record, payload
    length, every payload byte and the exact remaining suffix.
  * The receiver, tokenizer address, caller link and frame pointer
    remain available. The operation count and opcode index are unchanged.
  * A nonempty complete suffix supplies a successful token read at
    Step entry without any assumption on the opcode width.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (ScriptIndex scriptCount scriptCount_first)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t : State}

/-- After Step's prologue, only the embedded tokenizer and three
nested spill slots may change before Next returns. -/
def ReadFrame (m out : Memory) (sp vm : Word) : Prop :=
  ∀ a n, DisjointRead (vm + 176) 88 a n → Apart (sp + 112) a n →
    Apart (sp + 128) a n → Apart (sp + 80) a n →
    readLE out a n = readLE (stepStores m sp vm) a n

/-- Every read separate from the combined frame and the tokenizer
retains its value from Step entry. -/
theorem ReadFrame.kept {a : Word} {n : Nat} (h : ReadFrame m out sp vm)
    (frame : DisjointRead sp 440 a n) (tok : DisjointRead (vm + 176) 88 a n) :
    readLE out a n = readLE m a n :=
  (h _ _ tok (frame.storeField 112 8 (by decide)) (frame.storeField 128 8 (by decide))
    (frame.storeField 80 8 (by decide))).trans (stepStores_framed m sp vm _ _ frame)

/-- The upper caller slots and both saved receiver addresses still
have the values installed by Step's prologue. -/
theorem ReadFrame.upper (h : ReadFrame m out sp vm) (apart : DisjointRead sp 440 vm 440)
    (off : Nat) (fits : off + 8 ≤ 80) :
    readLE out (sp + 360 + word off) 8 = readLE (stepStores m sp vm) (sp + 360 + word off) 8 :=
  h _ _ (((apart.flip.storeField 176 88 (by decide)).field 360 80 (by decide)).field off 8 fits)
    ((show Apart (sp + 112) (sp + 360) 80 from DisjointRead.atOffsets _ (by decide)).field
      off 8 fits)
    ((show Apart (sp + 128) (sp + 360) 80 from DisjointRead.atOffsets _ (by decide)).field
      off 8 fits)
    ((show Apart (sp + 80) (sp + 360) 80 from DisjointRead.atOffsets _ (by decide)).field
      off 8 fits)

/-- The engine pointer and tokenizer pointer can be reloaded and
the caller's frame pointer and incoming link are intact. -/
theorem ReadFrame.slots (h : ReadFrame m out sp vm) (apart : DisjointRead sp 440 vm 440) :
    readLE out (sp + 384) 8 = vm ∧ readLE out (sp + 360) 8 = vm + 176 ∧
    readLE out (sp + 368) 8 = sp + 400 ∧ readLE out (sp + 376) 8 = readLE m (sp + 376) 8 := by
  have upper := h.upper apart
  simp only [BitVec.add_assoc] at upper
  refine ⟨(upper 24 (by decide)).trans ?_, (upper 0 (by decide)).trans ?_,
    (upper 8 (by decide)).trans ?_, (upper 16 (by decide)).trans ?_⟩
  all_goals
    simp (disch := decide) only [word, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, stepStores,
      DisjointRead.read_field, Scan.read_eight]

/-- A successful Next return to Step publishes an entire token,
restores the caller registers and preserves both engine counters. -/
structure StepToken (m : Memory) (sp fs vm g data : Word) (bytes : List UInt8)
    (pos cap : Nat) (token : Script.Token) (rest : List UInt8) (t : State) : Prop where
  /-- Step resumes immediately after the call to Next. -/
  pc : t.pc = btcdAMD64EngineStepBase + 165
  /-- The call restores the stack and frame pointer. -/
  stack : t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368
  /-- The goroutine, thread base and zero register survive. -/
  saved : t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- Next reports success. -/
  yes : t.regs 0 = 1
  /-- The independent reader consumes the opcode at the represented cursor. -/
  parsed : ∃ lt : pos < bytes.length,
    Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)
  /-- The full slice header is available to executeOpcode. -/
  slice : SliceHeader t.mem (vm + 176) data pos cap token
  /-- The measured cursor advances by the full encoded token size. -/
  consumed : bytes.length - rest.length = pos + token.byteSize
  /-- The record and slice belong to the token at the input cursor. -/
  published : Published m t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap token rest
  /-- The second word of the error interface is unchanged. -/
  error : readLE t.mem (vm + 256) 8 = readLE m (vm + 256) 8
  /-- The engine's opcode index has not advanced. -/
  index : readLE t.mem (vm + 160) 8 = readLE m (vm + 160) 8
  /-- The non-push opcode count has not advanced. -/
  count : readLE t.mem (vm + 376) 8 = readLE m (vm + 376) 8
  /-- Unmodified reads include all caller slots and disjoint stack elements. -/
  frame : ReadFrame m t.mem sp vm

private theorem tokenSize (lt : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    bytes.length - rest.length = pos + token.byteSize := by
  have size := (Script.Token.read_consumes parsed).2.2.2
  rw [List.length_cons, List.length_drop] at size
  omega

/-- With a represented successful read, Next returns through its
checked RET to Step and publishes that token and the exact suffix. -/
theorem ToNext.readOfRead (req : ToNext m sp fs vm g s)
    (access : StepAccess p sp vm g data bytes)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat)
    (input : Input m (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Returns p s (StepToken m sp fs vm g data bytes pos cap token rest) := by
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨addr, top, base, tok, thread, seg, lo, hi, mem⟩ := req
  dsimp only at addr top base tok thread seg lo hi mem
  subst pc heap tls
  have h := access.push mapped room input lt bound fits limit top tok thread lo hi
  obtain ⟨before, t, path, ret, last, back, rsp, rbp, tg, same, low, high, yes, kept, err,
    result, slice⟩ := Next.checked_readSlice h flags fs parsed
  have frame : ReadFrame m t.mem sp vm := by
    simp only [Next.Preserves, Next.frame, top, tok, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at kept
    exact kept
  rw [top, stepStores, Scan.read_eight] at back
  rw [top, BitVec.add_assoc] at rsp
  rw [tok, BitVec.add_assoc] at err
  rw [tok] at result slice
  obtain ⟨progress, suffix, ready, ord, restFields⟩ := result
  have unchanged := stepStores_framed m sp vm
  have beforeOrd : readLE (stepStores m sp vm) (vm + 176 + 32) 4 =
      readLE m (vm + 176 + 32) 4 :=
    unchanged _ _ ((access.apart.field 176 88 (by decide)).field 32 4 (by decide))
  rw [beforeOrd] at ord
  refine ⟨before, t, path, ret, last, back, ⟨rsp, rbp.trans base⟩,
    ⟨tg.trans thread, same, low.trans lo, high.trans hi⟩, yes, ⟨lt, parsed⟩, slice,
    tokenSize lt parsed, ⟨progress, suffix, ready, ord, restFields⟩,
    err.trans (unchanged _ _ (access.apart.field 256 8 (by decide))),
    frame.kept (access.apart.field 160 8 (by decide)) (DisjointRead.atOffsets _ (by decide)),
    frame.kept (access.apart.field 376 8 (by decide)) (DisjointRead.atOffsets _ (by decide)),
    frame⟩

variable {index ordinal count : Word} {f : Flags}

/-- With a nonempty complete suffix, Step makes the linked call to
Next. Its checked return advances the byte cursor by the token size,
sets the tokenizer ordinal to the current opcode index and preserves
the independent operation count. -/
theorem readStep (access : StepAccess p sp vm (r 14) data bytes)
    (step : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (top : r 4 = sp + 376) (bp : r 5 = sp + 400) (ptr : r 0 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (idx : readLE m (vm + 152) 8 = index) (scripts : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (input : Input m (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (complete : Spend.Parses (bytes.drop pos))
    (position : readLE m (vm + 160) 8 = ordinal)
    (prior : (readLE m (vm + 208) 4).truncate 32 = ordinal.truncate 32 - 1)
    (charged : readLE m (vm + 376) 8 = count) :
    ∃ token rest, Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest) ∧
      Spend.Parses rest ∧
      CheckedArrives p ⟨btcdAMD64EngineStepBase, r, f, m, fs⟩ (fun s =>
        ToNext m sp fs vm (r 14) s ∧
        Returns p s (fun t =>
          StepToken m sp fs vm (r 14) data bytes pos cap token rest t ∧
          (readLE t.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32 ∧
          readLE t.mem (vm + 160) 8 = ordinal ∧ readLE t.mem (vm + 376) 8 = count)) := by
  obtain ⟨token, rest, parsed, tail⟩ := complete.read lt
  obtain ⟨initial, s, path, req⟩ :=
    callNext (fs := fs) (f := f) step access.step access.stepApart access.write access.engine
      access.apart idx scripts valid top bp ptr lo hi access.guard (enough access.write room
        (by decide))
  obtain ⟨before, t, run, ret, last, result⟩ :=
    req.readOfRead access next room input lt bound fits limit parsed
  refine ⟨token, rest, parsed, tail, initial, s, path, req, before, t, run, ret, last,
    result, ?_, result.index.trans position, result.count.trans charged⟩
  have ord := result.published.2.2.2.1
  rw [BitVec.add_assoc] at ord
  change (readLE t.mem (vm + 208) 4).truncate 32 =
    (readLE m (vm + 208) 4).truncate 32 + 1 at ord
  rw [prior, BitVec.sub_add_cancel] at ord
  exact ord

end BtcLean.Impl.ISA.X86.Execute
