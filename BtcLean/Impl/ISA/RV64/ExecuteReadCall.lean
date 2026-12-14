import BtcLean.Impl.ISA.RV64.ExecuteReadReturn

/-!
  # RV64 Step passes the complete token to executeOpcode

  Next leaves the opcode record and a three-word data slice in the
  tokenizer. The continuation loads those four fields, including the
  pointer and capacity for a push with a zero-length payload.

  Checked claims:
  * The call uses the published opcode, length, pointer and capacity.
  * Every byte passed to executeOpcode agrees with the independent
    reader's payload.
  * The tokenizer ordinal has advanced. The separate engine index
    and count still equal their Step entry values.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- The real call site has loaded the engine, live opcode record and
slice header. The data argument points to all the token's bytes. -/
def ReadCall (heap : Memory) (sp vm g data : Word) (pos cap : Nat)
    (token : Script.Token) (s : State) : Prop :=
  s.pc = btcdRV64ExecuteOpcodeBase ∧ s.regs 1 = btcdRV64EngineStepBase + 214 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = vm ∧
  s.regs 11 = record btcdRV64OpcodesBase token.opcode ∧
  s.regs 12 = sliceBase data pos cap token.opcode ∧ s.regs 13 = word token.data.length ∧
  s.regs 14 = sliceCapacity pos cap token.opcode ∧ s.mem = heap ∧
  ∀ i (hi : i < token.data.length), s.mem (s.regs 12 + word i) = token.data[i].toBitVec

/-- The checked Step continuation passes the actual slice, with
every payload byte supplied by the independent reader. -/
theorem ReadReturn.call (h : ReadReturn m sp vm g data bytes pos cap token rest s)
    (layout : ReadLayout p sp vm g data bytes)
    (mapped : Text.Mapped btcdRV64EngineStepBase btcdRV64EngineStep s.mem) :
    CheckedArrives p s (ReadCall s.mem sp vm g data pos cap token) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, _, top, thread, yes, effects, _, published, ptr, _, size⟩ := h
  dsimp only at addr top thread yes effects published mapped
  subst pc
  have slot := (effects.slots layout.apart).2.1
  obtain ⟨_, _, _, _, opcode, len, bytes⟩ := published
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at opcode len bytes ptr size
  have ex := layout.method
  rv_block mapped
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, slot]
  refine ⟨Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 4 refine ⟨Spend.rvSlot layout.engine layout.align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, thread, rfl, opcode, ptr, len, size, rfl, bytes⟩

/-- The next cursor has advanced by exactly the token size. The
tokenizer ordinal now agrees with the low 32 bits of the opcode
index. The operation count and caller slots keep their values. -/
def ReadPost (m out : Memory) (sp vm data : Word) (bytes : List UInt8)
    (pos cap ordinal count : Nat) (token : Script.Token) (rest : List UInt8) : Prop :=
  bytes.length - rest.length = pos + token.byteSize ∧
  Published m out (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier bytes pos cap token rest ∧
  SliceHeader out (vm + 176) data pos cap token ∧
  (readLE out (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal ∧
  readLE out (vm + 160) 8 = word ordinal ∧ readLE out (vm + 376) 8 = word count ∧
  readLE out (vm + 256) 8 = readLE m (vm + 256) 8 ∧
  readLE out (sp + 0) 8 = btcdRV64ExecuteLoopBase + 40 ∧
  readLE out (sp + 264) 8 = vm ∧ readLE out (sp + 248) 8 = vm + 176 ∧
  ReadEffects m out sp vm

/-- An independent read and the three entry counters determine
the cursor and counters after a successful return to Step. -/
theorem ReadReturn.post (h : ReadReturn m sp vm g data bytes pos cap token rest s)
    (layout : ReadLayout p sp vm g data bytes)
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (previous : (readLE m (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal - 1)
    (index : readLE m (vm + 160) 8 = word ordinal)
    (charged : readLE m (vm + 376) 8 = word count) :
    ReadPost m s.mem sp vm data bytes pos cap ordinal count token rest := by
  obtain ⟨_, _, _, _, _, effects, err, published, header⟩ := h
  obtain ⟨link, receiver, tok⟩ := effects.slots layout.apart
  obtain ⟨idx, ops⟩ := effects.counters layout.apart layout.link
  have ord := published.2.2.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ord err
  refine ⟨?_, published, header, ?_, idx.trans index, ops.trans charged, err,
    link, receiver, tok, effects⟩
  · have length := (Script.Token.read_consumes parsed).2.2.2
    rw [List.length_cons, List.length_drop] at length
    omega
  erw [ord, previous, BitVec.sub_add_cancel]

end BtcLean.Impl.ISA.RV64.Execute
