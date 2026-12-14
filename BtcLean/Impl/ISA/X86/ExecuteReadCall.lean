import BtcLean.Impl.ISA.X86.ExecuteReadStep

/-!
  # Passing the x86-64 tokenizer result to executeOpcode

  Step reloads the engine and four tokenizer fields after Next returns
  true. The new call replaces the Next link at offset 120. Its payload
  can have an arbitrary length allowed by the successful read.

  Checked claims:
  * The linked call passes the opcode record, pointer, length and
    capacity computed from the original script slice.
  * Each payload byte is readable at its argument address and
    retains the value published by the tokenizer.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- The executeOpcode call receives the engine, selected opcode
record and the three words of the token's data slice. -/
def SliceCall (m : Memory) (sp fs vm g data : Word) (pos cap : Nat)
    (token : Script.Token) (s : State) : Prop :=
  s.pc = btcdAMD64ExecuteOpcodeBase ∧ s.regs 4 = sp + 120 ∧ s.regs 5 = sp + 368 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = vm ∧ s.regs 3 = record btcdAMD64OpcodesBase token.opcode ∧
  s.regs 1 = sliceBase data pos cap token.opcode ∧ s.regs 7 = word token.data.length ∧
  s.regs 6 = sliceCapacity pos cap token.opcode ∧
  s.mem = storeLE 8 m (sp + 120) (btcdAMD64EngineStepBase + 331)

/-- The record names the parsed opcode and the argument slice
exposes every payload byte to the callee. -/
def PayloadAt (p : Permissions) (token : Script.Token) (s : State) : Prop :=
  s.mem (s.regs 3) = token.opcode.toBitVec ∧
  (0 < token.data.length → UserSpan p.readable (s.regs 1) token.data.length) ∧
  ∀ i (hi : i < token.data.length), s.mem (s.regs 1 + word i) = token.data[i].toBitVec

/-- If the token carries any bytes, the slice begins after its length
field and the last byte lies within the represented script. -/
theorem StepToken.bounds (h : StepToken m sp fs vm g data bytes pos cap token rest t)
    (fits : bytes.length ≤ cap) (nonempty : 0 < token.data.length) :
    let start := pos + 1 + Script.Token.lengthFieldSize token.opcode
    sliceBase data pos cap token.opcode = data + word start ∧
    start + token.data.length ≤ bytes.length := by
  obtain ⟨lt, read⟩ := h.parsed
  have wider : Btcd.RiscV.OpcodeTable.width token.opcode ≠ 1 := by
    intro eq
    rw [(Script.Token.read_consumes read).1] at eq
    have one := Btcd.RiscV.OpcodeTable.read_of_width_one _ (bytes.drop (pos + 1)) eq
    have same := (Prod.mk.inj (Option.some.inj (read.symm.trans one))).1
    rw [same] at nonempty
    exact Nat.lt_irrefl _ nonempty
  have size := h.consumed
  rw [Script.Token.byteSize] at size
  refine ⟨?_, by omega⟩
  rw [sliceBase, ite_eq_right wider]
  exact payloadBase_eq (by omega)

/-- Pushing the new return address preserves the live opcode
record and every byte addressed through the argument registers. -/
theorem SliceCall.payload (call : SliceCall t.mem sp fs vm g data pos cap token s)
    (h : StepToken m sp fs vm g data bytes pos cap token rest t)
    (access : StepAccess p sp vm g data bytes) (fits : bytes.length ≤ cap) :
    PayloadAt p token s := by
  obtain ⟨_, _, _, _, _, _, _, _, op, ptr, _, _, pushed⟩ := call
  obtain ⟨_, _, input, _, _, _, body⟩ := h.published
  obtain ⟨lt, _⟩ := h.parsed
  have frame : Scan.Framed t.mem s.mem sp 440 := by
    rw [pushed]
    exact Scan.Framed.write (by decide) (fun _ _ _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · have tables := frame.tables access.tables input.live
    rw [op]
    exact (tables.2 token.opcode).1
  · intro nonempty
    obtain ⟨address, full⟩ := h.bounds fits nonempty
    rw [ptr, address]
    exact (access.lookup pos lt).2.2.1.field _ _ full
  intro i hi
  obtain ⟨address, safe⟩ := h.bounds fits (Nat.zero_lt_of_lt hi)
  rw [ptr, address, frame.byte (access.tables.1.field _ _ safe) hi]
  rw [h.slice.1, address] at body
  exact body i hi

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The linked Step continuation after a successful Next call
enters executeOpcode with the exact record and data arguments. -/
theorem StepToken.call (h : StepToken m sp fs vm g data bytes pos cap token rest t)
    (access : StepAccess p sp vm g data bytes) (fits : bytes.length ≤ cap)
    (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep t.mem) :
    CheckedArrives p t (fun s =>
      SliceCall t.mem sp fs vm g data pos cap token s ∧ PayloadAt p token s) := by
  have run : CheckedArrives p t (SliceCall t.mem sp fs vm g data pos cap token) := by
    obtain ⟨pc, rs, flags, heap, tls⟩ := t
    have slot : readLE heap (sp + 384#64) 8 = vm := (h.frame.slots access.apart).1
    have opcode := h.published.2.2.2.2.1
    obtain ⟨ptr, len, capacity⟩ := h.slice
    obtain ⟨addr, ⟨top, base⟩, ⟨thread, seg, lo, hi⟩, yes, _⟩ := h
    dsimp only at addr top base thread seg lo hi yes mapped opcode ptr len capacity
    subst pc tls
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at opcode ptr len capacity
    have ex := access.step
    x86_block mapped
    rw [yes, ite_eq_left (by decide)]
    x86_block mapped
    simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd, slot]
    refine ⟨Spend.xSlot access.read (by decide), ?_⟩
    iterate 4 refine ⟨Spend.xSlot access.engine (by decide), ?_⟩
    refine ⟨Spend.xSlot access.write (by decide), ?_, _, .refl, rfl, rfl, base, thread, rfl, lo,
      hi, rfl, opcode, ptr, len, capacity, rfl⟩
    dsimp only
    decide
  obtain ⟨initial, u, path, call⟩ := run
  exact ⟨initial, u, path, call, call.payload h access fits⟩

end BtcLean.Impl.ISA.X86.Execute
