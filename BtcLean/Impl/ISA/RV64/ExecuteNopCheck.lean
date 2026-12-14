import BtcLean.Impl.ISA.RV64.ExecuteNopStep

/-!
  # The stack limit after each RV64 OP_NOP

  The stack retains the pointer, length and capacity of the initial
  operand, whether it is the nil slice or a numeric item.
  The operation count and stored tokenizer ordinal have advanced.
  Step is about to advance the engine's opcode index.

  Checked claims:
  * A checked OP_NOP call followed by Step's stack test reaches
    the index update with the next cursor, incremented count and
    the original script contents.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- At the index update after k NOPs, the index, ordinal and count
all equal k. The cursor includes the preceding push. -/
def SingletonChecked (live : Word → Prop) (m : Memory)
    (old vm main ra buf len capacity g data : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 240 ∧ t.regs 2 = base old ∧ t.regs 27 = g ∧
  t.regs 5 = vm ∧ SingletonData live m old vm main ra buf len capacity t.mem ∧
  readLE t.mem (vm + 376) 8 = word k ∧ readLE t.mem (vm + 160) 8 = word k ∧
  ScriptView t.mem (vm + 176) data pk (k + 1) ∧
  (readLE t.mem (vm + 208) 4).truncate 32 = BitVec.ofNat 32 k ∧
  readLE t.mem (vm + 248) 8 = 0

/-- At the index update after k NOPs, the index, ordinal and count
all equal k. The cursor includes the preceding empty push. -/
def NopChecked (live : Word → Prop) (m : Memory) (old vm main ra g data : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  SingletonChecked live m old vm main ra 0 0 0 g data pk k t

/-- The next tokenizer call and opcode execution leave the engine's
current index unchanged until the linked Step update. -/
theorem afterNop_index (k : Nat) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (heap : Memory) :
    readLE (afterNopAt k heap old vm) (vm + 160) 8 = readLE heap (vm + 160) 8 := by
  have field : Clear old (vm + 160) 8 := clear.field (by decide)
  obtain ⟨stack, slot⟩ := separate field
  exact (afterNopAt_read k clear frame (by decide) (by decide) _).trans
    ((tokenStores_read slot (DisjointRead.atOffsets vm (by decide)) _ _ _ _).trans
      (stepStores_framed _ _ _ _ _ stack))

/-- The next NOP preserves the stack and passes the aggregate depth
test. Step sees both the updated engine counter and the tokenizer's
actual next cursor and ordinal. -/
theorem SingletonReady.checked {buf len capacity : Word}
    (req : SingletonReady live m old vm main ra buf len capacity (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (result :
      CheckedArrives p t
        (AfterSingletonNop k live m t.mem old vm main ra buf len capacity (r 27)) ∧
      OneResult (stepStores t.mem (base old) vm) (nopToken k t.mem old vm) (vm + 176) (r 10)
        btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase pk (k + 1) 97) :
    ∃ u, CheckedTrace p t u ∧ u.mem = afterNopAt k t.mem old vm ∧
      SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk (k + 1) u := by
  obtain ⟨⟨⟨pc, rs, out⟩, run, returned⟩, published⟩ := result
  obtain ⟨addr, top, thread, success, _, mem, count, data⟩ := returned
  dsimp only at addr top thread success mem count data
  subst pc out
  obtain ⟨_, _, _, _, _, idx, _, ord, _⟩ := req
  obtain ⟨_, view, _, ordinal, _, _, _, _, nil⟩ := published
  rw [ord] at ordinal
  have engine := (returnedFrame h).engine
  have layout := ctx.access.layout
  obtain ⟨saved, _, head, _, alt, _, _, kept⟩ := id data
  have method := images.method.after kept
  have one : readLE (afterNopAt k t.mem old vm) (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using head.2.1
  obtain ⟨u, path, ready, stack, tg, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) engine.1.2.1 engine.2.2.1
      top success saved.2.2.1 one alt
  refine ⟨u, run.trans path, same, ready, stack, tg.trans thread, receiver, ?_⟩
  rw [same]
  refine ⟨data, count, (afterNop_index k clear frame _).trans idx,
    ⟨?_, ?_, ?_, ctx.afterBytes kept⟩, ?_, ?_⟩
  all_goals simp (disch := decide) only [BitVec.add_assoc, afterNopAt_read k clear frame]
  · exact view.basePtr
  · simpa only [BitVec.add_assoc] using view.size
  · simpa only [BitVec.add_assoc] using view.cursor
  · rw [BitVec.add_assoc] at ordinal
    exact ordinal.trans (BitVec.ofNat_add_ofNat k 1)
  rw [BitVec.add_assoc] at nil
  exact nil

/-- After an initial OP_0, a NOP preserves the nil item and reaches
the Step index update with the next cursor and count. -/
theorem NopReady.check (req : NopReady live m old vm main ra (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24)
    (limit : pk.length ≤ 10000) (inside : k + 1 < pk.length)
    (nop : pk[k + 1] = 97) (bound : k < 201) :
    CheckedArrives p t (NopChecked live m old vm main ra (r 27) (r 10) pk (k + 1)) := by
  obtain ⟨u, path, _, data⟩ := SingletonReady.checked req h env images ctx clear frame
    (req.run h env images ctx code dispatch table free clear frame item limit inside nop bound)
  exact ⟨u, path, data⟩

end BtcLean.Impl.ISA.RV64.Execute
