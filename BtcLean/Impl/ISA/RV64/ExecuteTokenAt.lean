import BtcLean.Impl.ISA.RV64.ExecuteRepeat

/-!
  # An interior width-one token in RV64 Step

  The linked Next proof works at any in-range cursor with a nil
  tokenizer error. Here the caller supplies a script view and the
  previous ordinal. The second opcode uses cursor one and ordinal zero.

  Checked claims:
  * Next returns a one-byte token from the selected live cursor,
    updates the ordinal and returns to Step.
  * Its writes miss all fields outside the saved link and tokenizer.
  * Step calls executeOpcode with the published record and nil data.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Scan (Framed Fresh)

open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}

/-- The tokenizer updates its ordinal, advances the cursor and
publishes a one-byte token after saving the return PC. -/
def tokenStores (heap : Memory) (sp vm : Word) (pos : Nat) (ord : BitVec 32) (op : UInt8) :
    Memory :=
  let entry := storeLE 8 heap (Next.frame sp) (btcdRV64EngineStepBase + 114)
  let advanced := storeLE 4 entry (vm + 176 + 32) (ord.signExtend 64 + 1)
  oneMemory advanced (vm + 176) pos (record btcdRV64OpcodesBase op)

/-- Step receives true with the token published at the given position. -/
def TokenAt (heap : Memory) (sp vm g data : Word) (pk : List UInt8)
    (pos : Nat) (ord : BitVec 32) (op : UInt8) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 114 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧
  t.mem = tokenStores heap sp vm pos ord op ∧
  OneResult heap t.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    pk pos op

/-- The linked tokenizer returns the width-one token at the actual
cursor, with the return PC and original goroutine restored. -/
theorem ToNext.runAt {pos : Nat} {ord : BitVec 32}
    (req : ToNext heap (base old) vm (r 27) t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (keep : Preserved live old 296 m (stepStores heap (base old) vm))
    (view : ScriptView (stepStores heap (base old) vm) (vm + 176) (r 10) pk pos)
    (ordinal : (readLE (stepStores heap (base old) vm) (vm + 176 + 32) 4).truncate 32 = ord)
    (nil : readLE (stepStores heap (base old) vm) (vm + 176 + 72) 8 = 0)
    (inside : pos < pk.length) (limit : pk.length ≤ 10000) :
    Returns p t (TokenAt (stepStores heap (base old) vm) (base old) vm (r 27)
      (r 10) pk pos ord pk[pos]) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, tok, g, mem⟩ := req
  dsimp only at addr link top tok g mem
  subst pc out
  have ready := env.after keep
  have access := nextAccess ctx engine top g tok
  have tables : OutsideTables vm 440 (r 10) pk.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    ⟨engine.apart ctx.backing, engine.apart ctx.pointer, engine.apart ctx.records,
      engine.apart ctx.hits⟩
  have guard := (enough ctx.access.layout.write env.write ctx.room).2.2
  have code := (separate (free _ _ ctx.next.2.2.1 ctx.next.2.2.2)).2
  have obj := (separate clear).2
  obtain ⟨before, u, path, ret, last, addr, _, stack, thread, yes, memory, result⟩ :=
    Next.checked_one rs _ (r 10) pk pos inside (by omega) access (ctx.access.lookup pos inside)
      (by rw [tok]; exact engine.2.1.field 176 88 (by decide)) env.flag (ctx.next.after keep).1
      (by rw [g, top, keep _ _ ctx.guard ctx.apart]; exact guard)
      (by rw [top]; exact code) (by rw [top, tok]; exact obj.field 176 88 (by decide))
      (by rw [link]; decide +kernel) (by rw [tok]; exact view) (ctx.afterTables keep)
      (by rw [top, nextSlot]; exact ctx.access.tables.field 24 8 (by decide))
      (by rw [tok]; exact tables.field 176 88 (by decide))
      (by rw [tok]; exact (engine.apart ctx.next.2.2.1).storeField 176 88 (by decide))
      (by rw [tok]; exact nil)
      (by rw [tok]; exact (engine.apart env.protectedFlag).storeField 176 88 (by decide))
      (by rw [top, nextSlot]; exact ctx.access.flag.storeField 24 8 (by decide))
      ready.disabled (ctx.width pos inside)
  rw [tok] at result
  refine ⟨before, u, path, ret, last, addr.trans link, stack.trans top, thread.trans g, yes,
    ?_, result⟩
  rw [memory]
  simp only [Next.advanced, tok, top, link, ordinal]
  rfl

/-- Writes in Next preserve reads away from its link and receiver. -/
theorem tokenStores_read {sp a : Word} {n : Nat}
    (slot : Apart (Next.frame sp) a n) (obj : DisjointRead (vm + 176) 88 a n)
    (heap : Memory) (pos : Nat) (ord : BitVec 32) (op : UInt8) :
    readLE (tokenStores heap sp vm pos ord op) a n = readLE heap a n :=
  (oneMemory_read obj _ _ _).trans
    (read_advanced slot (obj.storeField 32 4 (by decide)) _ _ _)

/-- The Step continuation loads the published arguments and calls
executeOpcode with its saved receiver and the actual decoded token. -/
theorem TokenAt.call {pos : Nat} {ord : BitVec 32} {sp g data : Word} {op : UInt8}
    (h : TokenAt (stepStores heap sp vm) sp vm g data pk pos ord op t)
    (mapped : Text.Mapped btcdRV64EngineStepBase btcdRV64EngineStep t.mem)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable sp 296) (align : sp.toNat % 8 = 0)
    (engine : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) :
    CheckedArrives p t (OpcodeCall t.mem sp vm g op) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, yes, mem, result⟩ := h
  dsimp only at addr top thread yes mem result mapped
  subst pc
  have slot : readLE out (sp + 264) 8 = vm := by
    rw [mem]
    have tok := (apart.field 176 88 (by decide)).flip
    erw [tokenStores_read ((below sp).field 264 8 (by decide)) (tok.field 264 8 (by decide))]
    simp (disch := decide) only [stepStores, DisjointRead.read_field]
    exact Scan.read_eight ..
  obtain ⟨_, _, _, _, opcode, ptr, len, capacity, _⟩ := result
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at opcode ptr len capacity
  rv_block mapped
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, slot]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  iterate 4 refine ⟨Spend.rvSlot engine aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, thread, rfl, opcode, ptr, len, capacity, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
