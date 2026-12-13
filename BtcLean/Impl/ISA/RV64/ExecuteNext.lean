import BtcLean.Impl.ISA.RV64.ExecuteInvoke

/-!
  # The first linked tokenizer return in Step

  For an empty unlocking script, the selected script is the locking
  script. The constructor's fresh tokenizer and original live tables
  supply the lookup inputs. The nested return link is stored in the
  former parser frame.

  Checked claims:
  * The execution prefix preserves the selected slice and nil error.
  * A first width-one opcode advances the tokenizer to cursor one and
    ordinal zero, returning its live record and an empty payload.
  * The linked Step continuation loads that record and the empty
    payload into the argument registers for executeOpcode.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Scan (Framed Fresh)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}

/-- The three prologues leave the original tokenizer fields unchanged. -/
theorem freshAtNext (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    Fresh (stepStores (saved s.mem (base old) vm ra) (base old) vm)
      (vm + 176) (r 10) (r 11) (r 12) := by
  have frame := prefix_framed s.mem (base old) vm ra
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE (stepStores (saved s.mem (base old) vm ra) (base old) vm) (vm + off) n =
        readLE s.mem (vm + off) n :=
    frame _ _ (by simpa using (separate clear).1.field off.toNat n fits)
  simp (disch := decide) only [Fresh, BitVec.add_assoc, keep]
  simpa only [Fresh, BitVec.add_assoc, ite_true, eq_self] using h.fresh

/-- The first tokenizer call in Step has all required permission
checks from the old parser and the constructor's engine allocation. -/
theorem nextAccess (ctx : Parsing p live m old (r 27) (r 10) pk)
    (engine : Allocated p live old vm 440) {rs : Nat → Word}
    (top : rs 2 = base old) (g : rs 27 = r 27) (tok : rs 10 = vm + 176) :
    Next.EntryAccess p rs := by
  have layout := ctx.access.layout
  refine ⟨layout.next, by rw [g]; exact ctx.access.guard, ?_, ?_, ?_, ?_⟩
  · rw [top, nextSlot]
    exact Spend.rvSlot layout.write layout.aligned (by decide) (by decide) (by decide)
  · rw [top, nextSlot]
    exact Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide)
  · rw [tok]
    exact engine.1.2.1.field 176 88 (by decide)
  rw [tok]
  exact (Spend.rvSlot (n := 8) engine.1.2.1 engine.2.2.1 (by decide) (by decide) (by decide)).1

/-- The call stores its link and the new ordinal, advances the cursor
and publishes the live opcode record with an empty data slice. -/
def afterNext (heap : Memory) (sp vm : Word) (op : UInt8) : Memory :=
  let entry := storeLE 8 heap (Next.frame sp) (btcdRV64EngineStepBase + 114)
  let advanced := storeLE 4 entry (vm + 176 + 32) 0
  oneMemory advanced (vm + 176) 0 (record btcdRV64OpcodesBase op)

/-- The first call returns to Step with success, the same SP and
goroutine, and all tokenizer result fields for the selected opcode. -/
def FirstToken (heap : Memory) (sp vm g data : Word) (pk : List UInt8) (op : UInt8)
    (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 114 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧
  t.mem = afterNext heap sp vm op ∧
  OneResult heap t.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    pk 0 op

/-- For an empty scriptSig and a nonempty bounded width-one scriptPubKey,
the first linked tokenizer call returns its first token to Step. -/
theorem ToNext.run (req : ToNext (saved s.mem (base old) vm ra) (base old) vm (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (size : r 11 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000) :
    Returns p t (FirstToken (stepStores (saved s.mem (base old) vm ra) (base old) vm)
      (base old) vm (r 27) (r 10) pk pk[0]) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, tok, g, mem⟩ := req
  dsimp only at addr link top tok g mem
  subst pc out
  have data := returnedFrame h
  have engine := data.engine
  have keep := prefix_kept free data.kept vm ra
  have ready := env.after keep
  have access := nextAccess ctx engine top g tok
  have fresh := freshAtNext h clear ra
  obtain ⟨ptr, len, _, cursor, ordinal, nil, _⟩ := fresh
  have view : ScriptView (stepStores (saved s.mem (base old) vm ra) (base old) vm)
      (vm + 176) (r 10) pk 0 :=
    ⟨ptr, len.trans size, by rw [cursor]; rfl, ctx.afterBytes keep⟩
  have tables : OutsideTables vm 440 (r 10) pk.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    ⟨engine.apart ctx.backing, engine.apart ctx.pointer, engine.apart ctx.records,
      engine.apart ctx.hits⟩
  have guard := (enough ctx.access.layout.write env.write ctx.room).2.2
  have code := (separate (free _ _ ctx.next.2.2.1 ctx.next.2.2.2)).2
  have obj := (separate clear).2
  obtain ⟨before, u, path, ret, last, addr, _, stack, thread, yes, memory, result⟩ :=
    Next.checked_one rs _ (r 10) pk 0 pos (by omega) access (ctx.access.lookup 0 pos)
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
      ready.disabled (ctx.width 0 pos)
  rw [tok] at result
  refine ⟨before, u, path, ret, last, addr.trans link, stack.trans top, thread.trans g, yes,
    ?_, result⟩
  rw [memory]
  simp only [Next.advanced, tok, top, link, ordinal]
  rfl

/-- Every read disjoint from the tokenizer and its saved link
survives the first successful Next call. -/
theorem afterNext_read {sp a : Word} {n : Nat}
    (slot : Apart (Next.frame sp) a n) (obj : DisjointRead (vm + 176) 88 a n)
    (heap : Memory) (op : UInt8) :
    readLE (afterNext heap sp vm op) a n = readLE heap a n :=
  (oneMemory_read obj _ _ _).trans
    (read_advanced slot (obj.storeField 32 4 (by decide)) _ _ _)

/-- The nested tokenizer link is below the execution frame. -/
theorem below (sp : Word) : Apart (Next.frame sp) sp 296 := by
  intro j hj
  unfold Next.frame
  rw [BitVec.add_comm sp, ← BitVec.sub_sub, BitVec.add_sub_cancel]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 8 ≤ (2 ^ 64 - 18446744073709551512 + j % 2 ^ 64) % 2 ^ 64
  omega

/-- The nested tokenizer call retains the saved Step receiver. -/
theorem afterNext_receiver {sp : Word} (apart : DisjointRead sp 296 vm 440)
    (m : Memory) (ra : Word) (op : UInt8) :
    readLE (afterNext (stepStores (saved m sp vm ra) sp vm) sp vm op) (sp + 264) 8 = vm := by
  have tok := (apart.field 176 88 (by decide)).flip
  exact (afterNext_read ((below sp).field 264 8 (by decide)) (tok.field 264 8 (by decide))
    _ _).trans (step_slots m sp vm ra).2.2.2.2.1

/-- The first opcode call receives the actual engine, the pointer
to its live opcode record and a nil three-word payload. -/
def OpcodeCall (heap : Memory) (sp vm g : Word) (op : UInt8) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteOpcodeBase ∧ t.regs 1 = btcdRV64EngineStepBase + 214 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧
  t.regs 11 = record btcdRV64OpcodesBase op ∧
  t.regs 12 = 0 ∧ t.regs 13 = 0 ∧ t.regs 14 = 0 ∧ t.mem = heap

/-- The linked Step continuation branches on Next's successful return,
reloads the receiver and calls executeOpcode with the published fields. -/
theorem FirstToken.call {sp g data : Word} {op : UInt8}
    (h : FirstToken (stepStores (saved heap sp vm ra) sp vm) sp vm g data pk op t)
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
    exact afterNext_receiver apart heap ra op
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
