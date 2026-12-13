import BtcLean.Impl.ISA.X86.ExecuteInvoke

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

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Scan (Framed Fresh)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}

/-- The three prologues leave the original tokenizer fields unchanged. -/
theorem freshAtNext (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    Fresh (stepStores (saved (incoming s.mem (child old) ra) (child old) vm (r 5)) (child old) vm)
      (vm + 176) (r 0) (r 3) (r 1) := by
  have frame := prefix_framed s.mem (child old) vm (r 5) ra
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE (stepStores (saved (incoming s.mem (child old) ra) (child old) vm (r 5))
        (child old) vm) (vm + off) n = readLE s.mem (vm + off) n :=
    frame _ _ (by simpa using (separate clear).field off.toNat n fits)
  simp (disch := decide) only [Fresh, BitVec.add_assoc, keep]
  simpa only [Fresh, BitVec.add_assoc, ite_true, eq_self] using h.fresh

private theorem bpSlot (sp : Word) : sp + 120 - 8 = sp + 112 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The constructor's nested parser stack and the engine allocation
supply all memory permissions required by the first call to Next. -/
theorem nextAccess (ctx : Parsing p live m old (r 14) (r 0) pk)
    (engine : Allocated p live old vm 440) {rs : Nat → Word}
    (top : rs 4 = child old + 120) (g : rs 14 = r 14) (tok : rs 0 = vm + 176) :
    Next.EntryAccess p rs := by
  have layout := ctx.access.layout
  have read : UserSpan p.readable vm 440 := engine.1.2.1
  refine ⟨layout.next, by rw [g]; exact ctx.access.guard, ?_, ?_, ?_, ?_⟩
  · rw [top, bpSlot]
    exact layout.write.field 112 8 (by decide)
  · rw [top, bpSlot]
    exact layout.read.field 112 8 (by decide)
  · rw [top]
    exact layout.read.field 120 8 (by decide)
  rw [tok]
  exact read.field 176 88 (by decide)

/-- The first call saves BP, sets the ordinal to zero, advances the
cursor and publishes the opcode record with an empty data slice. -/
def afterNext (heap : Memory) (sp vm : Word) (op : UInt8) : Memory :=
  let entry := storeLE 8 heap (sp + 112) (sp + 368)
  let advanced := storeLE 4 entry (vm + 176 + 32) (readLE heap (vm + 176 + 32) 4 + 1)
  oneMemory advanced (vm + 176) 0 (record btcdAMD64OpcodesBase op)

/-- The tokenizer returns to Step with success and the opcode record
for the first token. -/
def FirstToken (heap : Memory) (sp fs vm g data : Word) (pk : List UInt8) (op : UInt8)
    (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 165 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
  t.mem = afterNext heap sp vm op ∧
  OneResult heap t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    pk 0 op

/-- For an empty scriptSig and a nonempty bounded width-one scriptPubKey,
the first linked tokenizer call returns its first token to Step. -/
theorem ToNext.run
    (req : ToNext (saved (incoming s.mem (child old) ra) (child old) vm (r 5))
      (child old) fs vm (r 14) t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (size : r 3 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000) :
    Returns p t (FirstToken
      (stepStores (saved (incoming s.mem (child old) ra) (child old) vm (r 5)) (child old) vm)
      (child old) fs vm (r 14) (r 0) pk pk[0]) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, bp, tok, g, seg, lo, hi, mem⟩ := req
  dsimp only at addr top bp tok g seg lo hi mem
  subst pc out tls
  have data := returnedFrame h
  have engine := data.engine
  have keep := prefix_kept free data.kept vm (r 5) ra
  have ready := env.after keep
  have access := nextAccess ctx engine top g tok
  have fresh := freshAtNext h clear ra
  obtain ⟨ptr, len, _, cursor, ordinal, nil, _⟩ := fresh
  let start := stepStores (saved (incoming s.mem (child old) ra) (child old) vm (r 5))
    (child old) vm
  have view : ScriptView start (vm + 176) (r 0) pk 0 :=
    ⟨ptr, len.trans size, by rw [cursor]; rfl, ctx.afterBytes keep⟩
  have tables : OutsideTables vm 440 (r 0) pk.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    ⟨engine.apart ctx.backing, engine.apart ctx.pointer, engine.apart ctx.records,
      engine.apart ctx.hits⟩
  have write : UserSpan p.writable vm 440 := engine.2.1
  have frame : UserSpan p.writable (child old) 440 := region ctx.access.layout.write env.write
  have link : readLE start (rs 4) 8 = btcdAMD64EngineStepBase + 165 := by
    rw [top]
    exact Scan.read_eight ..
  have obj := (separate clear).storeField 112 8 (by decide)
  have code := (separate (free _ _ ctx.next.2.2.1 ctx.next.2.2.2)).storeField 112 8 (by decide)
  obtain ⟨before, u, path, ret, last, addr, stack, base, thread, segment, l, high, yes,
    memory, result⟩ :=
    Next.checked_one rs flags start fs (r 0) pk 0 pos (by omega) access
      (by rw [tok]; exact write.field 176 88 (by decide)) (ctx.access.lookup 0 pos)
      env.flag (by rw [link]; decide) (ctx.next.after keep).1
      (by rw [g, top, keep _ _ ctx.guard ctx.apart]; exact enough frame ctx.room (by decide))
      (by rw [top, bpSlot]; exact code)
      (by rw [top, bpSlot, tok]; exact obj.field 176 88 (by decide))
      (by rw [tok]; exact view) (ctx.afterTables keep)
      (by rw [top, bpSlot]; exact ctx.access.tables.field 112 8 (by decide))
      (by rw [tok]; exact tables.field 176 88 (by decide))
      (by rw [tok]; exact (engine.apart ctx.next.2.2.1).storeField 176 88 (by decide))
      (by rw [tok]; exact nil)
      (by rw [tok]; exact (engine.apart env.protectedFlag).storeField 176 88 (by decide))
      (by rw [top, bpSlot]; exact ctx.access.flag.storeField 112 8 (by decide))
      ready.disabled lo hi
      (by
        rw [tok, top]
        exact ((separate clear).flip.storeField 176 88 (by decide)).field 120 8 (by decide))
      (ctx.width 0 pos)
  rw [tok] at result
  refine ⟨before, u, path, ret, last, addr.trans link, ?_, base.trans bp, thread.trans g,
    segment, l, high, yes, ?_, result⟩
  · rw [stack, top, BitVec.add_assoc]
    rfl
  rw [memory]
  simp only [Next.advanced, tok, top, bpSlot, bp]
  rfl

/-- Incrementing the freshly initialized ordinal produces ordinal
zero in the returned tokenizer. -/
theorem FirstToken.ordinal {sp g data len capacity : Word} {op : UInt8}
    (h : FirstToken heap sp fs vm g data pk op t)
    (fresh : Fresh heap (vm + 176) data len capacity) :
    (readLE t.mem (vm + 176 + 32) 4).truncate 32 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ord, _⟩ := h
  rw [ord, fresh.2.2.2.2.1]
  decide

/-- The first tokenizer call preserves every read outside the
receiver and its saved base pointer. -/
theorem afterNext_read {sp a : Word} {n : Nat}
    (slot : Apart (sp + 112) a n) (obj : DisjointRead (vm + 176) 88 a n)
    (heap : Memory) (op : UInt8) :
    readLE (afterNext heap sp vm op) a n = readLE heap a n :=
  (oneMemory_read obj _ _ _).trans
    (read_advanced slot (obj.storeField 32 4 (by decide)) _ _ _)

/-- The nested tokenizer call retains the saved Step receiver. -/
theorem afterNext_receiver {sp : Word} (apart : DisjointRead sp 440 vm 440)
    (m : Memory) (bp ra : Word) (op : UInt8) :
    readLE (afterNext (stepStores (saved (incoming m sp ra) sp vm bp) sp vm) sp vm op)
      (sp + 384) 8 = vm := by
  have tok := (apart.field 176 88 (by decide)).flip
  have slot : Apart (sp + 112) (sp + 384) 8 := DisjointRead.atOffsets _ (by decide)
  exact (afterNext_read slot (tok.field 384 8 (by decide)) _ _).trans
    (step_slots m sp vm bp ra).2.2.2.2.2.2.2.1

/-- The opcode call receives the engine, its live opcode record and
a nil payload. The return address replaces the prior link to Next. -/
def OpcodeCall (heap : Memory) (sp fs vm g : Word) (op : UInt8) (t : State) : Prop :=
  t.pc = btcdAMD64ExecuteOpcodeBase ∧ t.regs 4 = sp + 120 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = vm ∧ t.regs 3 = record btcdAMD64OpcodesBase op ∧
  t.regs 1 = 0 ∧ t.regs 7 = 0 ∧ t.regs 6 = 0 ∧
  t.mem = storeLE 8 heap (sp + 120) (btcdAMD64EngineStepBase + 331)

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- Step branches on Next's successful return, reloads the receiver
and calls executeOpcode with the published fields. -/
theorem FirstToken.call {sp g data bp : Word} {op : UInt8}
    (h : FirstToken (stepStores (saved (incoming heap sp ra) sp vm bp) sp vm)
      sp fs vm g data pk op t)
    (mapped : BtcLean.Impl.Btcd.RiscV.Text.Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep t.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable sp 440) (write : UserSpan p.writable sp 440)
    (engine : UserSpan p.readable vm 440) (apart : DisjointRead sp 440 vm 440) :
    CheckedArrives p t (OpcodeCall t.mem sp fs vm g op) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, yes, mem, result⟩ := h
  dsimp only at addr top base thread seg lo hi yes mem result mapped
  subst pc tls
  have slot : readLE out (sp + 384#64) 8 = vm := by
    rw [mem]
    exact afterNext_receiver apart heap bp ra op
  obtain ⟨_, _, _, _, opcode, ptr, len, capacity, _⟩ := result
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at opcode ptr len capacity
  x86_block mapped
  rw [yes, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, slot]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  iterate 4 refine ⟨Spend.xSlot engine (by decide), ?_⟩
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, base, thread, rfl, lo, hi,
    rfl, opcode, ptr, len, capacity, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
