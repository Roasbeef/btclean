import BtcLean.Impl.ISA.X86.ExecuteRepeatZero

/-!
  # Linked x86-64 tokenizer returns on a repeated Step

  Step reuses the tokenizer already embedded in the engine. The
  current script view, live tables and stack layout suffice to call
  Next on a later width-one opcode.

  Checked claims:
  * The linked tokenizer publishes the selected record, a nil data
    slice and the next cursor, then returns true to Step.
  * The caller slots, script selection and first stack element remain
    live through the tokenizer's writes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra buf len capacity index : Word}
  {pos : Nat} {s t : State} {pk : List UInt8}

/-- The spill, ordinal increment and publication stores for a
width-one token at the supplied cursor. -/
def tokenStores (heap : Memory) (sp vm : Word) (pos : Nat) (op : UInt8) : Memory :=
  let entry := storeLE 8 heap (sp + 112) (sp + 368)
  let advanced := storeLE 4 entry (vm + 176 + 32) (readLE heap (vm + 176 + 32) 4 + 1)
  oneMemory advanced (vm + 176) pos (record btcdAMD64OpcodesBase op)

/-- The tokenizer returns to Step with success and the opcode record
for the token at the current cursor. -/
def TokenAt (heap : Memory) (sp fs vm g data : Word) (pk : List UInt8) (pos : Nat) (op : UInt8)
    (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 165 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
  t.mem = tokenStores heap sp vm pos op ∧
  OneResult heap t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    pk pos op

private theorem bpSlot (sp : Word) : sp + 120 - 8 = sp + 112 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- With a represented suffix, the linked Next returns its next
width-one token through the Step link and advances the ordinal. -/
theorem ToNext.readToken
    (req : ToNext heap (child old) fs vm (r 14) t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (keep : Preserved live old 296 m t.mem)
    (view : ScriptView t.mem (vm + 176) (r 0) pk pos)
    (nil : readLE t.mem (vm + 248) 8 = 0)
    (more : pos < pk.length) (limit : pk.length ≤ 10000) :
    Returns p t (TokenAt t.mem (child old) fs vm (r 14) (r 0) pk pos pk[pos]) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, bp, tok, g, seg, lo, hi, mem⟩ := req
  dsimp only at addr top bp tok g seg lo hi mem keep view nil ⊢
  subst pc out tls
  let start := stepStores heap (child old) vm
  have engine := (returnedFrame h).engine
  have ready := env.after keep
  have access := nextAccess ctx engine top g tok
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
    Next.checked_one rs flags start fs (r 0) pk pos more (by omega) access
      (by rw [tok]; exact write.field 176 88 (by decide)) (ctx.access.lookup pos more)
      env.flag (by rw [link]; decide) (ctx.next.after keep).1
      (by rw [g, top, keep _ _ ctx.guard ctx.apart]; exact enough frame ctx.room (by decide))
      (by rw [top, bpSlot]; exact code)
      (by rw [top, bpSlot, tok]; exact obj.field 176 88 (by decide))
      (by rw [tok]; exact view) (ctx.afterTables keep)
      (by rw [top, bpSlot]; exact ctx.access.tables.field 112 8 (by decide))
      (by rw [tok]; exact tables.field 176 88 (by decide))
      (by rw [tok]; exact (engine.apart ctx.next.2.2.1).storeField 176 88 (by decide))
      (by rw [tok, BitVec.add_assoc]; exact nil)
      (by rw [tok]; exact (engine.apart env.protectedFlag).storeField 176 88 (by decide))
      (by rw [top, bpSlot]; exact ctx.access.flag.storeField 112 8 (by decide))
      ready.disabled lo hi
      (by
        rw [tok, top]
        exact ((separate clear).flip.storeField 176 88 (by decide)).field 120 8 (by decide))
      (ctx.width pos more)
  rw [tok] at result
  refine ⟨before, u, path, ret, last, addr.trans link, ?_, base.trans bp, thread.trans g,
    segment, l, high, yes, ?_, result⟩
  · rw [stack, top, BitVec.add_assoc]
    rfl
  rw [memory]
  simp only [Next.advanced, tok, top, bpSlot, bp]
  rfl

/-- Only the tokenizer and the saved frame pointer can change. -/
theorem tokenStores_read {a : Word} {k : Nat}
    (slot : Apart (sp + 112) a k) (obj : DisjointRead (vm + 176) 88 a k)
    (heap : Memory) (pos : Nat) (op : UInt8) :
    readLE (tokenStores heap sp vm pos op) a k = readLE heap a k :=
  (oneMemory_read obj _ _ _).trans
    (read_advanced slot (obj.storeField 32 4 (by decide)) _ _ _)

/-- Preserving the opcode receiver and first main stack element does
not require a fresh engine or an empty input stack. -/
theorem StepData.token (h : StepData live m old vm main bp ra buf len capacity index heap)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (obj : DisjointRead main 24 vm 440)
    (engine : ∀ a k, RV64.Span live a k → DisjointRead vm 440 a k)
    (pos : Nat) (op : UInt8) :
    StepData live m old vm main bp ra buf len capacity index
      (tokenStores heap (child old) vm pos op) := by
  obtain ⟨saved, plain, header, elem, kept⟩ := h
  have apart := separate clear
  have token := apart.flip.storeField 176 88 (by decide)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (away : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (tokenStores heap (child old) vm pos op) (vm + off) n = readLE heap (vm + off) n :=
    tokenStores_read (by simpa using (apart.storeField 112 8 (by decide)).field off.toNat n fits)
      (DisjointRead.atOffsets vm away) _ _ _
  refine ⟨saved.keep ?_, ?_, ?_, ?_, ?_⟩
  · intro off fit
    have slot : Apart (child old + 112) (child old + 368) 72 :=
      DisjointRead.atOffsets _ (by decide)
    exact tokenStores_read (slot.field off 8 fit)
      ((token.field 368 72 (by decide)).field off 8 fit) _ _ _
  · simp (disch := decide) only [Plain, same]
    exact plain
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using header
  · have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
        readLE (tokenStores heap (child old) vm pos op) (main + off) 8 =
          readLE heap (main + off) 8 :=
      tokenStores_read (by simpa using
        (item.flip.storeField 112 8 (by decide)).field off.toNat 8 fits)
        (by simpa using (obj.flip.storeField 176 88 (by decide)).field off.toNat 8 fits) _ _ _
    simp (disch := decide) only [SliceAt, keep]
    exact elem
  intro a k span gap
  exact (tokenStores_read ((separate (free _ _ span gap)).storeField 112 8 (by decide))
    ((engine a k span).storeField 176 88 (by decide)) _ _ _).trans (kept a k span gap)

end BtcLean.Impl.ISA.X86.Execute
