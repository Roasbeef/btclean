import BtcLean.Impl.ISA.RV64.ExecuteScriptIndex
import BtcLean.Impl.ISA.X86.ExecuteFrame

/-!
  # The first x86-64 Step call

  The script count and index are fields of the engine produced by
  NewEngine. Both valid indices bypass the error construction and
  reach the tokenizer embedded in that engine.

  Checked claims:
  * Step saves the engine and tokenizer pointers and calls Next.
  * The caller's link and each intermediate link survive these writes.
  * The constructor supplies the script count and initial index.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (ScriptIndex scriptCount scriptCount_first)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine (Clear child StackClear Parsing Success Setup)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {sp vm fs index : Word}
  {r : Nat → Word} {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The first Step saves the previous frame pointer, its receiver,
the tokenizer address and the return address after calling Next. -/
def stepStores (m : Memory) (sp vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 368) (sp + 400))
    (sp + 384) vm) (sp + 360) (vm + 176)) (sp + 120) (btcdAMD64EngineStepBase + 165)

/-- The first Step calls the linked tokenizer on the selected script. -/
def ToNext (m : Memory) (sp fs vm g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64NextBase ∧ s.regs 4 = sp + 120 ∧ s.regs 5 = sp + 368 ∧
  s.regs 0 = vm + 176 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.mem = stepStores m sp vm

/-- With enough stack, every valid script index reaches the
tokenizer call with the correct receiver. -/
theorem callNext (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead sp 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (write : UserSpan p.writable sp 440) (read : UserSpan p.readable vm 440)
    (apart : DisjointRead sp 440 vm 440)
    (idx : readLE m (vm + 152) 8 = index) (count : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (top : r 4 = sp + 376) (bp : r 5 = sp + 400) (ptr : r 0 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 256).toNat) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase, r, f, m, fs⟩ (ToNext m sp fs vm (r 14)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (by exact above room)]
  x86_block mapped
  iterate 2
    simp (config := { failIfUnchanged := false }) only
      [top, bp, ptr, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd]
    x86_execute_store mapped safe write
  rename_i image stored
  simp only [zeroAdd, ptr]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have i := stored (vm + 152) 8 (apart.field 152 8 (by decide))
  have n := stored (vm + 136) 8 (apart.field 136 8 (by decide))
  rw [i, n, idx, count]
  rw [ite_eq_right (by rcases valid with rfl | rfl | rfl <;> decide)]
  x86_block image
  x86_block image
  x86_block image
  simp only [zeroAdd, ptr, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, lo, hi, rfl⟩
  dsimp only
  decide

/-- Only stack slots in the combined frame are updated before Next. -/
theorem stepStores_framed (m : Memory) (sp vm : Word) :
    Framed m (stepStores m sp vm) sp 440 := by
  unfold stepStores
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The stack at the first tokenizer entry holds the incoming
address, three nested links, saved frame pointers and receiver slots. -/
theorem step_slots (m : Memory) (sp vm bp ra : Word) :
    let out := stepStores (saved (incoming m sp ra) sp vm bp) sp vm
    readLE out (sp + 432) 8 = ra ∧ readLE out (sp + 424) 8 = bp ∧
    readLE out (sp + 408) 8 = btcdAMD64ExecuteBase + 48 ∧
    readLE out (sp + 400) 8 = sp + 424 ∧ readLE out (sp + 416) 8 = vm ∧
    readLE out (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31 ∧
    readLE out (sp + 368) 8 = sp + 400 ∧ readLE out (sp + 384) 8 = vm ∧
    readLE out (sp + 360) 8 = vm + 176 ∧
    readLE out (sp + 120) 8 = btcdAMD64EngineStepBase + 165 := by
  simp (disch := decide) only [stepStores, saved, wrapper, incoming, DisjointRead.read_field,
    Scan.read_eight]
  trivial

/-- The caller's fresh link and the next two calls preserve every
read outside the shared stack. -/
theorem beforeStep_framed (m : Memory) (sp vm bp ra : Word) :
    Framed m (saved (incoming m sp ra) sp vm bp) sp 440 :=
  fun a n clear => (saved_framed _ _ _ _ a n clear).trans (incoming_framed _ _ _ a n clear)

/-- On a returned engine Step reads the constructor's script count
and starting index and calls the embedded tokenizer. -/
theorem AtStep.toNext {live : Word → Prop} {s t : State} {pk : List UInt8}
    {old pair script len cap main alt ra : Word}
    (entry : AtStep (incoming s.mem (child old) ra) (child old) fs vm (r 5) (r 14) t)
    (h : Success p live old fs vm pair m r script len cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (image : Loaded live old m btcdAMD64EngineStepBase btcdAMD64EngineStep
      (UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size))
    (free : StackClear live old) (clear : Clear old vm 440) :
    CheckedArrives p t (ToNext (saved (incoming s.mem (child old) ra) (child old) vm (r 5))
      (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, bp, ptr, thread, seg, lo, hi, mem⟩ := entry
  dsimp only at addr top bp ptr thread seg lo hi mem
  subst pc out tls
  obtain ⟨scripts, index, _⟩ := h.headers
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  have count : readLE s.mem (vm + 136) 8 = 2 := by
    simpa [BitVec.add_assoc] using scripts.2.1
  have write : UserSpan p.writable (child old) 440 := region ctx.access.layout.write env.write
  have apart := separate clear
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  have guard := separate (free _ _ ctx.guard ctx.apart)
  have frame := beforeStep_framed s.mem (child old) vm (r 5) ra
  have mapped := frame.mapped safe (image.after data.kept).1
  have idx := (frame _ _ (apart.field 152 8 (by decide))).trans index
  have size := (frame _ _ (apart.field 136 8 (by decide))).trans count
  have valid : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  rw [← thread]
  exact callNext mapped image.2.1 safe write data.engine.1.2.1 apart idx
    (size.trans (scriptCount_first valid).symm) (.first valid) top bp ptr lo hi
    (by rw [thread]; exact ctx.access.guard)
    (by rw [thread, frame _ _ guard, data.kept _ _ ctx.guard ctx.apart]
        exact enough write ctx.room (by decide))

end BtcLean.Impl.ISA.X86.Execute
