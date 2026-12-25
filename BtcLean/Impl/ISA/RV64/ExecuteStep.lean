import BtcLean.Impl.ISA.RV64.ExecuteScriptIndex
import BtcLean.Impl.ISA.RV64.ExecuteEntry

/-!
  # From the RV64 Step entry to the tokenizer call

  Step reads the index and script count from the returned engine.
  Its frame lies below both saved links of the execution loop and
  wrapper. A valid index bypasses the error construction code.

  Checked claims:
  * With an in-range index and two scripts the linked Step method
    calls Next on the in-engine tokenizer.
  * The call preserves the two caller links and the engine pointer.
  * The constructor supplies the valid index and count used by Step.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {sp vm index ra g : Word} {r : Nat → Word}

/-- The Step link, receiver and tokenizer pointer on its first call. -/
def stepStores (m : Memory) (sp vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) (btcdRV64ExecuteLoopBase + 40))
    (sp + 264) vm) (sp + 248) (vm + 176)

/-- The first Step calls the linked tokenizer on the selected script. -/
def ToNext (m : Memory) (sp vm g : Word) (s : State) : Prop :=
  s.pc = btcdRV64NextBase ∧ s.regs 1 = btcdRV64EngineStepBase + 114 ∧
  s.regs 2 = sp ∧ s.regs 10 = vm + 176 ∧ s.regs 27 = g ∧ s.mem = stepStores m sp vm

/-- With enough stack and two scripts, either valid index reaches
the tokenizer call with the correct receiver. -/
theorem callNext (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440)
    (idx : readLE m (vm + 152) 8 = index) (count : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (link : r 1 = btcdRV64ExecuteLoopBase + 40) (top : r 2 = sp + 256) (ptr : r 10 = vm)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64EngineStepBase, r, m⟩ (ToNext m sp vm (r 27)) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only
      [top, link, ptr, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    rv_execute_store mapped safe write aligned
  rename_i image stored
  rw [ptr]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have i := stored (vm + 152) 8 (apart.field 152 8 (by decide))
  have n := stored (vm + 136) 8 (apart.field 136 8 (by decide))
  rw [i, n, idx, count]
  rw [ite_eq_right (by rcases valid with rfl | rfl | rfl <;> decide)]
  rv_block image
  rv_block image
  rv_block image
  simp only [ptr, BitVec.reduceAdd, store64]
  rv_execute_store mapped safe write aligned
  refine ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, ?_⟩
  simp only [stepStores, ← show store64 = storeLE 8 from rfl, store64_twice,
    BitVec.ofNat_eq_ofNat]

/-- Step leaves all memory outside the common frame unchanged. -/
theorem stepStores_framed (m : Memory) (sp vm : Word) :
    Framed m (stepStores m sp vm) sp 296 := by
  unfold stepStores
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Both caller links, the Step link, both copies of the engine
receiver and the embedded tokenizer pointer are present at Next. -/
theorem step_slots (m : Memory) (sp vm ra : Word) :
    let out := stepStores (saved m sp vm ra) sp vm
    readLE out (sp + 280) 8 = ra ∧ readLE out (sp + 256) 8 = btcdRV64ExecuteBase + 60 ∧
    readLE out (sp + 288) 8 = vm ∧ readLE out (sp + 0) 8 = btcdRV64ExecuteLoopBase + 40 ∧
    readLE out (sp + 264) 8 = vm ∧ readLE out (sp + 248) 8 = vm + 176 := by
  simp (disch := decide) only [stepStores, saved, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- On an engine returned from the width-one path, Step loads the
constructor's index and script count and calls Next on its tokenizer. -/
theorem AtStep.toNext {live : Word → Prop} {s t : State} {old pair script len cap main alt : Word}
    (entry : AtStep s.mem sp vm ra (r 27) t)
    (h : NewEngine.Success p live old vm pair m r script len cap main alt s)
    (image : NewEngine.Loaded live old m btcdRV64EngineStepBase btcdRV64EngineStep
      (TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size))
    (safe : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (clear : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE s.mem (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p t (ToNext (saved s.mem sp vm ra) sp vm (r 27)) := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨addr, link, top, ptr, thread, mem⟩ := entry
  dsimp only at addr link top ptr thread mem
  subst pc heap
  obtain ⟨scripts, index, _⟩ := h.headers
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  have count : readLE s.mem (vm + 136) 8 = 2 := by
    simpa [BitVec.add_assoc] using scripts.2.1
  have frame := saved_framed s.mem sp vm ra
  have mapped := frame.mapped safe (image.after data.kept).1
  have idx := (frame _ _ (apart.field 152 8 (by decide))).trans index
  have size := (frame _ _ (apart.field 136 8 (by decide))).trans count
  have valid : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  rw [← thread]
  exact callNext mapped image.2.1 safe write aligned data.engine.1.2.1 data.engine.2.2.1
    apart idx (size.trans (scriptCount_first valid).symm) (ScriptIndex.first valid) link top ptr
    (by rw [thread]; exact guard)
    (by rw [thread, frame _ _ clear]; exact room)

end BtcLean.Impl.ISA.RV64.Execute
