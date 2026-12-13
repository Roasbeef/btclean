import BtcLean.Impl.ISA.RV64.EngineWidthOne

/-!
  # The RV64 Execute wrapper

  The stack region starts at the future Step stack pointer and
  ends immediately below the caller's SP. Execute, its inner loop and
  the first Step reuse the region below the caller's SP.

  Checked claims:
  * An engine returned on the width-one path has version zero and
    no debug callback.
  * The public wrapper calls the ordinary execution loop when the
    stack check succeeds on such an engine.
  * The loop saves the receiver and calls Step with both links intact.
  * The constructor frame excludes a zero caller stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {sp vm : Word} {r : Nat → Word}

/-- The constructor left both the script version and debug callback
zero, so Execute takes its ordinary script path. -/
theorem ordinary {live : Word → Prop} {s : State} {pair script len cap main alt : Word}
    (h : NewEngine.Success p live sp vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 432) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  open NewEngine in
    simp (disch := decide) only [data.bytes.read, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel,
      stackStores, scriptsModel, DisjointRead.read_field]
  unfold NewEngine.assigned
  split <;> simp (disch := decide) only [NewEngine.fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- A store confined to the common frame leaves the next block's
mapped bytes in place. -/
theorem continueFrame {addr base : Word} {post : State → Prop} {code : Array (BitVec 8)}
    (mapped : Mapped base code m) (safe : DisjointRead sp 296 base code.size)
    (frame : Framed m heap sp 296)
    (run : Mapped base code heap → Framed m heap sp 296 →
      CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Check the next linked block after a store to the common frame. -/
scoped macro "rv_execute_store " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply continueFrame $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro image written
     rv_block image))

/-- The wrapper writes its link, checks version and callback and
calls the normal execution loop with the same engine and goroutine. -/
theorem enter (mapped : Mapped btcdRV64ExecuteBase btcdRV64Execute m)
    (ex : TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size)
    (safe : DisjointRead sp 296 btcdRV64ExecuteBase btcdRV64Execute.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440)
    (version : readLE m (vm + 80) 2 = 0) (callback : readLE m (vm + 432) 8 = 0)
    (top : r 2 = sp + 296) (ptr : r 10 = vm)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 296).toNat) :
    CheckedArrives p ⟨btcdRV64ExecuteBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteLoopBase ∧ t.regs 1 = btcdRV64ExecuteBase + 60 ∧
      t.regs 2 = sp + 280 ∧ t.regs 10 = vm ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m (sp + 280) (r 1)) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [top, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  iterate 2
    simp (config := { failIfUnchanged := false }) only
      [top, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    rv_execute_store mapped safe write aligned
  rename_i image stored
  rw [ptr]
  have half : DataAccess p.readable (vm + 80) 2 := by
    have a := (Spend.rvSlot (off := 80) (n := 8) read align (by decide)
      (by decide) (by decide)).1
    exact ⟨by omega, read.field 80 2 (by decide)⟩
  refine ⟨half, ?_⟩
  erw [stored _ _ (apart.field 80 2 (by decide)), version]
  rw [ite_eq_right (by decide)]
  rv_block image
  rw [ptr]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  erw [stored _ _ (apart.field 432 8 (by decide)), callback]
  rw [ite_eq_left (by decide)]
  rv_block image
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, store64_twice ..⟩

/-- The public wrapper and loop save two links and a copy of the
engine pointer before the first Step invocation. -/
def saved (m : Memory) (sp vm ra : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 280) ra) (sp + 256)
    (btcdRV64ExecuteBase + 60)) (sp + 288) vm

/-- At the first Step invocation the receiver is the original engine,
both return links are saved and the goroutine is unchanged. -/
def AtStep (m : Memory) (sp vm ra g : Word) (s : State) : Prop :=
  s.pc = btcdRV64EngineStepBase ∧ s.regs 1 = btcdRV64ExecuteLoopBase + 40 ∧
  s.regs 2 = sp + 256 ∧ s.regs 10 = vm ∧ s.regs 27 = g ∧ s.mem = saved m sp vm ra

/-- The execution loop reaches Step after saving the wrapper's return
link and the engine pointer. -/
theorem firstStep {ra : Word} (mapped : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop
      (storeLE 8 m (sp + 280) ra))
    (ex : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (safe : DisjointRead sp 296 btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (apart : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 280).toNat)
    (link : r 1 = btcdRV64ExecuteBase + 60) (top : r 2 = sp + 280) (ptr : r 10 = vm) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase, r, storeLE 8 m (sp + 280) ra⟩
      (AtStep m sp vm ra (r 27)) := by
  have initial : Framed (storeLE 8 m (sp + 280) ra) (storeLE 8 m (sp + 280) ra) sp 296 :=
    fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  erw [(apart.storeField 280 8 (by decide)).read_store, top,
    ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only
      [top, link, ptr, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    rv_execute_store mapped safe write aligned
  rename_i image stored
  rv_block image
  refine ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, ?_⟩
  simp only [saved, ← show store64 = storeLE 8 from rfl, store64_twice, BitVec.ofNat_eq_ofNat]

/-- The wrapper and loop writes affect only the common stack region. -/
theorem saved_framed (m : Memory) (sp vm ra : Word) :
    Framed m (saved m sp vm ra) sp 296 := by
  unfold saved
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The saved words contain the caller's link, the wrapper's link
and the engine pointer. -/
theorem saved_slots (m : Memory) (sp vm ra : Word) :
    readLE (saved m sp vm ra) (sp + 280) 8 = ra ∧
    readLE (saved m sp vm ra) (sp + 256) 8 = btcdRV64ExecuteBase + 60 ∧
    readLE (saved m sp vm ra) (sp + 288) 8 = vm := by
  simp (disch := decide) only [saved, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- Invoke the public method on the returned receiver with a new
caller link. The constructor supplied the receiver in X10. -/
def invoke (s : State) (ra : Word) : State :=
  ⟨btcdRV64ExecuteBase, put s.regs 1 ra, s.mem⟩

/-- The constructor frame includes bytes above its caller's SP.
Consequently that SP cannot wrap to address zero. -/
theorem caller_nonzero {live : Word → Prop} (env : NewEngine.Setup p live sp m)
    (stack : r 2 = sp + 200) : r 2 ≠ 0 := by
  have fit := env.write.1
  intro eq
  have zero := congrArg BitVec.toNat (stack.symm.trans eq)
  simp only [BitVec.toNat_add, BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at zero
  omega

/-- With a fresh link and sufficient stack the returned engine reaches
the first Step call, preserving all bytes outside the common frame. -/
theorem toStep {live : Word → Prop} {s : State} {old pair script len cap main alt : Word}
    (h : NewEngine.Success p live old vm pair m r script len cap main alt s)
    (wrapper : NewEngine.Loaded live sp m btcdRV64ExecuteBase btcdRV64Execute
      (TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size))
    (loop : NewEngine.Loaded live sp m btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop
      (TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size))
    (wrapperOld : DisjointRead old 296 btcdRV64ExecuteBase btcdRV64Execute.size)
    (loopOld : DisjointRead old 296 btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) (top : r 2 = sp + 296) (caller : r 2 ≠ 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (clear : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE s.mem (r 27 + 16) 8).toNat < (sp + 280).toNat) (ra : Word) :
    CheckedArrives p (invoke s ra) (AtStep s.mem sp vm ra (r 27)) := by
  obtain ⟨version, callback⟩ := ordinary h
  obtain ⟨_, stack, thread, ptr, _, _, _, _, _, data⟩ := h
  have image := data.kept.mapped wrapper.2.2.1 wrapperOld wrapper.1
  have inner := data.kept.mapped loop.2.2.1 loopOld loop.1
  have large : (sp + 280).toNat < (sp + 296).toNat := by
    have fit := write.1
    have nonzero : (sp + 296).toNat ≠ 0 := by
      rw [← top]
      exact fun h => caller (BitVec.eq_of_toNat_eq h)
    simp only [BitVec.toNat_add, BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at nonzero ⊢
    omega
  have g : (put s.regs 1 ra) 27 = r 27 := thread
  obtain ⟨⟨pc, rs, out⟩, trace, addr, link, rsp, engine, goroutine, mem⟩ :=
    enter (r := put s.regs 1 ra) image wrapper.2.1 wrapper.2.2.2 write aligned
      data.engine.1.2.1 data.engine.2.2.1 apart version callback (stack.trans top) ptr
      (by rw [g]; exact guard) (by rw [g]; exact room.trans large)
  dsimp only at addr link rsp engine goroutine mem
  subst pc out
  have loaded := inner.afterStore 8 ra (loop.2.2.2.storeField 280 8 (by decide))
  have tg := goroutine.trans g
  have run := firstStep loaded loop.2.1 loop.2.2.2 write aligned
    (by rw [tg]; exact guard) (by rw [tg]; exact clear) (by rw [tg]; exact room) link rsp engine
  rw [tg] at run
  obtain ⟨t, tail, ok⟩ := run
  exact ⟨t, trace.trans tail, ok⟩

end BtcLean.Impl.ISA.RV64.Execute
