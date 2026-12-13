import BtcLean.Impl.ISA.X86.EngineWidthOne

/-!
  # Entry to the x86-64 Execute loop

  The caller supplies the returned engine in RAX. The wrapper tests
  the version and debug callback before calling the ordinary loop.
  The loop spills the engine and calls Step.

  Checked claims:
  * The returned engine has version zero and a nil debug callback.
  * Both checked calls save the linked return addresses.
  * The loop reaches Step with the receiver and caller state intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {sp vm fs bp : Word} {r : Nat → Word} {f : Flags}

/-- The constructor left both the script version and debug callback
zero, so Execute takes its ordinary script path. -/
theorem ordinary {live : Word → Prop} {s : State} {pair script len cap main alt : Word}
    (h : NewEngine.Success p live sp fs vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 432) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  open NewEngine in
    simp (disch := decide) only [data.bytes.read, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel,
      stackStores, scriptsModel, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [NewEngine.fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- A store confined to the common frame leaves the next block's
mapped bytes in place. -/
theorem continueFrame {addr base : Word} {post : State → Prop} {code : Array (BitVec 8)}
    (mapped : Mapped base code m) (safe : DisjointRead sp 440 base code.size)
    (frame : Framed m heap sp 440)
    (run : Mapped base code heap → Framed m heap sp 440 →
      CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Check the next block after the current store within the shared stack. -/
scoped macro "x86_execute_store " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply continueFrame $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro image written
     x86_block image))

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- A stack pointer above the guard does not take the unsigned JBE branch. -/
theorem above {a b : Word} (lt : a.toNat < b.toNat) :
    ¬(decide (b.toNat < a.toNat) || b == a) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun h => h.elim (Nat.not_lt_of_ge lt.le) (fun e => Nat.ne_of_gt lt (congrArg _ e))

/-- The wrapper saves the previous base pointer and pushes the address
following the ordinary loop call. -/
def wrapper (m : Memory) (sp bp : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 424) bp) (sp + 408) (btcdAMD64ExecuteBase + 48)

/-- The public wrapper checks its guard, script version and debug
callback and calls the ordinary loop with the same engine. -/
theorem enter (mapped : Mapped btcdAMD64ExecuteBase btcdAMD64Execute m)
    (ex : UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size)
    (safe : DisjointRead sp 440 btcdAMD64ExecuteBase btcdAMD64Execute.size)
    (write : UserSpan p.writable sp 440) (read : UserSpan p.readable vm 440)
    (apart : DisjointRead sp 440 vm 440)
    (version : readLE m (vm + 80) 2 = 0) (callback : readLE m (vm + 432) 8 = 0)
    (top : r 4 = sp + 432) (ptr : r 0 = vm)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 432).toNat) :
    CheckedArrives p ⟨btcdAMD64ExecuteBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase ∧ t.regs 4 = sp + 408 ∧ t.regs 5 = sp + 424 ∧
      t.regs 0 = vm ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = wrapper m sp (r 5)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  rename_i image stored
  simp only [zeroAdd, ptr]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [stored _ _ (apart.field 80 2 (by decide)), version]
  rw [ite_eq_right (by decide)]
  x86_block image
  simp only [zeroAdd, ptr]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [stored _ _ (apart.field 432 8 (by decide)), callback]
  rw [ite_eq_left (by decide)]
  x86_block image
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, ptr,
    rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The loop saves the wrapper's base pointer and the receiver,
then pushes its own return address for Step. -/
def saved (m : Memory) (sp vm bp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (wrapper m sp bp) (sp + 400) (sp + 424))
    (sp + 416) vm) (sp + 376) (btcdAMD64ExecuteLoopBase + 31)

/-- At the first Step call, the two saved links are present and
the engine, goroutine and zero vector have their original values. -/
def AtStep (m : Memory) (sp fs vm bp g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64EngineStepBase ∧ s.regs 4 = sp + 376 ∧ s.regs 5 = sp + 400 ∧
  s.regs 0 = vm ∧ s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.mem = saved m sp vm bp

/-- The loop reaches Step after saving the frame pointer, engine
and return address. -/
theorem firstStep (mapped : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop
      (wrapper m sp bp))
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (safe : DisjointRead sp 440 btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (write : UserSpan p.writable sp 440)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (apart : DisjointRead sp 440 (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 408).toNat)
    (top : r 4 = sp + 408) (frame : r 5 = sp + 424) (ptr : r 0 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64ExecuteLoopBase, r, f, wrapper m sp bp, fs⟩
      (AtStep m sp fs vm bp (r 14)) := by
  have initial : Framed (wrapper m sp bp) (wrapper m sp bp) sp 440 := fun _ _ _ => rfl
  have kept : Framed m (wrapper m sp bp) sp 440 := by
    unfold wrapper
    exact Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [kept _ _ apart, ite_eq_right (above room)]
  x86_block mapped
  simp only [top, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [zeroAdd, ptr, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  x86_execute_store mapped safe write
  rename_i image stored
  x86_block image
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, ptr,
    rfl, rfl, lo, hi, rfl⟩
  dsimp only
  decide

/-- The five writes leave every byte outside the shared stack intact. -/
theorem saved_framed (m : Memory) (sp vm bp : Word) :
    Framed m (saved m sp vm bp) sp 440 := by
  unfold saved wrapper
  iterate 5
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Both saved links and frame pointers and the receiver are present
before the Step prologue. -/
theorem saved_slots (m : Memory) (sp vm bp : Word) :
    let out := saved m sp vm bp
    readLE out (sp + 424) 8 = bp ∧ readLE out (sp + 408) 8 = btcdAMD64ExecuteBase + 48 ∧
    readLE out (sp + 400) 8 = sp + 424 ∧ readLE out (sp + 416) 8 = vm ∧
    readLE out (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31 := by
  simp (disch := decide) only [saved, wrapper, DisjointRead.read_field, Scan.read_eight]
  trivial

end BtcLean.Impl.ISA.X86.Execute
