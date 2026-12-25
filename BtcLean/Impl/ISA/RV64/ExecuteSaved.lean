import BtcLean.Impl.ISA.RV64.ExecuteFinish

/-!
  # Recovering the RV64 caller slots across DropN

  The opcode method spills a parameter at Step offset 24. The
  suspended Step link at offset zero and the upper caller slots
  are separate from that spill and the dispatcher frame.

  Checked claims:
  * All three caller links and the two saved engine pointers survive.
  * The runtime preserves the specified parts of the Step frame, engine
    and first main stack item outside the DropN frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State}

/-- Protected ranges used after the call. The helper's own outgoing
argument slots do not need protection. -/
structure DropLive (live protect : Word → Prop) (old vm main : Word) : Prop where
  /-- The runtime keeps the live inputs and images. -/
  original : ∀ x, live x → protect x
  /-- The saved DropN link is live through the conversion. -/
  link : Span protect (dropBase old) 8
  /-- The suspended Step and upper caller slots remain live. -/
  stack : Span protect (base old) 296
  /-- The engine remains live. -/
  engine : Span protect vm 440
  /-- The first stack item remains live. -/
  item : Span protect main 24

/-- The slots that Execute saves before it calls Step. -/
def LoopCalls (m : Memory) (sp vm ra : Word) : Prop :=
  readLE m (sp + 256) 8 = btcdRV64ExecuteBase + 60 ∧
  readLE m (sp + 280) 8 = ra ∧ readLE m (sp + 288) 8 = vm

/-- The live slots at the return from the first opcode. -/
def SavedCalls (m : Memory) (sp vm ra : Word) : Prop :=
  readLE m (sp + 0) 8 = btcdRV64ExecuteLoopBase + 40 ∧
  readLE m (sp + 256) 8 = btcdRV64ExecuteBase + 60 ∧
  readLE m (sp + 264) 8 = vm ∧ readLE m (sp + 280) 8 = ra ∧ readLE m (sp + 288) 8 = vm

/-- Each slot used after DropN is separate from the opcode spill
and all the other writes after the call to Next. -/
theorem beforeDrop_slot {off : Word} (clear : Clear old vm 440) (item : Clear old main 24)
    (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) (m : Memory) (ra : Word) :
    readLE (beforeDrop m old vm main ra) (base old + off) 8 =
      readLE (stepStores (saved m (base old) vm ra) (base old) vm) (base old + off) 8 := by
  have fits : off.toNat + 8 ≤ 296 := by
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have outside : DisjointRead vm 440 (base old + off) 8 := by
    simpa using (separate clear).1.flip.field off.toNat 8 fits
  have mainSlot : DisjointRead main 24 (base old + off) 8 := by
    simpa using (separate item).1.flip.field off.toNat 8 fits
  have spill : DisjointRead (opcodeBase old + 96) 8 (base old + off) 8 := by
    unfold opcodeBase base
    rw [BitVec.add_assoc, BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have caller : DisjointRead (opcodeBase old + 0) 8 (base old + off) 8 := by
    unfold opcodeBase base
    rw [BitVec.add_assoc, BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have args : DisjointRead (dispatchBase old) 136 (base old + off) 8 := by
    unfold dispatchBase base
    rw [BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have slot : Apart (Next.frame (base old)) (base old + off) 8 := by
    simpa using (below (base old)).field off.toNat 8 fits
  exact ((outside.storeField 160 8 (by decide)).read_store _ _).trans
    ((pushedZero_read (outside.storeField 296 8 (by decide)) mainSlot _).trans
      ((zeroFrame_framed _ _ _ _ _ _ _ args).trans ((spill.read_store _ _).trans
        ((caller.read_store _ _).trans (afterNext_read slot (outside.storeField 176 88
          (by decide)) _ _)))))

/-- Immediately before DropN the Step link, wrapper link, outer
return address and both copies of the receiver are present. -/
theorem beforeDrop_saved (clear : Clear old vm 440) (item : Clear old main 24)
    (m : Memory) (ra : Word) :
    SavedCalls (beforeDrop m old vm main ra) (base old) vm ra := by
  simp (disch := decide) only [SavedCalls, beforeDrop_slot clear item]
  obtain ⟨outer, wrapper, receiver, loop, ptr, _⟩ := step_slots m (base old) vm ra
  exact ⟨loop, wrapper, ptr, outer, receiver⟩

/-- The complete Step frame is untouched by DropN and the conversion. -/
theorem Dropped.stack (h : Dropped protect heap (dropBase old) g t)
    (regions : DropLive live protect old vm main) {off : Word} {n : Nat}
    (fits : off.toNat + n ≤ 296) :
    readLE t.mem (base old + off) n = readLE heap (base old + off) n := by
  have sep : DisjointRead (dropBase old) 56 (base old) 296 := by
    intro j hj
    rw [← drop_top, BitVec.add_assoc, BitVec.add_comm (dropBase old), BitVec.add_sub_cancel]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change 56 ≤ (56 + j % 2 ^ 64) % 2 ^ 64
    omega
  apply h.2.2.2.2.2.2.2
  · simpa using regions.stack.field off.toNat n fits
  simpa using sep.field off.toNat n fits

/-- The three saved links and receiver copies survive the runtime call. -/
theorem Dropped.saved (h : Dropped protect (beforeDrop heap old vm main ra) (dropBase old) g t)
    (regions : DropLive live protect old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24) :
    SavedCalls t.mem (base old) vm ra := by
  simp (disch := decide) only [SavedCalls, h.stack regions]
  exact beforeDrop_saved clear item heap ra

/-- An engine field wholly inside the original allocation is
unchanged by the drop and conversion. -/
theorem Dropped.engine (h : Dropped protect heap (dropBase old) g t)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    {off : Word} {n : Nat} (fits : off.toNat + n ≤ 440) :
    readLE t.mem (vm + off) n = readLE heap (vm + off) n := by
  apply h.2.2.2.2.2.2.2
  · simpa using regions.engine.field off.toNat n fits
  exact (clear.field fits).2.1.storeField 72 56 (by decide)

/-- The first main stack item survives the call. -/
theorem Dropped.item (h : Dropped protect heap (dropBase old) g t)
    (regions : DropLive live protect old vm main) (clear : Clear old main 24)
    {off : Word} {n : Nat} (fits : off.toNat + n ≤ 24) :
    readLE t.mem (main + off) n = readLE heap (main + off) n := by
  apply h.2.2.2.2.2.2.2
  · simpa using regions.item.field off.toNat n fits
  exact (clear.field fits).2.1.storeField 72 56 (by decide)

/-- A live input outside the original caller frame has the same
value after the drop as before the constructor. -/
theorem Dropped.kept (req : Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) g t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : DispatchStack p live old vm main)
    (regions : DropLive live protect old vm main) : Preserved live old 296 m t.mem := by
  intro a n alive outside
  have safe := (free a n alive outside).2.1.storeField 72 56 (by decide)
  exact (req.2.2.2.2.2.2.2 a n (alive.mono regions.original) safe).trans
    (beforeDrop_kept h free frame ra a n alive outside)

end BtcLean.Impl.ISA.RV64.Execute
