import BtcLean.Impl.ISA.X86.ExecuteFinish

/-!
  # Live frames across the first x86-64 DropN call

  The first 152 bytes of the shared frame include the dispatcher,
  the opcode spill and the DropN writes. The caller slots used by
  Step and the two outer returns start at byte 368.

  Checked claims:
  * The saved receivers, base pointers and links survive the first
    opcode and the DropN call.
  * Protected engine fields, the first item and live inputs survive
    outside the local writes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (pushedZero_read)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {old sp fs vm bp ra main g : Word} {t : State}

/-- These are the areas needed after the conversion. The conversion
may use its own argument slots below the saved base pointer. -/
structure DropLive (live protect : Word → Prop) (old vm main : Word) : Prop where
  /-- The original images and data remain protected. -/
  original : ∀ x, live x → protect x
  /-- The DropN base pointer and link remain live. -/
  link : Span protect (child old + 112) 16
  /-- The saved Step and caller slots remain live. -/
  stack : Span protect (child old + 368) 72
  /-- The engine remains live. -/
  engine : Span protect vm 440
  /-- The first main stack item remains live. -/
  item : Span protect main 24

/-- The saved outer links, base pointers and receivers that Step and
its callers still use after the first opcode returns. -/
def SavedCalls (m : Memory) (sp vm bp ra : Word) : Prop :=
  readLE m (sp + 432) 8 = ra ∧ readLE m (sp + 424) 8 = bp ∧
  readLE m (sp + 408) 8 = btcdAMD64ExecuteBase + 48 ∧
  readLE m (sp + 400) 8 = sp + 424 ∧ readLE m (sp + 416) 8 = vm ∧
  readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31 ∧
  readLE m (sp + 368) 8 = sp + 400 ∧ readLE m (sp + 384) 8 = vm

/-- Preserving the upper 72 bytes preserves every saved caller slot. -/
theorem SavedCalls.keep (h : SavedCalls m sp vm bp ra)
    (same : ∀ off : Nat, off + 8 ≤ 72 →
      readLE heap (sp + 368 + BitVec.ofNat 64 off) 8 =
        readLE m (sp + 368 + BitVec.ofNat 64 off) 8) :
    SavedCalls heap sp vm bp ra := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  have slot (off : Nat) (fits : off + 8 ≤ 72) := same off fits
  simp only [BitVec.add_assoc] at slot
  exact ⟨(slot 64 (by decide)).trans a, (slot 56 (by decide)).trans b,
    (slot 40 (by decide)).trans c, (slot 32 (by decide)).trans d,
    (slot 48 (by decide)).trans e, (slot 8 (by decide)).trans f,
    (slot 0 (by decide)).trans g, (slot 16 (by decide)).trans i⟩

/-- Any stores confined to the engine leave the saved caller slots intact. -/
theorem SavedCalls.engine (h : SavedCalls m sp vm bp ra)
    (apart : DisjointRead sp 440 vm 440) (frame : Framed m heap vm 440) :
    SavedCalls heap sp vm bp ra :=
  h.keep fun off fits => frame _ _ ((apart.flip.field 368 72 (by decide)).field off 8 fits)

/-- The initial dispatcher prologue and opcode call write below the
saved caller slots and leave the receiver and links intact. -/
theorem handler_saved (apart : DisjointRead sp 440 vm 440) (m : Memory) (bp ra : Word)
    (op : UInt8) : SavedCalls (handlerMemory m sp vm bp ra op) sp vm bp ra := by
  have initial : SavedCalls (stepStores (saved (incoming m sp ra) sp vm bp) sp vm)
      sp vm bp ra := by
    obtain ⟨a, b, c, d, e, f, g, i, _⟩ := step_slots m sp vm bp ra
    exact ⟨a, b, c, d, e, f, g, i⟩
  have frame : Framed (tokenMemory m sp vm bp ra op) (handlerMemory m sp vm bp ra op)
      sp 152 := by
    unfold handlerMemory jumpStores dispatchMemory checkMemory opcodeStores opcodeMemory
    iterate 9
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  have low : DisjointRead sp 152 (sp + 368) 72 := by
    have sep : DisjointRead (sp + 0) 152 (sp + 368) 72 := DisjointRead.atOffsets sp (by decide)
    simpa using sep
  have tok := (apart.flip.storeField 176 88 (by decide)).field 368 72 (by decide)
  apply initial.keep
  intro off fits
  have slot := low.field off 8 fits
  exact (frame _ _ slot).trans
    (afterNext_read (slot.storeField 112 8 (by decide)) (tok.field off 8 fits) _ _)

/-- The nil push updates the engine and the first item, preserving
the caller slots above the opcode frame. -/
theorem afterZero_saved (apart : DisjointRead sp 440 vm 440) (item : DisjointRead main 24 sp 440)
    (m : Memory) (bp ra : Word) : SavedCalls (afterZero m sp vm main bp ra) sp vm bp ra := by
  have depth := apart.flip.storeField 296 8 (by decide)
  apply (handler_saved apart m bp ra 0).keep
  intro off fits
  exact pushedZero_read ((depth.field 368 72 (by decide)).field off 8 fits)
    ((item.field 368 72 (by decide)).field off 8 fits) _

/-- The error object and epilogue leave protected reads outside
the local scratch area intact. -/
theorem Dropped.preserved (h : Dropped protect heap sp fs g t) :
    Preserved protect sp 120 heap t.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kept⟩ := h
  exact kept

/-- The index write, DropN link and runtime call preserve the upper
caller slots when the runtime keeps those bytes live. -/
theorem Dropped.saved (h : Dropped protect (beforeDrop heap (child old) vm) (child old) fs g t)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (slots : SavedCalls heap (child old) vm bp ra) :
    SavedCalls t.mem (child old) vm bp ra := by
  have sep : DisjointRead (child old) 128 (child old + 368) 72 := by
    have gap : DisjointRead (child old + 0) 128 (child old + 368) 72 :=
      DisjointRead.atOffsets _ (by decide)
    simpa using gap
  have engine := (separate clear).flip.storeField 160 8 (by decide)
  apply slots.keep
  intro off fits
  have safe := sep.field off 8 fits
  have index := (engine.field 368 72 (by decide)).field off 8 fits
  have low := safe.storeField 0 120 (by decide)
  rw [BitVec.add_zero] at low
  exact (h.preserved _ _ (regions.stack.field off 8 fits) low).trans
    (((safe.storeField 120 8 (by decide)).read_store _ _).trans (index.read_store _ _))

/-- A protected read outside both the shared stack and the opcode
index is unchanged from before the two call-site writes. -/
theorem Dropped.read (h : Dropped protect (beforeDrop heap sp vm) sp fs g t)
    {a : Word} {n : Nat} (alive : Span protect a n) (outside : DisjointRead sp 440 a n)
    (away : DisjointRead (vm + 160) 8 a n) : readLE t.mem a n = readLE heap a n := by
  have low := outside.storeField 0 120 (by decide)
  rw [BitVec.add_zero] at low
  exact (h.preserved _ _ alive low).trans
    (((outside.storeField 120 8 (by decide)).read_store _ _).trans (away.read_store _ _))

/-- Every engine field outside the opcode index remains unchanged. -/
theorem Dropped.engine (h : Dropped protect (beforeDrop heap (child old) vm) (child old) fs g t)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    {off : Word} {n : Nat} (fits : off.toNat + n ≤ 440)
    (away : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat) :
    readLE t.mem (vm + off) n = readLE heap (vm + off) n :=
  h.read (by simpa using regions.engine.field off.toNat n fits)
    (by simpa using (separate clear).field off.toNat n fits) (DisjointRead.atOffsets _ away)

/-- The entire first stack item survives the two writes and conversion. -/
theorem Dropped.item (h : Dropped protect (beforeDrop heap (child old) vm) (child old) fs g t)
    (regions : DropLive live protect old vm main) (item : DisjointRead main 24 (child old) 440)
    (apart : DisjointRead main 24 vm 440)
    {off : Word} {n : Nat} (fits : off.toNat + n ≤ 24) :
    readLE t.mem (main + off) n = readLE heap (main + off) n :=
  h.read (by simpa using regions.item.field off.toNat n fits)
    (by simpa using item.flip.field off.toNat n fits)
    (by simpa using (apart.flip.storeField 160 8 (by decide)).field off.toNat n fits)

/-- The runtime keeps the original live inputs outside the caller frame. -/
theorem Dropped.kept (h : Dropped protect (beforeDrop heap (child old) vm) (child old) fs g t)
    (regions : DropLive live protect old vm main) (free : StackClear live old)
    (kept : Preserved live old 296 m heap)
    (engine : ∀ a n, Span live a n → DisjointRead vm 440 a n) :
    Preserved live old 296 m t.mem := by
  intro a n alive outside
  exact (h.read (alive.mono regions.original) (separate (free a n alive outside))
    ((engine a n alive).storeField 160 8 (by decide))).trans (kept a n alive outside)

end BtcLean.Impl.ISA.X86.Execute
