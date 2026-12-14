import BtcLean.Impl.ISA.X86.EngineParsed
import BtcLean.Impl.ISA.RV64.EngineAssign

/-!
  # Selecting the first script in the x86-64 Go engine

  The constructor installs the two-element slice. The index has
  been zero since the engine was cleared. An empty unlocking script
  causes the constructor to increment that index.

  Checked claims:
  * The initialized flags and initial zero index are derived from the stores.
  * Both paths install the same slice and select the first script to run.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (cleared assigned SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r args : Nat → Word} {sp vm pair len fs : Word}
  {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- No constructor store before the assignment has changed the zero index. -/
theorem Initialized.index (init : Initialized m vm args) : readLE m (vm + 152) 8 = 0 := by
  obtain ⟨before, same⟩ := init
  rw [same _ _ (by decide)]
  simp (disch := decide) only [fields, DisjointRead.read_field, cleared]

/-- The flag word is still the low half of the original argument. -/
theorem Initialized.flags (init : Initialized m vm args) :
    readLE m vm 4 = ((args 8).truncate 32).zeroExtend 64 := by
  obtain ⟨before, same⟩ := init
  have flags := same 0 4 (by decide)
  rw [← Next.readFour m vm]
  have h := fields_flags (storeLE 440 before vm 0) vm args
  rw [show vm + 0 = vm from BitVec.add_zero _] at flags h
  rw [flags, h]

/-- Both branches install the two parsed headers and choose the index
according to whether the selected unlocking script is empty. -/
theorem assigned_fields (init : Initialized m vm args) (pair len : Word) :
    SliceAt (assigned m vm pair len) (vm + 128) pair 2 2 ∧
    readLE (assigned m vm pair len) (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    readLE (assigned m vm pair len) vm 4 = ((args 8).truncate 32).zeroExtend 64 := by
  have flags : readLE m (vm + 0) 4 = ((args 8).truncate 32).zeroExtend 64 := by
    simpa using init.flags
  suffices h : SliceAt (assigned m vm pair len) (vm + 128) pair 2 2 ∧
      readLE (assigned m vm pair len) (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
      readLE (assigned m vm pair len) (vm + 0) 4 = ((args 8).truncate 32).zeroExtend 64 by
    simpa using h
  unfold assigned SliceAt
  split <;> simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  all_goals exact ⟨⟨trivial, trivial, trivial⟩, by first | trivial | exact init.index, flags⟩

/-- With the write barrier off, and the script index initially
zero, the linked stores install both headers and advance past an
empty unlocking script. -/
theorem assignAtZero (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (slot : readLE m (sp + 184) 8 = vm)
    (index : readLE m (vm + 152) 8 = 0) (rsp : r 4 = sp + 8) (sigLen : r 1 = len)
    (base : r 11 = pair) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1316, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1404 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 7 = vm ∧ t.mem = assigned m vm pair len) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  have ptr : readLE m (sp + 184#64) 8 = vm := slot
  rw [ptr]
  iterate 2
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_engine_store mapped safe
    simp (config := { failIfUnchanged := false }) only [zeroAdd]
  rename_i image both
  refine ⟨barrier, ?_⟩
  rw [show btcdAMD64NewEngineBase + (1346#64 + (7#64 + 8689159)) = btcdAMD64Barrier by decide,
    both _ _ flag, disabled, ite_eq_right (by decide)]
  x86_block image
  x86_block image
  simp only [zeroAdd, base]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  x86_engine_store mapped safe
  rename_i current written
  simp only [sigLen]
  by_cases empty : len = 0
  · rw [empty, ite_eq_right (by decide)]
    x86_block current
    simp only [zeroAdd]
    refine ⟨⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide)⟩, ?_⟩
    simp (disch := decide) only [DisjointRead.read_field, index]
    refine ⟨?_, _, .refl, rfl, rsp, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · dsimp only
      decide
    · simp [assigned]
  · rw [ite_eq_left (by simpa using empty)]
    refine ⟨?_, _, .refl, rfl, rsp, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · dsimp only
      decide
    · unfold assigned
      rw [ite_eq_right empty]

/-- With the write barrier off, the linked stores install the two
scripts and advance past an empty unlocking script. -/
theorem assign (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (slot : readLE m (sp + 184) 8 = vm)
    (init : Initialized m vm args) (rsp : r 4 = sp + 8) (sigLen : r 1 = len)
    (base : r 11 = pair) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1316, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1404 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 7 = vm ∧ t.mem = assigned m vm pair len) :=
  assignAtZero mapped ex safe flag barrier disabled frame read write slot init.index rsp sigLen base

end BtcLean.Impl.ISA.X86.NewEngine
