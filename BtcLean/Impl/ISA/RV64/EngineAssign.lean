import BtcLean.Impl.ISA.RV64.EngineParsed

/-!
  # Selecting the first script in the RV64 Go engine

  The constructor installs the two-element slice. The index has
  been zero since the engine was cleared. An empty unlocking script
  causes the constructor to increment that index.

  Checked claims:
  * The initialized flags and initial zero index are derived from the stores.
  * Both paths install the same slice and select the first script to run.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r args : Nat → Word} {sp vm pair len : Word}

/-- Reading anywhere inside a cleared object returns zero. -/
theorem cleared {off : Word} {n : Nat} (m : Memory) (vm : Word)
    (fits : off.toNat + n ≤ 440) : readLE (storeLE 440 m vm 0) (vm + off) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have offset : vm + off + BitVec.ofNat 64 n - vm = off + BitVec.ofNat 64 n := by
      rw [BitVec.add_assoc, BitVec.add_comm vm, BitVec.add_sub_cancel]
    have bound : (off + BitVec.ofNat 64 n).toNat < 440 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [readLE, ih (by omega)]
    simp only [storeLE, offset, ite_eq_left bound]
    simp

/-- No constructor store before the assignment has changed the zero index. -/
theorem Initialized.index (init : Initialized m vm args) : readLE m (vm + 152) 8 = 0 := by
  obtain ⟨before, same⟩ := init
  rw [same _ _ (by decide)]
  simp (disch := decide) only [fields, DisjointRead.read_field, cleared]

/-- The flag word is still the low half of the original argument. -/
theorem Initialized.flags (init : Initialized m vm args) :
    readLE m vm 4 = ((args 15).truncate 32).zeroExtend 64 := by
  obtain ⟨before, same⟩ := init
  have flags := same 0 4 (by decide)
  exact Eq.trans (by simpa using flags) (fields_flags (storeLE 440 before vm 0) vm args)

/-- Install the parsed array and skip the unlocking script exactly when it is empty. -/
def assigned (m : Memory) (vm pair len : Word) : Memory :=
  let scripts := storeLE 8 (storeLE 8 (storeLE 8 m (vm + 136) 2) (vm + 144) 2) (vm + 128) pair
  if len = 0 then storeLE 8 scripts (vm + 152) 1 else scripts

/-- All assignment writes stay inside the engine. -/
theorem assigned_framed (m : Memory) (vm pair len : Word) :
    Framed m (assigned m vm pair len) vm 440 := by
  unfold assigned
  split <;> repeat' (apply Framed.write; decide)
  all_goals exact fun _ _ _ => rfl

/-- Both branches install the two parsed headers and choose the index
according to whether the selected unlocking script is empty. -/
theorem assigned_fields (init : Initialized m vm args) (pair len : Word) :
    SliceAt (assigned m vm pair len) (vm + 128) pair 2 2 ∧
    readLE (assigned m vm pair len) (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    readLE (assigned m vm pair len) vm 4 = ((args 15).truncate 32).zeroExtend 64 := by
  have flags : readLE m (vm + 0) 4 = ((args 15).truncate 32).zeroExtend 64 := by
    simpa using init.flags
  suffices h : SliceAt (assigned m vm pair len) (vm + 128) pair 2 2 ∧
      readLE (assigned m vm pair len) (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
      readLE (assigned m vm pair len) (vm + 0) 4 = ((args 15).truncate 32).zeroExtend 64 by
    simpa using h
  unfold assigned SliceAt
  split <;> simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  all_goals exact ⟨⟨trivial, trivial, trivial⟩, by first | trivial | exact init.index, flags⟩

/-- With a zero starting index and the write barrier off, the linked
stores install both scripts and skip an empty unlocking script. -/
theorem assignAtZero (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DisjointRead vm 440 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (aligned : vm.toNat % 8 = 0) (slot : readLE m (sp + 192) 8 = vm)
    (index : readLE m (vm + 152) 8 = 0) (rsp : r 2 = sp) (sigLen : r 5 = len)
    (size : r 12 = 2) (base : r 15 = pair) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1006, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1056 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 13 = vm ∧ t.mem = assigned m vm pair len) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  rv_block mapped
  simp only [rsp, slot, size, store64]
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  iterate 2
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
    simp (config := { failIfUnchanged := false }) only [size, store64]
  rename_i image both
  refine ⟨barrier, ?_⟩
  erw [both _ _ flag, disabled]
  rw [ite_eq_left (by decide)]
  rv_block image
  simp only [base, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_engine_store mapped safe
  rename_i current written
  simp only [sigLen]
  by_cases empty : len = 0
  · rw [empty, ite_eq_right (by decide)]
    rv_block current
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    simp (disch := decide) only [DisjointRead.read_field, index]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    exact ⟨_, .refl, rfl, rsp, rfl, rfl, by simp [assigned]⟩
  · rw [ite_eq_left (by simpa using empty)]
    exact ⟨_, .refl, rfl, rsp, rfl, rfl, by unfold assigned; rw [ite_eq_right empty]⟩

/-- With the write barrier off, the linked stores install the two
scripts and advance past an empty unlocking script. -/
theorem assign (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DisjointRead vm 440 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (aligned : vm.toNat % 8 = 0) (slot : readLE m (sp + 192) 8 = vm)
    (init : Initialized m vm args) (rsp : r 2 = sp) (sigLen : r 5 = len)
    (size : r 12 = 2) (base : r 15 = pair) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1006, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1056 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 13 = vm ∧ t.mem = assigned m vm pair len) :=
  assignAtZero mapped ex safe flag barrier disabled frame top read write aligned slot
    init.index rsp sigLen size base

end BtcLean.Impl.ISA.RV64.NewEngine
