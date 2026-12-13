import BtcLean.Impl.ISA.RV64.EngineStackStores

/-!
  # The live RV64 engine and script headers

  Keep a byte model of the engine as allocation changes other memory.
  A store to the engine updates the same field in that model. The
  second stack allocation must retain the first stack as well as
  the engine and the script array.

  Checked claims:
  * The initial model is independent of the allocator's original bytes.
  * Engine stores and calls preserving the enlarged live set retain
    the script headers, local pointers, argument spills and caller data.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {sp vm pair script len cap : Word}

/-- Every byte inside the engine agrees with the given model. -/
def EngineBytes (vm : Word) (model heap : Memory) : Prop :=
  ∀ off : Word, off.toNat < 440 → heap (vm + off) = model (vm + off)

/-- The engine model determines any field read within the allocation. -/
theorem EngineBytes.read (h : EngineBytes vm model heap) (off : Word) (n : Nat)
    (fits : off.toNat + n ≤ 440) :
    readLE heap (vm + off) n = readLE model (vm + off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bound : (off + BitVec.ofNat 64 n).toNat < 440 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, h _ bound]

/-- Identical writes to the model and machine preserve byte agreement. -/
theorem EngineBytes.store (h : EngineBytes vm model heap) (n : Nat) (ptr value : Word) :
    EngineBytes vm (storeLE n model ptr value) (storeLE n heap ptr value) := by
  intro off fits
  simp only [storeLE, h off fits]

/-- The model after the constructor's initialization has zeros
everywhere except the four fields copied from the caller. -/
theorem Initialized.bytes (init : Initialized heap vm r) :
    EngineBytes vm (fields (fun _ => 0) vm r) heap := by
  obtain ⟨before, same⟩ := init
  have start : EngineBytes vm (fun _ => 0) (storeLE 440 before vm 0) := by
    intro off fits
    have cancel : vm + off - vm = off := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [storeLE, cancel, ite_eq_left fits]
    simp
  have data : EngineBytes vm (fields (fun _ => 0) vm r) (fields (storeLE 440 before vm 0) vm r) :=
    (((start.store _ _ _).store _ _ _).store _ _ _).store _ _ _
  intro off fits
  have h := same off 1 (by omega)
  rw [readByte, readByte] at h
  refine Eq.trans ?_ (data off fits)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) h

/-- Installing the script headers and selecting the index have the
same effect on the model and the machine. -/
theorem EngineBytes.assign (h : EngineBytes vm model heap) (pair len : Word) :
    EngineBytes vm (assigned model vm pair len) (assigned heap vm pair len) := by
  unfold assigned
  split
  · exact (((h.store _ _ _).store _ _ _).store _ _ _).store _ _ _
  exact ((h.store _ _ _).store _ _ _).store _ _ _

/-- Writing a stack header updates exactly the three fields in the model. -/
theorem EngineBytes.stack (h : EngineBytes vm model heap) (off ptr size : Word) :
    EngineBytes vm (stackStores model vm off ptr size) (stackStores heap vm off ptr size) :=
  ((h.store _ _ _).store _ _ _).store _ _ _

/-- Protect both objects while allocating stack storage. -/
def roots (live : Word → Prop) (vm pair : Word) : Word → Prop :=
  withObject (withObject live vm 440) pair 48

/-- The live constructor state common to both stack requests. -/
structure FrameData (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (model heap : Memory) : Prop where
  /-- The initialized engine is a separate allocation. -/
  engine : Allocated p live sp vm 440
  /-- The script array is disjoint from the engine. -/
  array : Allocated p (withObject live vm 440) sp pair 48
  /-- Each engine byte matches the current model. -/
  bytes : EngineBytes vm model heap
  /-- The first header contains the original unlocking script. -/
  unlocking : SliceAt heap pair script len cap
  /-- The second header contains the supplied locking script. -/
  locking : SliceAt heap (pair + 24) (r 10) (r 11) (r 12)
  /-- The script array pointer is saved. -/
  pairSlot : readLE heap (sp + 184) 8 = pair
  /-- The engine pointer is saved. -/
  vmSlot : readLE heap (sp + 192) 8 = vm
  /-- All arguments and the original link remain available. -/
  saved : Spills heap sp r script len cap
  /-- The caller's live memory outside the frame survives. -/
  kept : Preserved live sp 296 m heap

/-- The state at the parser loop exit has the initialized model. -/
theorem Parsed.frame {s : State} (h : Parsed p live sp vm pair m r script len cap s) :
    FrameData p live sp vm pair m r script len cap (fields (fun _ => 0) vm r) s.mem :=
  ⟨h.engine, h.array, h.initialized.bytes, h.unlocking, h.locking, h.pairSlot, h.vmSlot,
    h.saved, h.kept⟩

private theorem headers
    (keep : ∀ (off : Word), off.toNat + 8 ≤ 48 →
      readLE out (pair + off) 8 = readLE heap (pair + off) 8)
    (first : SliceAt heap pair script len cap)
    (second : SliceAt heap (pair + 24) (r 10) (r 11) (r 12)) :
    SliceAt out pair script len cap ∧ SliceAt out (pair + 24) (r 10) (r 11) (r 12) := by
  unfold SliceAt at *
  simp (disch := decide) only [BitVec.add_assoc, keep]
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc] at second
  exact ⟨first, second⟩

/-- Stores confined to the engine leave both headers, the constructor
frame and the caller's protected reads intact. -/
theorem FrameData.written {next : Memory}
    (h : FrameData p live sp vm pair m r script len cap model heap)
    (stores : Framed heap out vm 440) (bytes : EngineBytes vm next out) :
    FrameData p live sp vm pair m r script len cap next out := by
  have stack := h.engine.2.2.2
  have sep := (h.array.apart h.engine.protectedSpan).flip
  obtain ⟨first, second⟩ := headers (out := out)
    (fun off fits => stores _ _ (by simpa using sep.field off.toNat 8 fits)) h.unlocking h.locking
  exact ⟨h.engine, h.array, bytes, first, second,
    (readSpill stores stack (by decide)).trans h.pairSlot,
    (readSpill stores stack (by decide)).trans h.vmSlot, h.saved.afterEngine stack stores,
    h.engine.preserved h.kept stores⟩

/-- A call preserving both objects and the live constructor slots
leaves the same engine model, script headers and arguments. -/
theorem FrameData.afterCall (h : FrameData p live sp vm pair m r script len cap model heap)
    (frame : LiveFrame live sp) (keep : Keeps (roots live vm pair) heap out) :
    FrameData p live sp vm pair m r script len cap model out := by
  have prior := kept_before (kept_before keep)
  obtain ⟨first, second⟩ := headers (out := out)
    (fun off fits => keep.read (by
      simpa [roots] using h.array.protectedSpan.field off.toNat 8 fits))
    h.unlocking h.locking
  refine ⟨h.engine, h.array, ?_, first, second, ?_, ?_, h.saved.afterCall frame prior,
    h.kept.respond prior⟩
  · intro off fits
    refine (keep _ (.inl (.inr ⟨off.toNat, fits, by simp⟩))).trans (h.bytes off fits)
  · exact (prior.read (by
      simpa [BitVec.add_assoc] using frame.2.field 112 8 (by decide))).trans h.pairSlot
  · exact (prior.read (by
      simpa [BitVec.add_assoc] using frame.2.field 120 8 (by decide))).trans h.vmSlot

end BtcLean.Impl.ISA.RV64.NewEngine
