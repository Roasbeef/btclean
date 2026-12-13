import BtcLean.Impl.ISA.X86.EngineClear
import BtcLean.Impl.ISA.RV64.EngineFields

/-!
  # Installing fields in the x86-64 Go engine

  The constructor reads the flag word and two cache pointers from
  the spill area. With the runtime write barrier off, it installs
  the arguments directly into the newly cleared engine.

  Checked claims:
  * The flags, caches and input amount come from the saved arguments.
  * The stores preserve disjoint reads and the constructor spills.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (readSpill)

set_option maxRecDepth 32768

variable {p : Permissions} {r args : Nat → Word} {orig m heap : Memory}
  {sp vm script len cap fs : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The exact effect of initializing the flags, cache pointers and amount. -/
def fields (m : Memory) (vm : Word) (args : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 4 m (vm + 0) (((args 8).truncate 32).zeroExtend 64))
    (vm + 88) (args 9)) (vm + 96) (args 10)) (vm + 416) (args 11)

/-- After stores confined to a separate object the next checked block
can use the same constructor image. -/
theorem continueWrite {bytes : Nat} {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (safe : DisjointRead vm bytes btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (frame : Framed m heap vm bytes)
    (run : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine heap →
      Framed m heap vm bytes → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Check the next constructor block using the image preserved by
the last store inside the given object. -/
scoped macro "x86_engine_store " mapped:ident safe:ident : tactic =>
  `(tactic|
    (apply continueWrite $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     x86_block live))

/-- With the barrier off, the initialization stores consume the original
arguments and preserve RSP, RBP, R14, XMM15, FS and the engine pointer. -/
theorem install (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (stack : DisjointRead vm 440 sp 296)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296) (write : UserSpan p.writable vm 440)
    (saved : Spills orig m sp args script len cap) (rsp : r 4 = sp + 8) (dst : r 1 = vm) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 315, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 418 ∧ t.regs 1 = vm ∧
      t.regs 2 = ((args 8).truncate 32).zeroExtend 64 ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.fsBase = fs ∧ t.mem = fields m vm args) := by
  x86_block mapped
  simp only [zeroAdd, addZero, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [saved.flags]
  refine ⟨by simpa using write.field 0 4 (by decide), ?_⟩
  apply continueWrite mapped safe
  · intro a n away
    exact DisjointRead.read_store (fun j hj => le_trans (by decide : 4 ≤ 440) (away j hj)) _ _
  intro current written
  x86_block current
  refine ⟨barrier, ?_⟩
  rw [show btcdAMD64NewEngineBase + (324#64 + (7#64 + 8690181)) = btcdAMD64Barrier by decide,
    written _ _ flag, disabled]
  rw [ite_eq_right (by decide)]
  x86_block current
  simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [readSpill (off := 280#64) written stack (by decide),
    readSpill (off := 272#64) written stack (by decide), saved.hashCache, saved.sigCache]
  x86_block current
  simp only [zeroAdd, dst]
  iterate 2
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_engine_store mapped safe
    simp (config := { failIfUnchanged := false }) only
      [zeroAdd, dst, rsp, BitVec.add_assoc, BitVec.reduceAdd]
  rename_i image full
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [readSpill (off := 288#64) full stack (by decide), saved.amount]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  refine ⟨?_, _, .refl, rfl, dst, rfl, rsp, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · simp only [fields, addZero]

/-- The constructor only needs the script spills and the saved caller area
to recover all arguments after the outgoing call space is overwritten. -/
theorem Spills.transfer (saved : Spills orig m sp args script len cap)
    (keep : ∀ (off : Word) (n : Nat), 72 ≤ off.toNat → off.toNat + n ≤ 296 →
      readLE heap (sp + off) n = readLE m (sp + off) n) :
    Spills orig heap sp args script len cap := by
  constructor <;> simp (disch := decide) only [keep]
  exacts [saved.length, saved.capacity, saved.ptr, saved.bp, saved.link, saved.itab,
    saved.fetcher, saved.pk, saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags,
    saved.sigCache, saved.hashCache, saved.amount]

/-- Writes confined to a separate engine leave the saved arguments intact. -/
theorem Spills.afterEngine (saved : Spills orig m sp args script len cap)
    (stack : DisjointRead vm 440 sp 296) (frame : Framed m heap vm 440) :
    Spills orig heap sp args script len cap := by
  apply saved.transfer
  intro off n _ fits
  exact frame _ _ (by simpa using stack.field off.toNat n fits)

/-- Setting the fields changes no byte outside the engine. -/
theorem fields_framed (m : Memory) (vm : Word) (args : Nat → Word) :
    Framed m (fields m vm args) vm 440 := by
  unfold fields
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The flag field contains the low 32 bits supplied in R8. -/
theorem fields_flags (m : Memory) (vm : Word) (args : Nat → Word) :
    (readLE (fields m vm args) (vm + 0) 4).truncate 32 = (args 8).truncate 32 := by
  simp (disch := decide) only [fields, DisjointRead.read_field, readLE_store32]
  simp

end BtcLean.Impl.ISA.X86.NewEngine
