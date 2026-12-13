import BtcLean.Impl.ISA.X86.EngineFields
import BtcLean.Impl.ISA.RV64.EngineHeaders

/-!
  # The script header array in the x86-64 Go constructor

  The constructor writes the unlocking script length and capacity,
  checks the barrier and saves a pointer to the array in the stack.
  It then installs the remaining fields and starts the parsing loop.

  Checked claims:
  * Both headers match the original script arguments.
  * The loop starts at index zero with the first script.
  * The only writes are the array and its saved address.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (sizes readSpill SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r args : Nat → Word} {orig m : Memory}
  {sp pair script len cap fs : Word}
  {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem beforeBarrier (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead pair 48 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (stack : DisjointRead pair 48 sp 296)
    (flag : DisjointRead pair 48 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296) (write : UserSpan p.writable pair 48)
    (saved : Spills orig m sp args script len cap) (rsp : r 4 = sp + 8) (dst : r 0 = pair) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 824, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 891 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = pair ∧ t.regs 6 = script ∧ t.regs 8 = args 0 ∧ t.mem = sizes m pair len cap) := by
  have initial : Framed m m pair 48 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [saved.length]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  x86_engine_store mapped safe
  rename_i current first
  simp only [zeroAdd, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [readSpill (off := 80#64) first stack (by decide), saved.capacity]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  x86_engine_store mapped safe
  rename_i image both
  refine ⟨barrier, ?_⟩
  rw [show btcdAMD64NewEngineBase + (842#64 + (7#64 + 8689663)) = btcdAMD64Barrier by decide,
    both _ _ flag, disabled, ite_eq_right (by decide)]
  x86_block image
  simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [readSpill (off := 112#64) both stack (by decide),
    readSpill (off := 224#64) both stack (by decide), saved.ptr, saved.pk]
  refine ⟨?_, _, .refl, rfl, rsp, rfl, rfl, rfl, rfl, rfl, dst, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The constructor completes the array with the two data pointers
and the length and capacity of the locking script. -/
def pointers (m : Memory) (pair script : Word) (args : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (pair + 0) script) (pair + 32) (args 3))
    (pair + 40) (args 1)) (pair + 24) (args 0)

private theorem afterBarrier (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead pair 48 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (stack : DisjointRead pair 48 sp 296)
    (frame : UserSpan p.readable sp 296) (write : UserSpan p.writable pair 48)
    (pkLen : readLE m (sp + 232#64) 8 = args 3) (pkCap : readLE m (sp + 240#64) 8 = args 1)
    (sig : r 6 = script) (pk : r 8 = args 0)
    (rsp : r 4 = sp + 8) (dst : r 0 = pair) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 899, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = pair ∧ t.regs 3 = 0 ∧ t.mem = pointers m pair script args) := by
  x86_block mapped
  simp only [zeroAdd, addZero, dst, sig]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_⟩
  apply continueWrite mapped safe
  · intro a n away
    exact DisjointRead.read_store (fun j hj => le_trans (by decide : 8 ≤ 48) (away j hj)) _ _
  intro current first
  x86_block current
  simp only [zeroAdd, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [readSpill (off := 232#64) first stack (by decide), pkLen]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  x86_engine_store mapped safe
  rename_i middle second
  simp only [zeroAdd, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  rw [readSpill (off := 240#64) second stack (by decide), pkCap]
  iterate 2
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_engine_store mapped safe
    simp (config := { failIfUnchanged := false }) only [zeroAdd, dst, pk]
  refine ⟨?_, _, .refl, rfl, rsp, rfl, rfl, rfl, rfl, rfl, dst, rfl, ?_⟩
  · dsimp only
    decide
  · simp only [pointers, addZero]

/-- The completed script headers and the saved array pointer account
for the entire memory change. -/
def writeHeaders (m : Memory) (sp pair script len cap : Word) (args : Nat → Word) : Memory :=
  pointers (storeLE 8 (sizes m pair len cap) (sp + 176) pair) pair script args

/-- Starting at the second allocation return, the constructor fills in
both slice headers and enters the parsing loop at index zero. -/
theorem installHeaders (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead pair 48 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (text : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (localWrite : UserSpan p.writable sp 296)
    (stack : DisjointRead pair 48 sp 296)
    (flag : DisjointRead pair 48 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296) (write : UserSpan p.writable pair 48)
    (saved : Spills orig m sp args script len cap) (rsp : r 4 = sp + 8) (dst : r 0 = pair) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 824, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = pair ∧ t.regs 3 = 0 ∧ t.mem = writeHeaders m sp pair script len cap args) := by
  obtain ⟨user, ⟨pc, rs, flags, out, tls⟩, path, addr, top, bp, thread, lo, hi, segment,
    ptr, sig, pk, mem⟩ := beforeBarrier (f := f) (fs := fs)
      mapped ex safe stack flag barrier disabled frame write saved rsp dst
  dsimp only at addr top bp thread lo hi segment ptr sig pk mem
  subst pc tls out
  have initial : Framed m (sizes m pair len cap) pair 48 :=
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  have partialImage := initial.mapped safe mapped
  have slot : Framed (sizes m pair len cap)
      (storeLE 8 (sizes m pair len cap) (sp + 176#64) pair) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have last := slot.mapped text partialImage
  have lenEq : readLE (storeLE 8 (sizes m pair len cap) (sp + 176#64) pair) (sp + 232#64) 8 =
      args 3 := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readSpill initial stack (by decide)]
    exact saved.pkLength
  have capEq : readLE (storeLE 8 (sizes m pair len cap) (sp + 176#64) pair) (sp + 240#64) 8 =
      args 1 := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readSpill initial stack (by decide)]
    exact saved.pkCap
  suffices h : CheckedArrives p ⟨btcdAMD64NewEngineBase + 891, rs, flags, sizes m pair len cap, fs⟩
      (fun t => t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧
        t.regs 5 = rs 5 ∧ t.regs 14 = rs 14 ∧ t.regs 46 = rs 46 ∧ t.regs 47 = rs 47 ∧
        t.fsBase = fs ∧ t.regs 0 = pair ∧ t.regs 3 = 0 ∧
        t.mem = writeHeaders m sp pair script len cap args) by
    obtain ⟨_, t, run, dest, rsp', bp', g, low, high, rest⟩ := h
    exact ⟨user, t, path.trans run, dest, rsp', bp'.trans bp, g.trans thread, low.trans lo,
      high.trans hi, rest⟩
  x86_block partialImage
  simp only [zeroAdd, ptr, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot localWrite (by decide), ?_⟩
  exact afterBarrier last ex safe stack frame write lenEq capEq sig pk top ptr

private theorem pointers_framed (m : Memory) :
    Framed m (pointers m pair script args) pair 48 := by
  unfold pointers
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Every read outside the local pointer slot and the two headers keeps
its original value. -/
theorem read_writeHeaders {a : Word} {n : Nat} (stack : DisjointRead (sp + 176) 8 a n)
    (outside : DisjointRead pair 48 a n) :
    readLE (writeHeaders m sp pair script len cap args) a n = readLE m a n := by
  have start : Framed m (sizes m pair len cap) pair 48 :=
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  exact (pointers_framed (args := args) (script := script) _ _ _ outside).trans
    ((stack.read_store _ _).trans (start _ _ outside))

private theorem localMiss {off : Word} (m : Memory) (stack : DisjointRead pair 48 sp 296)
    (fits : off.toNat + 8 ≤ 48) :
    readLE (storeLE 8 m (sp + 176) pair) (pair + off) 8 = readLE m (pair + off) 8 := by
  have miss := (stack.flip.storeField 176 8 (by decide)).field off.toNat 8 fits
  exact DisjointRead.read_store (by simpa using miss) _ _

/-- The two array elements are precisely the selected scriptSig and
the caller's scriptPubKey, and the local slot contains the array address. -/
theorem writtenHeaders (m : Memory) (args : Nat → Word) (script len cap : Word)
    (stack : DisjointRead pair 48 sp 296) :
    let out := writeHeaders m sp pair script len cap args
    SliceAt out pair script len cap ∧
    SliceAt out (pair + 24) (args 0) (args 3) (args 1) ∧
    readLE out (sp + 176) 8 = pair := by
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [SliceAt, writeHeaders, pointers, DisjointRead.read_field,
      Scan.read_eight, localMiss _ stack, sizes]
    trivial
  · simp (disch := decide) only [SliceAt, writeHeaders, pointers, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
    trivial
  · exact (pointers_framed (args := args) (script := script) _ _ _
      (stack.field 176 8 (by decide))).trans (Scan.read_eight ..)

end BtcLean.Impl.ISA.X86.NewEngine
