import BtcLean.Impl.ISA.RV64.EngineSetup

/-!
  # The two Go slice headers in the RV64 constructor

  The linked code stores the length and capacity of the first slice,
  checks the write barrier and installs the remaining four fields.

  Checked claims:
  * Both slice headers retain the original pointer, length and capacity.
  * The loop starts with index zero and the array pointer as its cursor.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r args : Nat → Word} {m heap : Memory}
  {sp pair script len cap : Word}

/-- Two stores install the unlocking script length and capacity. -/
def sizes (m : Memory) (pair len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 m (pair + 8) len) (pair + 16) cap

private theorem beforeBarrier (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead pair 48 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : DisjointRead pair 48 sp 296)
    (flag : DisjointRead pair 48 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable pair 48) (aligned : pair.toNat % 8 = 0)
    (saved : Spills m sp args script len cap) (rsp : r 2 = sp) (dst : r 10 = pair) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 682, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 730 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = pair ∧ t.regs 7 = script ∧ t.regs 8 = args 10 ∧
      t.mem = sizes m pair len cap) := by
  have initial : Framed m m pair 48 := fun _ _ _ => rfl
  rv_block mapped
  simp only [rsp, dst, store64]
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  have length : readLE m (sp + 72) 8 = len := saved.length
  rw [length]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_engine_store mapped safe
  rename_i current first
  simp only [rsp, dst, store64]
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  have capacity : readLE m (sp + 80) 8 = cap := saved.capacity
  rw [readSpill (off := 80) first stack (by decide), capacity]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_engine_store mapped safe
  rename_i image both
  refine ⟨barrier, ?_⟩
  erw [both _ _ flag, disabled]
  rw [ite_eq_right (by decide)]
  rv_block image
  simp only [rsp]
  iterate 2 refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  rw [readSpill (off := 120) both stack (by decide),
    readSpill (off := 208) both stack (by decide)]
  exact ⟨_, .refl, rfl, rsp, rfl, dst, saved.ptr, saved.pk, rfl⟩

/-- The remaining stores install both data pointers and the second
length and capacity. -/
def pointers (m : Memory) (pair script : Word) (args : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (pair + 0) script) (pair + 32) (args 11))
    (pair + 40) (args 12)) (pair + 24) (args 10)

private theorem afterBarrier (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead pair 48 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : DisjointRead pair 48 sp 296)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable pair 48) (aligned : pair.toNat % 8 = 0)
    (pkLen : readLE m (sp + 216) 8 = args 11) (pkCap : readLE m (sp + 224) 8 = args 12)
    (sig : r 7 = script) (pk : r 8 = args 10)
    (rsp : r 2 = sp) (dst : r 10 = pair) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 732, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = pair ∧ t.regs 11 = 0 ∧ t.mem = pointers m pair script args) := by
  rv_block mapped
  simp only [dst, sig, store64]
  refine ⟨⟨aligned, by simpa using write.field 0 8 (by decide)⟩, ?_⟩
  apply continueWrite mapped safe
  · intro a n away
    exact DisjointRead.read_store (fun j hj => le_trans (by decide : 8 ≤ 48) (away j hj)) _ _
  intro current first
  rv_block current
  simp only [rsp, dst, store64]
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  rw [readSpill (off := 216) first stack (by decide), pkLen]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_engine_store mapped safe
  rename_i middle second
  simp only [rsp, dst, store64]
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  rw [readSpill (off := 224) second stack (by decide), pkCap]
  iterate 2
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
    simp (config := { failIfUnchanged := false }) only [dst, pk, store64]
  exact ⟨_, .refl, rfl, rsp, rfl, dst, rfl, by simp [pointers]⟩

/-- The exact memory after filling the array and saving its address. -/
def writeHeaders (m : Memory) (sp pair script len cap : Word) (args : Nat → Word) : Memory :=
  pointers (storeLE 8 (sizes m pair len cap) (sp + 184) pair) pair script args

/-- From the second allocation return each of the six fields is installed
and the loop starts at index zero with the first header. -/
theorem installHeaders (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead pair 48 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (text : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (localWrite : Span p.writable sp 296)
    (stack : DisjointRead pair 48 sp 296)
    (flag : DisjointRead pair 48 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable pair 48) (aligned : pair.toNat % 8 = 0)
    (saved : Spills m sp args script len cap) (rsp : r 2 = sp) (dst : r 10 = pair) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 682, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = pair ∧ t.regs 11 = 0 ∧
      t.mem = writeHeaders m sp pair script len cap args) := by
  obtain ⟨⟨pc, rs, out⟩, path, addr, stackEq, thread, ptr, sig, pk, mem⟩ :=
    beforeBarrier mapped ex safe stack flag barrier disabled frame top write aligned saved rsp dst
  dsimp only at addr stackEq thread ptr sig pk mem
  subst pc out
  have initial : Framed m (sizes m pair len cap) pair 48 :=
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  have partialImage := initial.mapped safe mapped
  have slot : Framed (sizes m pair len cap)
      (storeLE 8 (sizes m pair len cap) (sp + 184) pair) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have last := slot.mapped text partialImage
  have lenEq : readLE (storeLE 8 (sizes m pair len cap) (sp + 184) pair) (sp + 216) 8 =
      args 11 := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      readSpill initial stack (by decide)]
    exact saved.pkLength
  have capEq : readLE (storeLE 8 (sizes m pair len cap) (sp + 184) pair) (sp + 224) 8 =
      args 12 := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      readSpill initial stack (by decide)]
    exact saved.pkCap
  suffices h : CheckedArrives p ⟨btcdRV64NewEngineBase + 730, rs, sizes m pair len cap⟩
      (fun t => t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = rs 27 ∧
        t.regs 10 = pair ∧ t.regs 11 = 0 ∧
        t.mem = writeHeaders m sp pair script len cap args) by
    obtain ⟨t, run, dest, topEq, g, rest⟩ := h
    exact ⟨t, path.trans run, dest, topEq, g.trans thread, rest⟩
  rv_block partialImage
  simp only [ptr, stackEq, store64]
  refine ⟨Spend.rvSlot localWrite top (by decide) (by decide) (by decide), ?_⟩
  exact afterBarrier last ex safe stack frame top write aligned lenEq capEq sig pk stackEq ptr

/-- A Go script header stores the pointer, length and capacity in that order. -/
def SliceAt (m : Memory) (a data len cap : Word) : Prop :=
  readLE m (a + 0) 8 = data ∧ readLE m (a + 8) 8 = len ∧
  readLE m (a + 16) 8 = cap

private theorem pointers_framed (m : Memory) :
    Framed m (pointers m pair script args) pair 48 := by
  unfold pointers
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Every read outside the local pointer slot and the two headers keeps
its original value. -/
theorem read_writeHeaders {a : Word} {n : Nat} (stack : DisjointRead (sp + 184) 8 a n)
    (outside : DisjointRead pair 48 a n) :
    readLE (writeHeaders m sp pair script len cap args) a n = readLE m a n := by
  have start : Framed m (sizes m pair len cap) pair 48 :=
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  exact (pointers_framed (args := args) (script := script) _ _ _ outside).trans
    ((stack.read_store _ _).trans (start _ _ outside))

private theorem localMiss {off : Word} (m : Memory) (stack : DisjointRead pair 48 sp 296)
    (fits : off.toNat + 8 ≤ 48) :
    readLE (storeLE 8 m (sp + 184) pair) (pair + off) 8 = readLE m (pair + off) 8 := by
  have miss := (stack.flip.storeField 184 8 (by decide)).field off.toNat 8 fits
  exact DisjointRead.read_store (by simpa using miss) _ _

/-- The two array elements are precisely the selected scriptSig and
the caller's scriptPubKey, and the local slot contains the array address. -/
theorem writtenHeaders (m : Memory) (args : Nat → Word) (script len cap : Word)
    (stack : DisjointRead pair 48 sp 296) :
    let out := writeHeaders m sp pair script len cap args
    SliceAt out pair script len cap ∧
    SliceAt out (pair + 24) (args 10) (args 11) (args 12) ∧
    readLE out (sp + 184) 8 = pair := by
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [SliceAt, writeHeaders, pointers, DisjointRead.read_field,
      Scan.read_eight, localMiss _ stack, sizes]
    trivial
  · simp (disch := decide) only [SliceAt, writeHeaders, pointers, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
    trivial
  · exact (pointers_framed (args := args) (script := script) _ _ _
      (stack.field 184 8 (by decide))).trans (Scan.read_eight ..)

end BtcLean.Impl.ISA.RV64.NewEngine
