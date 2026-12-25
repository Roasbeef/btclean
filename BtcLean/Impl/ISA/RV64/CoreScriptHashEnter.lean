import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreScriptHashEnterCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashState
import BtcLean.Impl.ISA.RV64.CoreScriptHashZero

/-!
  # The start of VerifyScript on RV64

  Checked claims:
  * From the entry the function reaches its first EvalScript call with two
    empty stacks.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs evalEntry)
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots)

/-- The state at the entry of VerifyScript. -/
structure VerifyEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = verifyEntry
  /-- The return address. -/
  link : u.regs 1 = R.back
  /-- The stack pointer. -/
  top : u.regs 2 = R.sp + 720#64
  /-- The caller's registers. -/
  saved : ∀ j ∈ saved, u.regs j = R.g j
  /-- The first argument is the unlocking script. -/
  sigArg : u.regs 10 = R.sig
  /-- The second argument is the locking script. -/
  lockArg : u.regs 11 = R.lock
  /-- The third argument is the witness. -/
  witnessArg : u.regs 12 = R.witness
  /-- The fourth argument is the flag word. -/
  flagsArg : u.regs 13 = R.flags
  /-- The fifth argument is the checker. -/
  checkerArg : u.regs 14 = R.checker
  /-- The sixth argument is the status pointer. -/
  errArg : u.regs 15 = R.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {R : VerifyCall} {mine os : List (Word × Nat)} {k : Nat} {u : State}
  {post : State → Prop}

/-- Slots of the frame are in the range of the function. -/
theorem slotChanges (keep : Changes (spots R.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) : Changes R.ranges m heap :=
  keep.parts fun r mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots fit r mem⟩

/-- The ranges of the function lie on the shared stack. -/
theorem VerifyFixed.inside {start : Memory} (fixed : VerifyFixed p H lib S base start R) :
    ∀ r ∈ R.ranges, Part r S := by
  simp only [VerifyCall.ranges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  exact ⟨fixed.frame.inside, fixed.errInside⟩

/-- The slots of the variables that the return needs. -/
theorem cells_slots : cellSlots R.cells = [(600#64, 8), (616#64, 8), (624#64, 8), (632#64, 8),
    (640#64, 8), (648#64, 8), (656#64, 8), (664#64, 8), (672#64, 8), (680#64, 8), (688#64, 8),
    (696#64, 8), (704#64, 8), (712#64, 8)] := rfl

/-- An empty stack. -/
private theorem emptyStack {vec : Word} (first : readLE m vec 8 = 0)
    (last : readLE m (vec + 8#64) 8 = 0) (stop : readLE m (vec + 16#64) 8 = 0) :
    StackVector m vec 0 0 [] :=
  ⟨first, last, stop, le_rfl, by decide, by decide, fun i lt => absurd lt (Nat.not_lt_zero _)⟩

/-- From the entry to the first EvalScript call. -/
theorem enterEval (sha : lib.Covers (CoreSha.library p)) (guards : lib.Covers (guardLibrary p))
    (fixed : VerifyFixed p H lib S base u.mem R) (entry : VerifyEntry p H S base R mine k u)
    (free : R.flags &&& 32#64 = 0)
    (next : ∀ v, v.pc = evalEntry → v.regs 1 = verifyEntry + 224 → Regs R.main v.regs →
      Regs (callRegs R R.sig (R.sp + 216#64)) v.regs →
      VerifyStage H S base u.mem R mine k v.mem R.cells 0 0 [] 0 0 [] [] →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have work := entry.work
  have after {heap : Memory} (keep : Changes R.ranges u.mem heap) : HeapWork H S base heap mine k :=
    work.changes keep fun r mem => ⟨S, List.mem_cons_self, fixed.inside r mem⟩
  have code {heap : Memory} (keep : Changes R.ranges u.mem heap) :=
    fixed.linked.work fixed.ses (after keep)
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, link, top, kept, a10, a11, a12, a13, a14, a15, -⟩ := entry
  dsimp only at *
  subst pcE
  have seen := fixed.frame.seen fixed.ses work
  rw [fixed.guard] at seen
  obtain ⟨a, path, keepA, regsA, cellsA, pcA, linkA, argA⟩ := enterSave
    (fixed.linked.work fixed.ses work) room top kept link seen a10 a11 a12 a13 a14 a15
  replace keepA := slotChanges keepA (by decide)
  refine .code path (askGuard guards fixed (after keepA)
    ⟨pcA, rfl, linkA, (earlyRegs regsA).1, fun _ _ => rfl⟩ (by decide) argA ?_
    fun b site zero same => ?_)
  · exact (keepA.read (Clear.apart (r := (coreRV64WitnessGuard, 1)) fixed.staticClear)).trans
      fixed.static
  have earlyOwn : ∀ v ∈ R.early, v.1 ∈ saved ∨ v = (2, R.sp) :=
    fun v mem => mainOwn v (List.mem_append_left _ mem)
  have regsB := backRegs regsA site earlyOwn
  obtain ⟨pcU, g, m1⟩ := b
  obtain rfl : pcU = verifyEntry + 102 := site.pc
  dsimp only at zero same regsB
  subst same
  obtain ⟨c, path, regsC, pcC, linkC, dstC, -, countC, keepC, zeroC⟩ := enterFirst (code keepA) room
    regsB zero fixed.witnessSome fixed.errSome fixed.errWrite free
  have cellsC := cellsA.changes keepC (List.forall_mem_cons.mpr
    ⟨fixed.errSlots (by rw [cells_slots]; decide) _ (List.mem_singleton_self _),
      spots_apart (by rw [cells_slots]; decide)⟩)
  replace keepC : Changes R.ranges m c.mem := keepA.trans (keepC.parts (List.forall_mem_cons.mpr
    ⟨⟨(R.err, 4), by simp [VerifyCall.ranges], .refl⟩, fun r mem =>
      ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) r mem⟩⟩))
  refine .code path (clearSlot sha fixed (after keepC)
    ⟨pcC, rfl, linkC, (earlyRegs regsC).1, fun _ _ => rfl⟩ (by decide) dstC countC (by decide)
    fun d site keepD => ?_)
  have regsD := backRegs regsC site earlyOwn
  have cellsD := cellsC.changes keepD (spots_apart (by rw [cells_slots]; decide))
  have zeroD := zeroC.changes keepD (spots_apart (by decide))
  replace keepD := keepC.trans (slotChanges keepD (by decide))
  obtain ⟨pcU, g, m1⟩ := d
  obtain rfl : pcU = verifyEntry + 168 := site.pc
  obtain ⟨e, path, regsE, pcE, linkE, dstE, -, countE, keepE⟩ := enterSecond (code keepD) room regsD
  have cellsE := cellsD.changes keepE (spots_apart (by rw [cells_slots]; decide))
  have zeroE := zeroD.changes keepE (spots_apart (by decide))
  replace keepE := keepD.trans (slotChanges keepE (by decide))
  refine .code path (clearSlot sha fixed (after keepE)
    ⟨pcE, rfl, linkE, (mainRegs regsE).1, fun _ _ => rfl⟩ (by decide) dstE countE (by decide)
    fun d site keepF => ?_)
  have regsF := backRegs regsE site mainOwn
  have cellsF := cellsE.changes keepF (spots_apart (by rw [cells_slots]; decide))
  have zeroF := zeroE.changes keepF (spots_apart (by decide))
  replace keepF := keepE.trans (slotChanges keepF (by decide))
  obtain ⟨pcU, g, m1⟩ := d
  obtain rfl : pcU = verifyEntry + 198 := site.pc
  obtain ⟨e, path, regsG, pcG, linkG, args, keepG⟩ := enterCall (code keepF) room regsF
  have cellsG := cellsF.changes keepG (spots_apart (by rw [cells_slots]; decide))
  have zeroG := zeroF.changes keepG (spots_apart (by decide))
  replace keepG := keepF.trans (slotChanges keepG (by decide))
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at zeroG
  obtain ⟨z56, z64, z72, z80, z88, z96⟩ := zeroG
  exact .code path (next e pcG linkG regsG args ⟨cellsG,
    emptyStack z56 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using z64)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using z72),
    emptyStack z80 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using z88)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using z96),
    rfl, rfl, by simp, by simp, after keepG, ⟨[], HeapTrail.start.changes keepG
      (fun r mem => work.owned ⟨S, List.mem_cons_self, fixed.inside r mem⟩) fun q mem =>
        ⟨q, List.mem_append_left _ mem, .refl⟩, by
        simp [verifyBlocks, stackBlocks, rowBlocks, scriptBlocks]⟩⟩)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
