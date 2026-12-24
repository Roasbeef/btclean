import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # Step takes the redeem script from the saved stack on RV64

  After a P2SH locking script Step checks the result of the script. Then it reads
  the last header of the saved stack, which is the redeem script, and asks
  checkScriptParses whether it parses.

  Checked claims:
  * With the P2SH marker set, Step calls CheckErrorCondition after the locking
    script.
  * After a nil error Step passes the redeem script to checkScriptParses.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (resetCounters ignoreDrop)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm q data len cap : Word} {n : Nat}

/-- Step resets its counters and advances the script index to two. -/
def checking (m : Memory) (vm : Word) : Memory := storeLE 8 (resetCounters m vm) (vm + 152) 2

/-- Step keeps the slice of the redeem script in its frame. -/
def redeeming (m : Memory) (sp data len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 216) data) (sp + 96) len) (sp + 112) cap

/-- With the P2SH marker set, Step checks the result of the locking script. -/
theorem checkCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (second : readLE m (vm + 152) 8 = 1) (marked : readLE m (vm + 82) 1 = 1) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64EngineStepBase + 422 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = 0 ∧
      t.mem = checking m vm := by
  refine follow (ignoreDrop mapped ex safe frame aligned write align top saved) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at_, sp1, g1, arg, mem⟩
  dsimp only at at_ sp1 g1 arg mem
  subst pc m1
  have i1 : Mapped btcdRV64EngineStepBase btcdRV64EngineStep (resetCounters m vm) :=
    (mapped.afterStore 8 0 (safe.storeField 376 8 (by decide))).afterStore 8 0
      (safe.storeField 160 8 (by decide))
  have index : readLE (resetCounters m vm) (vm + 152) 8 = 1 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact second
  have marker : readLE (resetCounters m vm) (vm + 82) 1 = 1 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact marked
  rv_window i1 ex
  rw [arg, index]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window i1 ex
  rv_window i1 ex
  rw [arg, marker]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window i1 ex
  simp only [arg, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have i2 := i1.afterStore 8 2 (safe.storeField 152 8 (by decide))
  rv_window i2 ex
  exact ⟨_, .refl, rfl, rfl, sp1, g1, arg, rfl, rfl⟩

private theorem tail (q off : Word) (n : Nat) :
    24 * word (n + 1) + (-24 + (q + off)) = q + word (24 * n) + off := by
  have scale : word (24 * n) = 24 * word n := by rw [word, word, BitVec.ofNat_mul]; rfl
  rw [show word (n + 1) = word n + 1 by rw [word, BitVec.ofNat_add]; rfl, scale, BitVec.mul_comm,
    BitVec.add_mul, show (1 : Word) * 24 = 24 by decide, BitVec.add_assoc, ← BitVec.add_assoc 24,
    show (24 : Word) + -24 = 0 by decide, show 0 + (q + off) = q + off from BitVec.zero_add _,
    BitVec.mul_comm, ← BitVec.add_assoc, BitVec.add_comm _ q]

/-- After a nil error Step passes the last saved header to checkScriptParses. -/
theorem parseCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (store : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm)
    (slice : readLE m (vm + 264) 8 = q ∧ readLE m (vm + 272) 8 = word (n + 1))
    (few : n + 1 < 2 ^ 31) (header : SliceAt m (q + word (24 * n)) data len cap)
    (array : Span p.readable q (24 * (n + 1))) (arrayAligned : q.toNat % 8 = 0)
    (away : DisjointRead sp 296 q (24 * (n + 1))) (apart : DisjointRead sp 296 vm 440)
    (version : readLE m (vm + 80) 2 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 422, r, m⟩ fun t =>
      t.pc = btcdRV64CheckScriptParsesBase ∧ t.regs 1 = btcdRV64EngineStepBase + 480 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = data ∧ t.regs 12 = len ∧
      t.regs 13 = cap ∧ t.mem = redeeming m sp data len cap := by
  rv_window mapped ex
  rw [nil, ite_eq_right (by decide)]
  rv_window mapped ex
  have less : (word (n + 1) + -1).toNat < (word (n + 1)).toNat := by
    have eq : word (n + 1) + -1 = word n := by
      rw [word, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rw [eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [BitVec.ofNat_eq_ofNat] at saved slice
  simp only [top, BitVec.ofNat_eq_ofNat, saved, slice]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr less)]
  have row : Span p.readable (q + word (24 * n)) 24 := array.field (24 * n) 24 (by omega)
  have rowAligned : (q + word (24 * n)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]; omega
  have cell (off : Word) (fits : off.toNat + 8 ≤ 24) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (q + word (24 * n) + off) 8 :=
    Spend.rvSlot row rowAligned fits (by decide) even
  have rowAway : DisjointRead sp 296 (q + word (24 * n)) 24 :=
    away.field (24 * n) 24 (by omega)
  have first : 24 * word (n + 1) + (-24 + q) = q + word (24 * n) := by
    have eq := tail q 0 n
    rwa [plus_zero, plus_zero] at eq
  have start := cell 0 (by decide) (by decide)
  obtain ⟨d0, d1, d2⟩ := header
  rw [plus_zero] at start d0
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, slice, store64] at first ⊢
  rw [first, d0]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), start,
    Spend.rvSlot store aligned (by decide) (by decide) (by decide), ?_⟩
  have i1 := mapped.afterStore 8 data (safe.storeField 216 8 (by decide))
  have keep {a : Word} (off : Word) (fits : off.toNat + 8 ≤ 296) (m' : Memory) (v x : Word)
      (gap : DisjointRead sp 296 a 8) (old : readLE m' a 8 = x) :
      readLE (storeLE 8 m' (sp + off) v) a 8 = x :=
    ((gap.storeField off.toNat 8 fits |> fun h => by
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h : DisjointRead (sp + off) 8 a 8).read_store
        _ _).trans old
  have e1 := keep 216 (by decide) m data _ (rowAway.field 8 8 (by decide)) d1
  have e2 := keep 216 (by decide) m data _ (rowAway.field 16 8 (by decide)) d2
  simp only [BitVec.ofNat_eq_ofNat] at e1 e2
  rv_window i1 ex
  simp only [top, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, e1, store64] at cell ⊢
  refine ⟨cell 8 (by decide) (by decide),
    Spend.rvSlot store aligned (by decide) (by decide) (by decide), ?_⟩
  have i2 := i1.afterStore 8 len (safe.storeField 96 8 (by decide))
  have e3 := keep 96 (by decide) _ len _ (rowAway.field 16 8 (by decide)) e2
  simp only [BitVec.ofNat_eq_ofNat] at e3
  rv_window i2 ex
  simp only [top, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, e3, store64]
  refine ⟨cell 16 (by decide) (by decide),
    Spend.rvSlot store aligned (by decide) (by decide) (by decide), ?_⟩
  have i3 := i2.afterStore 8 cap (safe.storeField 112 8 (by decide))
  have fields : readLE (redeeming m sp data len cap) (vm + 80) 2 = 0 := by
    have f (off : Nat) (fits : off + 8 ≤ 296) :=
      (apart.storeField off 8 fits).field 80 2 (by decide)
    exact ((f 112 (by decide)).read_store _ _).trans
      (((f 96 (by decide)).read_store _ _).trans
        (((f 216 (by decide)).read_store _ _).trans version))
  have half : DataAccess p.readable (vm + 80) 2 := by
    have even := (Spend.rvSlot (off := 80) (n := 8) read align (by decide) (by decide)
      (by decide)).1
    exact ⟨by omega, read.field 80 2 (by decide)⟩
  rv_window i3 ex
  exact ⟨half, _, .refl, rfl, rfl, top, rfl, fields, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
