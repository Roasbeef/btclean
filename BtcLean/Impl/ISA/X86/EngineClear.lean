import BtcLean.Impl.ISA.X86.NewEngine
import BtcLean.Impl.ISA.RV64.EngineClear

/-!
  # Clearing the x86-64 Go engine

  Six iterations each write 64 bytes using XMM15. Four trailing stores
  cover another 56 bytes because the last store overlaps its predecessor.
  The loop counter is a 32-bit value and the zero flag controls the back edge.

  Checked claims:
  * The checked loop terminates and clears exactly 440 bytes.
  * The outgoing pointer is in RCX and the caller registers are preserved.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (clear_adjacent)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {a fs : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem more {n width : Nat} {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (safe : DisjointRead a width btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (fits : n ≤ width)
    (run : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine (storeLE n m a 0) →
      CheckedArrives p ⟨addr, r, f, storeLE n m a 0, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, storeLE n m a 0, fs⟩ post :=
  run (mapped.afterStore n 0 (fun j hj => fits.trans (safe j hj)))

local macro "continueClear " mapped:ident safe:ident : tactic =>
  `(tactic|
    (apply more $mapped $safe (by decide)
     intro current
     x86_block current))

private theorem pass (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead a 64 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable a 64) (ptr : r 0 = a)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 269, r, f, m, fs⟩ (fun t =>
      let count := ((r 2 - 1).truncate 32).zeroExtend 64
      t.pc = (if count != 0 then btcdAMD64NewEngineBase + 269
        else btcdAMD64NewEngineBase + 296) ∧
      t.regs = put (put r 0 (a + 64)) 2 count ∧ t.fsBase = fs ∧ t.mem = storeLE 64 m a 0) := by
  x86_block mapped
  simp only [zeroAdd, addZero, ptr, lo, hi]
  refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
  erw [clear_adjacent _ a 8 8 (by decide)]
  iterate 3
    continueClear mapped safe
    simp only [zeroAdd, ptr, lo, hi, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    erw [clear_adjacent _ a _ 8 (by decide), clear_adjacent _ a _ 8 (by decide)]
  continueClear mapped safe
  simp only [ptr]
  refine ⟨?_, _, .refl, rfl, ?_, rfl, rfl⟩
  · dsimp only
    split <;> decide
  · simp

private theorem tail (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead a 56 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable a 56) (ptr : r 0 = a)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 296, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 315 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = storeLE 56 m a 0) := by
  x86_block mapped
  simp only [zeroAdd, addZero, ptr, lo, hi]
  refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
  erw [clear_adjacent _ a 8 8 (by decide)]
  iterate 2
    continueClear mapped safe
    simp only [zeroAdd, ptr, lo, hi, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    erw [clear_adjacent _ a _ 8 (by decide), clear_adjacent _ a _ 8 (by decide)]
  continueClear mapped safe
  simp only [zeroAdd, ptr, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have same : storeLE 8 (storeLE 48 m a 0) (a + 40) 0 = storeLE 48 m a 0 := by
    have prev : storeLE 8 (storeLE 40 m a 0) (a + 40) 0 = storeLE 48 m a 0 :=
      clear_adjacent m a 40 8 (by decide)
    rw [← prev]
    exact BtcLean.Impl.Btcd.RiscV.store64_twice ..
  erw [same, clear_adjacent _ a 48 8 (by decide)]
  exact ⟨by change (btcdAMD64NewEngineBase + 315).toNat < 2 ^ 47; decide,
    _, .refl, rfl, rfl, rfl, rfl⟩

private theorem blocks (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead a 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable a 440)
    (n i : Nat) (size : i + 64 * n = 384)
    (ptr : r 0 = a + word i) (count : r 2 = word n) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p
      ⟨if n = 0 then btcdAMD64NewEngineBase + 296 else btcdAMD64NewEngineBase + 269,
        r, f, storeLE i m a 0, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 315 ∧ t.fsBase = fs ∧ t.mem = storeLE 440 m a 0 ∧
      ∀ j, j ≠ 0 → j ≠ 2 → t.regs j = r j) := by
  induction n generalizing i r f with
  | zero =>
    have offset : i = 384 := by omega
    subst i
    have now := mapped.afterStore 384 0 (a := a)
      (fun j hj => le_trans (by decide : 384 ≤ 440) (safe j hj))
    obtain ⟨user, t, run, pc, regs, tls, heap⟩ := tail (fs := fs) (f := f)
      now ex (safe.storeField 384 56 (by decide)) (write.field 384 56 (by decide)) ptr lo hi
    rw [clear_adjacent _ _ _ _ (by decide)] at heap
    exact ⟨user, t, run, pc, tls, heap, fun _ _ _ => by rw [regs]⟩
  | succ n ih =>
    have now := mapped.afterStore i 0 (a := a)
      (fun j hj => le_trans (by omega : i ≤ 440) (safe j hj))
    obtain ⟨user, ⟨pc, regs, flags, heap, tls⟩, run, result⟩ :=
      pass (fs := fs) (f := f) now ex (safe.storeField i 64 (by omega))
        (write.field i 64 (by omega)) ptr lo hi
    dsimp only at result
    obtain ⟨dest, change, segment, cleared⟩ := result
    have small : n < 6 := by omega
    have dec : ((r 2 - 1).truncate 32).zeroExtend 64 = word n := by
      rw [count]
      interval_cases n <;> decide
    rw [dec] at dest change
    have next : pc = (if n = 0 then btcdAMD64NewEngineBase + 296
        else btcdAMD64NewEngineBase + 269) := by
      rw [dest]
      interval_cases n <;> decide
    rw [clear_adjacent _ _ _ _ (by omega)] at cleared
    clear dest
    subst pc regs heap tls
    have step : put (put r 0 (a + word i + 64)) 2 (word n) 0 = a + word (i + 64) := by
      simp only [put_apply, word, BitVec.add_assoc, BitVec.ofNat_add]
      rfl
    obtain ⟨_, t, rest, pc, segment, heap, keep⟩ := ih (f := flags)
      (i + 64) (by omega) step rfl lo hi
    refine ⟨user, t, run.trans rest, pc, segment, heap, ?_⟩
    intro j a b
    rw [keep j a b]
    simp only [put_apply, a, b, ↓reduceIte]

/-- Beginning at the return link from newobject with XMM15 zero, the
linked constructor clears all 440 bytes of the engine. The resulting
RCX contains the original pointer. RSP, RBP, R14, XMM15 and FS survive. -/
theorem clearEngine (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead (r 0) 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable (r 0) 440)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 261, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 315 ∧ t.regs 1 = r 0 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.fsBase = fs ∧ t.mem = storeLE 440 m (r 0) 0) := by
  x86_block mapped 269
  have start := blocks (r := put (put r 1 (r 0)) 2 6) (f := f) (fs := fs)
    mapped ex safe write 6 0 (by decide) (BitVec.add_zero _).symm rfl lo hi
  have empty : storeLE 0 m (r 0) 0 = m := by
    funext x
    simp [storeLE]
  rw [empty] at start
  obtain ⟨user, t, run, pc, tls, heap, keep⟩ := start
  refine ⟨user, t, run, pc, ?_, ?_, ?_, ?_, ?_, ?_, tls, heap⟩
  all_goals
    rw [keep _ (by decide) (by decide)]
    first | rfl | exact lo | exact hi

end BtcLean.Impl.ISA.X86.NewEngine
