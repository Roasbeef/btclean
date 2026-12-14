import BtcLean.Impl.ISA.X86.GetOpPayload
import BtcLean.Impl.ISA.Frame

/-!
  # Allocation calls in the x86-64 GetScriptOp

  When the output vector is too small, the reader saves two words across
  each call. The claims end on entry to the pinned runtime symbols.

  Checked claims:
  * The reader requests the payload length from operator new.
  * For a non-null old buffer, sized delete receives its start and capacity.
  * Both calls set their own return addresses and preserve all other
    general registers except for argument setup and the stack adjustment.
  * A supplied map checks both spills, each pushed link and the call targets.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {base old fs : Word} {m : Memory} {n cap : Nat} {r : Nat → Word}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The requested byte count reaches the allocator with checked spills,
pushed link and canonical control transfer under a permission map. -/
theorem allocWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (target : Need mode (fun _ =>
      (base - coreAMD64GetOpBase + coreAMD64OperatorNewBase).toNat < 2 ^ 47))
    (write : Need mode (fun a => UserSpan a.writable (r 4) 16 ∧
      UserSpan a.writable (r 4 - 8) 8))
    (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead (r 4) 16 base coreAMD64GetOp.size)
    (len : r 1 = word n) (arg : r 8 = word n) (fit : n < 2 ^ 31) :
    ArrivesWith mode ⟨base + 384, r, f, m, fs⟩ fun t =>
      t.pc = base - coreAMD64GetOpBase + coreAMD64OperatorNewBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = word n ∧ t.fsBase = fs ∧
      t.mem = store64 (store64 (store64 m (r 4 + 8) (r 6)) (r 4) (r 8))
        (r 4 - 8) (base + 409) ∧
      ∀ j, j ≠ 4 → j ≠ 7 → t.regs j = r j := by
  have signed : ((r 1).truncate 32).toInt = (n : Int) := by
    rw [len, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
      ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  x86_block hm
  rw [signed, ite_eq_right (by simp)]
  x86_block hm
  simp only [zeroAdd]
  refine ⟨fun a h => (write a h).1.field 8 8 (by decide), ?_⟩
  have one := mapped_store (off := 8) (n := 8) (v := r 6) safe (by decide) hm
  x86_block one
  simp only [zeroAdd, addZero]
  refine ⟨fun a h => by simpa using (write a h).1.field 0 8 (by decide), ?_⟩
  have two := one.afterStore (a := r 4) 8 (r 8)
    (fun i hi => le_trans (by decide : 8 ≤ 16) (safe i hi))
  x86_block two
  refine ⟨fun a h => (write a h).2, ?_⟩
  refine ArrivesWith.refl ?_ ⟨?_, rfl, arg, rfl, rfl, ?_⟩
  · intro a h
    dsimp only
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at target
    exact target a h
  · dsimp only
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  · intro j stack dst
    simp [put_apply, stack, dst]

/-- A represented payload length passes the sign test. The reader requests
that many bytes in RDI, saving RSI and R8 before CALL pushes its return PC. -/
theorem alloc (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead (r 4) 16 base coreAMD64GetOp.size)
    (len : r 1 = word n) (arg : r 8 = word n) (fit : n < 2 ^ 31) :
    Arrives ⟨base + 384, r, f, m, fs⟩ fun t =>
      t.pc = base - coreAMD64GetOpBase + coreAMD64OperatorNewBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = word n ∧ t.fsBase = fs ∧
      t.mem = store64 (store64 (store64 m (r 4 + 8) (r 6)) (r 4) (r 8))
        (r 4 - 8) (base + 409) ∧
      ∀ j, j ≠ 4 → j ≠ 7 → t.regs j = r j :=
  allocWithAccess (mode := none) (by simp [Need]) (fun _ h => nomatch h) (by simp [Need])
    f hm safe len arg fit

/-- The old pointer and capacity reach sized delete with access checks
on the header loads, spills, pushed link and control transfer. -/
theorem releaseWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (target : Need mode (fun _ =>
      (base - coreAMD64GetOpBase + coreAMD64SizedDeleteBase).toNat < 2 ^ 47))
    (write : Need mode (fun a => UserSpan a.writable (r 4) 16 ∧
      UserSpan a.writable (r 4 - 8) 8))
    (read : Need mode (fun a => UserSpan a.readable (r 3) 24))
    (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead (r 4) 16 base coreAMD64GetOp.size)
    (ptr : readLE m (r 3) 8 = old) (nonnull : old ≠ 0)
    (limit : readLE m (r 3 + 16) 8 = old + word cap) :
    ArrivesWith mode ⟨base + 450, r, f, m, fs⟩ fun t =>
      t.pc = base - coreAMD64GetOpBase + coreAMD64SizedDeleteBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = old ∧ t.regs 6 = word cap ∧ t.fsBase = fs ∧
      t.mem = store64 (store64 (store64 m (r 4 + 8) (r 0)) (r 4) (r 8))
        (r 4 - 8) (base + 479) ∧
      ∀ j, j ≠ 4 → j ≠ 7 → j ≠ 6 → t.regs j = r j := by
  x86_block hm
  simp only [zeroAdd, addZero, ptr, ite_eq_right (by simpa using nonnull : (old == 0) ≠ true)]
  refine ⟨fun a h => by simpa using (read a h).field 0 8 (by decide), ?_⟩
  x86_block hm
  simp only [zeroAdd]
  refine ⟨fun a h => (read a h).field 16 8 (by decide),
    fun a h => (write a h).1.field 8 8 (by decide), ?_⟩
  have one := mapped_store (off := 8) (n := 8) (v := r 0) safe (by decide) hm
  x86_block one
  simp only [zeroAdd, addZero]
  refine ⟨fun a h => by simpa using (write a h).1.field 0 8 (by decide), ?_⟩
  have two := one.afterStore (a := r 4) 8 (r 8)
    (fun i hi => le_trans (by decide : 8 ≤ 16) (safe i hi))
  x86_block two
  refine ⟨fun a h => (write a h).2, ?_⟩
  refine ArrivesWith.refl ?_ ⟨?_, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · intro a h
    dsimp only
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at target
    exact target a h
  · dsimp only
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  · dsimp only
    rw [limit, BitVec.add_comm old, BitVec.add_sub_cancel]
    rfl
  · intro j stack ptrArg sizeArg
    simp [put_apply, stack, ptrArg, sizeArg]

/-- The reader passes the old allocation and its capacity in RDI and RSI.
It saves the new allocation and length before CALL pushes its return PC. -/
theorem release (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead (r 4) 16 base coreAMD64GetOp.size)
    (ptr : readLE m (r 3) 8 = old) (nonnull : old ≠ 0)
    (limit : readLE m (r 3 + 16) 8 = old + word cap) :
    Arrives ⟨base + 450, r, f, m, fs⟩ fun t =>
      t.pc = base - coreAMD64GetOpBase + coreAMD64SizedDeleteBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = old ∧ t.regs 6 = word cap ∧ t.fsBase = fs ∧
      t.mem = store64 (store64 (store64 m (r 4 + 8) (r 0)) (r 4) (r 8))
        (r 4 - 8) (base + 479) ∧
      ∀ j, j ≠ 4 → j ≠ 7 → j ≠ 6 → t.regs j = r j :=
  releaseWithAccess (mode := none) (by simp [Need]) (fun _ h => nomatch h) (by simp [Need])
    (by simp [Need]) f hm safe ptr nonnull limit

end BtcLean.Impl.ISA.X86.GetOp
