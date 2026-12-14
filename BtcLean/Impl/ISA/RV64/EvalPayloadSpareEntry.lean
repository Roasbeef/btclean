import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.EvalCopyCall
import BtcLean.Impl.ISA.RV64.StackCopyReturn

/-!
  # The in-place RV64 data-push branch

  When the main stack has room the interpreter constructs the next
  vector in its unused slot. The linked path clears the slot before
  requesting the payload length from operator new.

  Checked claims:
  * MINIMALDATA off and unequal end pointers select this branch.
  * The request passes the reader length and the actual return link.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

/-- The stack, script and loop registers survive both C++ calls. -/
def Held (r regs : Nat → Word) : Prop :=
  ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 27] → regs j = r j

/-- The interpreter zeroes the middle pointer before the other two. -/
def blank (m : Memory) (slot : Word) : Memory :=
  store64 (store64 (store64 m (slot + 8) 0) slot 0) (slot + 16) 0

/-- A write to an aligned field leaves the interpreter image mapped. -/
theorem writeWord {a value pc : Word} {post : State → Prop}
    (ex : TextAccess p base coreRV64EvalScript.size)
    (ok : DataAccess p.writable a 8)
    (mapped : Text.Mapped base coreRV64EvalScript m)
    (run : Text.Mapped base coreRV64EvalScript (store64 m a value) →
      CheckedArrives p ⟨pc, regs, store64 m a value⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, regs, store64 m a value⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m value).trans (mapped i hi)

set_option maxHeartbeats 2100000 in
-- Decode through all three stores, both length tests and the linked request.
/-- A legal nonempty push into a spare slot reaches the allocation
entry with the exact byte length and return link. The stack end
does not advance until after the copy. -/
theorem request (mapped : Text.Mapped base coreRV64EvalScript m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (read : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (header : Output.Header m (r 9) array slot stop) (room : slot ≠ stop)
    (write : Span p.writable slot 24) (wa : slot.toNat % 8 = 0)
    (off : readLE m (r 2 + 112) 8 = 0)
    (input : readLE m (r 2 + 320) 8 = buf + word n)
    (start : readLE m (r 2 + 312) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p ⟨base + 1146, r, m⟩ (fun t =>
      t.pc = base + 0x20f6be ∧ t.regs 1 = base + 1214 ∧ t.regs 10 = word n ∧
      Held r t.regs ∧ t.regs 8 = slot ∧ t.regs 20 = word n ∧ t.mem = blank m slot) := by
  rv_window mapped ex
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [off, ite_eq_left (by decide)]
  rv_window mapped ex
  refine ⟨Spend.rvSlot read sa (by decide) (by decide) (by decide),
    Spend.rvSlot read sa (by decide) (by decide) (by decide), ?_⟩
  rw [header.2.1, header.2.2, ite_eq_right (by simpa using room)]
  rv_window mapped ex
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [input, start]
  refine writeWord ex (Spend.rvSlot write wa (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  refine writeWord ex ⟨wa, by simpa using write.field 0 8 (by decide)⟩ first ?_
  intro second
  rv_window second ex
  refine writeWord ex (Spend.rvSlot write wa (by decide) (by decide) (by decide)) second ?_
  intro cleared
  rv_window cleared ex
  have diff : buf + word n - buf = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have ne : buf + word n ≠ buf := by
    intro eq
    rw [eq, BitVec.sub_self] at diff
    have zero := congrArg BitVec.toNat diff
    simp only [word, BitVec.toNat_ofNat] at zero
    omega
  rw [ite_eq_right (by simpa using ne), diff]
  rv_window cleared ex
  have nonneg : ¬ (word n).toInt < BitVec.toInt (0 : Word) := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  rw [ite_eq_left (by simpa using nonneg)]
  rv_window cleared ex
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
