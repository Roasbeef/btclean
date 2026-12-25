import BtcLean.Impl.ISA.LoopChain
import BtcLean.Impl.ISA.LoopLanded
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # An opcode function of btcd that calls another one on x86-64

  The caller has a frame of `k` bytes at `v.a.sp - word k`. The return address
  of the call lies below it.

  Checked claims:
  * A function that keeps to the contract below the frame gives a result for the
    caller, and it keeps the known words of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {j : Job} {lib : Library} {v : Visit} {fn ret : Word} {args : Args} {rule : StackRule}
  {t : State} {k : Nat} {m : Memory}

/-- The function that the caller calls from its frame does what `rule` says. -/
theorem nested_call (given : Given (j.under (k + 8)) v m) (user : Canonical j.p)
    (enters : Enters fn ret (v.a.sp - word k) v.g m t) (low : ret.toNat < 2 ^ 47)
    (size : 40 ≤ k) (even : k % 8 = 0)
    (pass : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs)
    (run : StackRuns j lib fn args v.op rule) :
    Served j.p lib (fun u => Runs ret (v.a.sp - word k) v.g u ∧
      StackAfter (j.under (k + 8)) v m (rule v.data.bytes v.st.stack) (u.regs 0) u.mem ∧
      ∀ off n, 40 ≤ off → off + n ≤ k + 48 →
        readLE u.mem (v.a.sp - word k + word off) n = readLE m (v.a.sp - word k + word off) n)
      t := by
  have deep : j.need + (k + 8) ≤ v.a.depth := given.area.1
  have top := given.area.2
  have down : v.a.sp - word k - 8 = v.a.sp - word (k + 8) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.sub_sub]
    rfl
  have writes : Changes [(v.a.sp - word (k + 8), 8)] m t.mem := by
    rw [enters.2, down]
    exact .store (off := 0) (List.mem_cons_self) (by decide) (BitVec.add_zero _).symm _ _
  have wide : Changes [(v.a.sp - word (k + 8), k + 8), slots v.a.sp] m t.mem := by
    rw [enters.2, down]
    exact .store (off := 0) (List.mem_cons_self) (by omega) (BitVec.add_zero _).symm _ _
  have same := area_writes given.frame.held (by omega) (by omega) wide
  have lower := given.lower same (by omega)
  have link : readLE t.mem (v.a.sp - word (k + 8)) 8 = ret := by
    rw [enters.2, down]
    exact Scan.read_eight _ _ _
  refine (run (v.lower (k + 8)) t rfl {
    run := by
      have := enters.1
      rwa [down] at this
    canonical := by
      change (readLE t.mem (v.a.sp - word (k + 8)) 8).toNat < _
      rwa [link]
    user := user
    args := pass
    given := lower }).mono fun u ⟨back, done⟩ =>
      ⟨enters.back back, StackAfter.raise given (by omega) wide done, fun off n least most => ?_⟩
  have at_ : v.a.sp - word k + word off = v.a.sp - word (k + 8) + word (off + 8) := by
    rw [← down, word, word, word, Nat.add_comm off, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact congrArg (· + _) (BitVec.sub_add_cancel _ _).symm
  rw [at_]
  refine (spent_frame (given.touch same).frame (by omega) (by omega) done.1 (fun x hit => ?_)
    (by omega) (by rw [top]; omega)).trans (writes.read ?_)
  · intro r mem
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := r) inside
    exact hit ((given.holds.owned r (stack_cell mem)).off.2 o lt)
  · intro r mem i lt
    obtain rfl := List.mem_singleton.mp mem
    have := given.frame.held.deep
    have := (given.frame.held.base given.frame.held.write).1
    dsimp only
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.X86.Loop
