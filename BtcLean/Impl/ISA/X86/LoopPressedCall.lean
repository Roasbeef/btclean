import BtcLean.Impl.ISA.X86.LoopPressed

/-!
  # A call from the loop with more than 1,000 items on x86-64

  Checked claims:
  * If the loop calls a function that leaves an error or too many items, then
    the caller gets this result for its own memory.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {j : Job} {lib : Library} {v : Visit} {J : Word → Prop} {n : Nat} {fn ret : Word}
  {args : Args} {m : Memory} {t : State}

/-- A routine with a frame of `n` bytes calls a function, and the function leaves an error or too
many items. -/
theorem pressed_here (large : 40 ≤ n ∧ n % 8 = 0) (poised : Poised (j.under (n + 8)) v m)
    (crammed : Crammed j v J m) (user : Canonical j.p)
    (enters : Enters fn ret (v.a.sp - word n) v.g m t) (low : ret.toNat < 2 ^ 47)
    (pass : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs) {err : Word → Word}
    (run : Pressed j (v.lower (n + 8)) J fn args t → Served j.p lib (fun u => Back t u ∧
      Overrun j (v.lower (n + 8)) t.mem (err (u.regs 0)) u.mem) t) :
    Served j.p lib (fun u => Runs ret (v.a.sp - word n) v.g u ∧
      Overrun j v m (err (u.regs 0)) u.mem ∧ ∀ x, J x → u.mem x = m x) t := by
  have deep : j.need + (n + 8) ≤ v.a.depth := poised.area.1
  have top := poised.area.2
  have down : v.a.sp - word n - 8 = v.a.sp - word (n + 8) := by
    rw [word, word, BitVec.ofNat_add]
    exact BitVec.sub_sub _ _ _
  have writes : Changes [(v.a.sp - word (n + 8), n + 8), slots v.a.sp] m t.mem := by
    rw [enters.2, down]
    exact .store (off := 0) (List.mem_cons_self) (by omega) (BitVec.add_zero _).symm _ _
  have same := area_writes poised.frame.held (by omega) (by omega) writes
  have link : readLE t.mem (v.a.sp - word (n + 8)) 8 = ret := by
    rw [enters.2, down]
    exact Scan.read_eight _ _ _
  refine (run {
    run := by
      have := enters.1
      rwa [down] at this
    canonical := by
      change (readLE t.mem (v.a.sp - word (n + 8)) 8).toNat < _
      rwa [link]
    user := user
    args := pass
    poised := poised.lower same (by omega)
    crammed := crammed.lower poised same }).mono fun u ⟨back, done⟩ => ?_
  have all : Overrun j v m (err (u.regs 0)) u.mem :=
    Overrun.raise (j := j) poised (by omega) writes done
  exact ⟨enters.back back, all,
    Overrun.inputs (j := j) { poised with area := ⟨by omega, top⟩ } crammed all⟩

end BtcLean.Impl.ISA.X86.Loop
