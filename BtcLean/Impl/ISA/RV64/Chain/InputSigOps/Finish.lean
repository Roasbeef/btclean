import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Saved
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
# The end of Core's witness count for an input

`CountWitnessSigOps` returns the count that it has in S0. Before that it frees the
vector for the program.

Checked claims:

* `inputEnd`: the end of the function gives the count to the caller.
* `inputFree`: the same with a vector in front of it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d s : Word} {program sig lock data : List UInt8} {witness : List (List UInt8)}
  {flags : Flags} {v c n cost spent : Nat} {m mid heap : Memory}

/-- What the function returns: the low half of the count `n`. -/
def InputBack (H : Heap (Data p)) (r : Nat → Word) (n cost : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64CountWitnessSigOpsBase, r, m⟩ [(r 2 - 4416#64, 4416)] fun q heap =>
    Since H [] [(r 2 - 4416#64, 4416)] cost m heap ∧ q 10 = BitVec.ofNat 64 (n % 2 ^ 32)

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem inputEnd (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416))
    (saved : InputSaved p lib cell r heap)
    (since : Since H [] [(r 2 - 4416#64, 4416)] cost m heap) (u2 : u 2 = r 2 - 208#64)
    (u18 : u 18 = cell) (u8 : u 8 = BitVec.ofNat 64 (n % 2 ^ 32))
    (kept : Keeps [3, 4, 26, 27] u r) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 138#64, u, heap⟩ (InputBack H r n cost m) := by
  have code' := saved.code .countWitnessSigOps
  obtain ⟨host, _, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_ since.keeps ⟨since, ?_⟩
  · rv_fact
  · rv_keeps
  · rv_fact

/-- The function has the count `n` and the vector for the program. -/
def InputCounted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (n spent : Nat) (t : State) : Prop :=
  t.pc = coreRV64CountWitnessSigOpsBase + 122#64 ∧ t.regs 2 = r 2 - 208#64 ∧
    t.regs 18 = cell ∧ t.regs 8 = BitVec.ofNat 64 (n % 2 ^ 32) ∧ Keeps [3, 4, 26, 27] t.regs r ∧
    InputSaved p lib cell r t.mem ∧ ∃ data b c,
      HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m spent data b c t.mem

set_option maxRecDepth 65536 in
/-- The return of the vector for the program. -/
theorem inputFree (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416))
    (taken : H.Owned m (r 2 - 4416#64) 4416) {t : State}
    (now : InputCounted p lib H cell r m n spent t) (few : spent ≤ cost) :
    Leads p lib t (InputBack H r n cost m) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u2, u18, u8, kept, saved, data, b, c, held⟩ := now
  dsimp only at at_ u2 u18 u8 kept saved held
  subst at_
  have first := held.vector.first
  have edge := held.vector.edge
  have code' := saved.code .countWitnessSigOps
  rv_run code' 138
  refine leads_branch (fun null => ?_) fun some => ?_
  · exact inputEnd link stack saved (held.since.less few) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps)
  rv_run code' 138
  rw [add_sub_cancel_word]
  obtain ⟨_, zero⟩ | ⟨pos, nonzero, live⟩ := held.vector.live
  · exact absurd zero some
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have limit : c < 2 ^ 64 := held.vector.small.trans_lt (by decide)
  rv_heap (leads_delete (n := c) cover) with w fin same keeps _
  have release : H.Release [(r 2 - 208#64 - 4096#64, 4096)] heap fin b c := by assumption
  rw [show r 2 - 208#64 - 4096#64 = r 2 - 4304#64 by rw [BitVec.sub_sub]; rfl] at release
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have low : Part (r 2 - 4304#64, 4096) (r 2 - 4416#64, 4416) := by region
  have gone := Since.release release
  have offFrame : Apart (b, c) (r 2 - 104#64, 104) := (held.away taken).mono_right (by region)
  have saved := saved.copied (by assumption) (keeps_copy gone.keeps
    (taken_part mine (by region)) (by simpa using ⟨offFrame, by region⟩))
  have since := held.since.trans gone (by simpa using ⟨pos, held.fresh⟩) (by simpa using .inl low)
  exact inputEnd link stack saved (since.less (by omega)) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
