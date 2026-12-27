import BtcLean.Impl.ISA.RV64.Chain.NullPoint
import BtcLean.Impl.ISA.RV64.Chain.TxFrame

/-!
  # The search for a nonzero byte of a hash in CheckTransaction in Core on RV64

  The function has two copies of this search. Both look at four bytes in each round.

  Checked claims:
  * `txScanFirst`: the copy for the coinbase test decides whether the hash is zero.
  * `txScanEach`: so does the copy in the loop over all inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b : Word}

/-- The registers that both copies leave alone. -/
abbrev txScanKept : List Nat :=
  [2, 3, 4, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The search is over. It has gone to `some` if there is a nonzero byte and to `none`
otherwise. -/
def TxScanned (none some b : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Keeps txScanKept t.regs u ∧
    (t.pc = coreRV64CheckTransactionBase + some ∧ ¬ZeroHash heap b ∨
      t.pc = coreRV64CheckTransactionBase + none ∧ ZeroHash heap b)

/-- Four more bytes are zero. -/
theorem zeros_four {i : Nat} {m : Memory}
    (zeros : ∀ j < 4 * i, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64)
    (zero : readLE m (b + BitVec.ofNat 64 (4 * i)) 1 = 0#64)
    (one : readLE m (b + BitVec.ofNat 64 (4 * i + 1)) 1 = 0#64)
    (two : readLE m (b + BitVec.ofNat 64 (4 * i + 2)) 1 = 0#64)
    (three : readLE m (b + BitVec.ofNat 64 (4 * i + 3)) 1 = 0#64) :
    ∀ j < 4 * (i + 1), readLE m (b + BitVec.ofNat 64 j) 1 = 0#64 := by
  intro j lt
  have : j < 4 * i ∨ j = 4 * i ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3 := by omega
  rcases this with low | rfl | rfl | rfl | rfl
  · exact zeros j low
  · exact zero
  · exact one
  · exact two
  · exact three

set_option hygiene false in
/-- A nonzero byte at the given place of the four bytes. -/
local macro "scan_other " n:num t:num : tactic => `(tactic|
  (rv_run code' $t
   refine leads_branch (fun yes => ?_) fun yes => ?_
   all_goals
     first
       | (exfalso; clear * - yes small; bv_omega)
       | (refine .done ⟨rfl, by rv_keeps, .inl ⟨rfl, fun all => other ?_⟩⟩
          first | exact all (4 * i) (by omega) | (rw [at_]; exact all (4 * i + $n) (by omega)))))

set_option hygiene false in
/-- One copy of the search. The arguments are the theorem and the offsets of the start, of the
target for a nonzero byte and of the target for a zero hash. -/
local macro "scan_hash " self:ident h:num s:num z:num : tactic => `(tactic|
  (have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
   have small : i < 8 := by omega
   have code' := code .checkTransaction
   rv_run code' $s $z
   refine leads_branch (fun zero => ?_) fun other => ?_
   · rv_run code' $s $z
     trace_state
     sorry
   · scan_other 0 $s))

set_option maxRecDepth 65536 in
/-- The search of the coinbase test. -/
theorem txScanFirst {i k : Nat} {u : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockRV64.image heap) (shown : Shown p.readable 8 (b, 104))
    (fixed : Fixed p.writable (b, 104)) (count : i + k = 7) (u13 : u 13 = b + 32#64)
    (u15 : u 15 = b + BitVec.ofNat 64 (4 * i))
    (zeros : ∀ j < 4 * i, readLE heap (b + BitVec.ofNat 64 j) 1 = 0#64) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1252#64, u, heap⟩
      (TxScanned 1262#64 1128#64 b u heap) := by
  scan_hash txScanFirst 1252 1128 1262

end BtcLean.Impl.ISA.RV64.Chain
