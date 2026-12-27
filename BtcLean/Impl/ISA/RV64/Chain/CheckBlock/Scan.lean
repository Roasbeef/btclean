import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.TxScan

/-!
  # The search for a nonzero byte of a hash in CheckBlock in Core on RV64

  The coinbase test of the later transactions has its own copy of the search. It looks at
  four bytes in each round.

  Checked claims:
  * `scan`: the copy decides whether the hash is zero.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b : Word} {i : Nat} {u q : Nat → Word}
  {heap : Memory}

/-- The search is over. -/
def Scanned (b : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Keeps txScanKept t.regs u ∧
    (t.pc = coreRV64CheckBlockBase + 428#64 ∧ ¬ZeroHash heap b ∨
      t.pc = coreRV64CheckBlockBase + 504#64 ∧ ZeroHash heap b)

/-- What holds at the start of round `i`. -/
structure Scanning (p : Permissions) (b : Word) (i : Nat) (u q : Nat → Word) (heap : Memory) :
    Prop where
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The input. -/
  shown : Shown p.readable 8 (b, 104)
  /-- It is never written. -/
  fixed : Fixed p.writable (b, 104)
  /-- The round. -/
  small : i < 8
  /-- The end of the hash. -/
  u12 : u 12 = b + 32#64
  /-- The place. -/
  q15 : q 15 = b + BitVec.ofNat 64 (4 * i)
  /-- The other registers. -/
  kept : Keeps txScanKept q u
  /-- Earlier bytes are zero. -/
  zeros : ∀ j < 4 * i, readLE heap (b + BitVec.ofNat 64 j) 1 = 0#64

/-- The search has found a nonzero byte. -/
theorem found {x : Word} {n : Nat} (pc : x = coreRV64CheckBlockBase + 428#64)
    (kept : Keeps txScanKept q u) (lt : n < 32)
    (other : readLE heap (b + BitVec.ofNat 64 n) 1 ≠ 0#64) : Scanned b u heap ⟨x, q, heap⟩ :=
  ⟨rfl, kept, .inl ⟨pc, fun all => other (all n lt)⟩⟩

set_option hygiene false in
/-- The code after a nonzero byte at the place `n` of a round. -/
local macro "scan_left " n:num : tactic => `(tactic|
  (rv_run code' 504
   refine leads_branch (fun yes => ?_) fun _ => ?_
   · exfalso
     clear * - yes small
     bv_omega
   · first
       | exact .done (.inl (found rfl (still _) (n := 4 * i) (by omega) other))
       | exact .done (.inl (found rfl (onward _ _) (n := 4 * i + $n) (by omega)
           ((at_ $n) ▸ other)))))

set_option maxRecDepth 65536 in
/-- One round. -/
theorem scanRound (now : Scanning p b i u q heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 494#64, q, heap⟩ fun t => Scanned b u heap t ∨
      t.pc = coreRV64CheckBlockBase + 494#64 ∧ t.mem = heap ∧
        Scanning p b (i + 1) u t.regs heap := by
  obtain ⟨code, shown, fixed, small, u12, q15, kept, zeros⟩ := now
  have q12 : q 12 = b + 32#64 := (kept 12 (by simp)).trans u12
  have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
     b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  have code' := code .checkBlock
  have still (v : Word) : Keeps txScanKept (Btcd.RiscV.put q 14 v) u := by
    clear q12 u12
    rv_keeps
  have onward (v w : Word) :
      Keeps txScanKept (Btcd.RiscV.put (Btcd.RiscV.put q 15 v) 14 w) u := by
    clear q12 u12
    rv_keeps
  rv_run code' 504
  refine leads_branch (fun zero => ?_) fun other => ?_
  · rv_run code' 504
    refine leads_branch (fun one => ?_) fun other => ?_
    · rv_run code' 504
      refine leads_branch (fun two => ?_) fun other => ?_
      · rv_run code' 504
        refine leads_branch (fun three => ?_) fun other => ?_
        · have zeros := zeros_four zeros zero ((at_ 1) ▸ one) ((at_ 2) ▸ two) ((at_ 3) ▸ three)
          rv_run code' 494 504
          refine leads_branch (fun yes => ?_) fun no => ?_
          · obtain rfl : i = 7 := by
              clear * - yes small
              bv_omega
            exact .done (.inl ⟨rfl, onward _ _, .inr ⟨rfl, zeros⟩⟩)
          · have more : i ≠ 7 := by
              rintro rfl
              exact no rfl
            refine .done (.inr ⟨rfl, rfl, code, shown, fixed, by omega, u12, ?_, onward _ _,
              zeros⟩)
            exact at_ 4
        · scan_left 3
      · scan_left 2
    · scan_left 1
  · scan_left 0

/-- The rest of the rounds. -/
theorem scanFrom {k : Nat} (count : i + k = 8) (now : Scanning p b i u q heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 494#64, q, heap⟩ (Scanned b u heap) := by
  induction k generalizing i q with
  | zero => exact absurd now.small (by omega)
  | succ k ih =>
    refine (scanRound now).bind ?_
    rintro ⟨_, w, _⟩ (over | ⟨pc, same, now⟩)
    · exact .done over
    dsimp only at pc same now
    subst pc same
    exact ih (by omega) now

/-- The search. -/
theorem scan (code : Linked p CoreBlockRV64.image heap) (shown : Shown p.readable 8 (b, 104))
    (fixed : Fixed p.writable (b, 104)) (u12 : u 12 = b + 32#64) (u15 : u 15 = b) :
    Leads p lib ⟨coreRV64CheckBlockBase + 494#64, u, heap⟩ (Scanned b u heap) :=
  scanFrom (i := 0) (k := 8) rfl
    ⟨code, shown, fixed, by decide, u12, u15.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
