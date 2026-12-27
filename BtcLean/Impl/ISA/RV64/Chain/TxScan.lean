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
      t.pc = coreRV64CheckTransactionBase + none ∧ ZeroHash heap b ∧ t.regs 15 = b + 32#64)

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

/-- What holds at the start of round `i`. -/
structure TxScanning (p : Permissions) (b : Word) (i : Nat) (u q : Nat → Word) (heap : Memory) :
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
  u13 : u 13 = b + 32#64
  /-- The place. -/
  q15 : q 15 = b + BitVec.ofNat 64 (4 * i)
  /-- The other registers. -/
  kept : Keeps txScanKept q u
  /-- Earlier bytes are zero. -/
  zeros : ∀ j < 4 * i, readLE heap (b + BitVec.ofNat 64 j) 1 = 0#64

/-- A round has ended the search or it goes on. -/
abbrev TxScanStep (p : Permissions) (start none some b : Word) (i : Nat) (u : Nat → Word)
    (heap : Memory) (t : State) : Prop :=
  TxScanned none some b u heap t ∨
    t.pc = coreRV64CheckTransactionBase + start ∧ t.mem = heap ∧
      TxScanning p b (i + 1) u t.regs heap

/-- The search has found a nonzero byte. -/
theorem scan_found {some none x : Word} {n : Nat} {u q : Nat → Word} {heap : Memory}
    (pc : x = coreRV64CheckTransactionBase + some) (kept : Keeps txScanKept q u) (lt : n < 32)
    (other : readLE heap (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
    TxScanned none some b u heap ⟨x, q, heap⟩ :=
  ⟨rfl, kept, .inl ⟨pc, fun all => other (all n lt)⟩⟩

set_option hygiene false in
/-- The code after a nonzero byte at the place `n` of a round. The next argument is the offset
of the target for a zero hash. -/
local macro "scan_left " n:num s:num : tactic => `(tactic|
  (rv_run code' $s
   refine leads_branch (fun yes => ?_) fun _ => ?_
   · exfalso
     clear * - yes small
     bv_omega
   · first
       | exact .done (.inl (scan_found rfl (still _) (n := 4 * i) (by omega) other))
       | exact .done (.inl (scan_found rfl (onward _ _) (n := 4 * i + $n) (by omega)
           ((at_ $n) ▸ other)))))

set_option hygiene false in
/-- One round of a copy. The arguments are the offsets of the start, of the test after a
nonzero byte, and of the target for a zero hash. -/
local macro "scan_round " h:num s:num z:num : tactic => `(tactic|
  (obtain ⟨code, shown, fixed, small, u13, q15, kept, zeros⟩ := now
   have q13 : q 13 = b + 32#64 := (kept 13 (by simp)).trans u13
   have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
   have code' := code .checkTransaction
   have still (v : Word) : Keeps txScanKept (Btcd.RiscV.put q 14 v) u := by
     clear q13 u13
     rv_keeps
   have onward (v w : Word) :
       Keeps txScanKept (Btcd.RiscV.put (Btcd.RiscV.put q 15 v) 14 w) u := by
     clear q13 u13
     rv_keeps
   rv_run code' $s $z
   refine leads_branch (fun zero => ?_) fun other => ?_
   · rv_run code' $s $z
     refine leads_branch (fun one => ?_) fun other => ?_
     · rv_run code' $s $z
       refine leads_branch (fun two => ?_) fun other => ?_
       · rv_run code' $s $z
         refine leads_branch (fun three => ?_) fun other => ?_
         · have zeros := zeros_four zeros zero ((at_ 1) ▸ one) ((at_ 2) ▸ two) ((at_ 3) ▸ three)
           rv_run code' $h $z
           refine leads_branch (fun yes => ?_) fun no => ?_
           · obtain rfl : i = 7 := by
               clear * - yes small
               bv_omega
             exact .done (.inl ⟨rfl, onward _ _, .inr ⟨rfl, zeros, yes⟩⟩)
           · have more : i ≠ 7 := by
               rintro rfl
               exact no rfl
             refine .done (.inr ⟨rfl, rfl, code, shown, fixed, by omega, u13, ?_, onward _ _,
               zeros⟩)
             exact at_ 4
         · scan_left 3 $z
       · scan_left 2 $z
     · scan_left 1 $z
   · scan_left 0 $z))

set_option maxRecDepth 65536 in
/-- One round of the search of the coinbase test. -/
theorem txScanFirstRound {i : Nat} {u q : Nat → Word} {heap : Memory}
    (now : TxScanning p b i u q heap) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1252#64, q, heap⟩
      (TxScanStep p 1252#64 1262#64 1128#64 b i u heap) := by
  scan_round 1252 1258 1262

set_option maxRecDepth 65536 in
/-- One round of the search in the loop over the inputs. -/
theorem txScanEachRound {i : Nat} {u q : Nat → Word} {heap : Memory} (u11 : u 11 = b + 32#64)
    (now : TxScanning p b i u q heap) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1190#64, q, heap⟩
      (TxScanStep p 1190#64 1400#64 1200#64 b i u heap) := by
  have q11 := (now.kept 11 (by simp)).trans u11
  scan_round 1190 1196 1400

/-- All rounds of a copy. -/
theorem txScan {start none some : Word} {i k : Nat} {u q : Nat → Word} {heap : Memory}
    (round : ∀ i q, TxScanning p b i u q heap →
      Leads p lib ⟨coreRV64CheckTransactionBase + start, q, heap⟩
        (TxScanStep p start none some b i u heap))
    (count : i + k = 8) (now : TxScanning p b i u q heap) :
    Leads p lib ⟨coreRV64CheckTransactionBase + start, q, heap⟩
      (TxScanned none some b u heap) := by
  induction k generalizing i q with
  | zero => exact absurd now.small (by omega)
  | succ k ih =>
    refine (round i q now).bind ?_
    rintro ⟨_, w, _⟩ (over | ⟨pc, same, now⟩)
    · exact .done over
    dsimp only at pc same now
    subst pc same
    exact ih (by omega) now

/-- The search of the coinbase test. -/
theorem txScanFirst {u : Nat → Word} {heap : Memory} (code : Linked p CoreBlockRV64.image heap)
    (shown : Shown p.readable 8 (b, 104)) (fixed : Fixed p.writable (b, 104))
    (u13 : u 13 = b + 32#64) (u15 : u 15 = b) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1252#64, u, heap⟩
      (TxScanned 1262#64 1128#64 b u heap) :=
  txScan (fun _ _ now => txScanFirstRound now) (i := 0) (k := 8) rfl
    ⟨code, shown, fixed, by decide, u13, u15.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

/-- The search in the loop over the inputs. -/
theorem txScanEach {u : Nat → Word} {heap : Memory} (code : Linked p CoreBlockRV64.image heap)
    (shown : Shown p.readable 8 (b, 104)) (fixed : Fixed p.writable (b, 104))
    (u11 : u 11 = b + 32#64) (u13 : u 13 = b + 32#64) (u15 : u 15 = b) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1190#64, u, heap⟩
      (TxScanned 1400#64 1200#64 b u heap) :=
  txScan (fun _ _ now => txScanEachRound u11 now) (i := 0) (k := 8) rfl
    ⟨code, shown, fixed, by decide, u13, u15.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

end BtcLean.Impl.ISA.RV64.Chain
