import BtcLean.Impl.ISA.RV64.Chain.TxScan
import BtcLean.Impl.ISA.X86.Chain.IsCoinBase

/-!
  # The search for a nonzero byte of a hash in CheckTransaction in Core on x86-64

  The function has two copies of this search. Both look at four bytes in each round. `CheckBlock`
  and the functions for coins have more copies. The proof of a round is a tactic that serves all of
  them. The copies differ in the register with the end of the hash.

  Checked claims:
  * `txScanFirst`: the copy for the coinbase test decides whether the hash is zero.
  * `txScanEach`: so does the copy in the loop over all inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ZeroHash zeros_four)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b fs : Word} {g : Flags} {κ : Type}
  {images : κ → CodeImage} {e : Nat}

/-- The registers that both copies leave alone. -/
abbrev txScanKept : List Nat := [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 48]

/-- The search is over. It has gone to the address `some` if there is a nonzero byte and to `none`
otherwise. -/
def TxScanned (none some b fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps txScanKept t.regs u ∧
    (t.pc = some ∧ ¬ZeroHash heap b ∨
      t.pc = none ∧ ZeroHash heap b ∧ t.regs 0 = b + 32#64)

/-- What holds at the start of round `i`. The register `e` has the end of the hash. -/
structure TxScanning {κ : Type} (p : Permissions) (images : κ → CodeImage) (e : Nat) (b : Word)
    (i : Nat) (u q : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p images heap
  /-- The input. -/
  shown : Shown (reads p) 8 (b, 104)
  /-- The round. -/
  small : i < 8
  /-- The end of the hash. -/
  end_ : u e = b + 32#64
  /-- The place. -/
  q0 : q 0 = b + BitVec.ofNat 64 (4 * i)
  /-- The other registers. -/
  kept : Keeps txScanKept q u
  /-- Earlier bytes are zero. -/
  zeros : ∀ j < 4 * i, readLE heap (b + BitVec.ofNat 64 j) 1 = 0#64

/-- A round has ended the search or it goes on. -/
abbrev TxScanStep {κ : Type} (p : Permissions) (images : κ → CodeImage) (e : Nat)
    (start none some b fs : Word) (i : Nat) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  TxScanned none some b fs u heap t ∨
    t.pc = start ∧ t.mem = heap ∧ t.fsBase = fs ∧
      TxScanning p images e b (i + 1) u t.regs heap

/-- The search has found a nonzero byte. -/
theorem scan_found {some none x : Word} {n : Nat} {u q : Nat → Word} {heap : Memory}
    (pc : x = some) (kept : Keeps txScanKept q u) (lt : n < 32)
    (other : readLE heap (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
    TxScanned none some b fs u heap ⟨x, q, g, heap, fs⟩ :=
  ⟨rfl, rfl, kept, .inl ⟨pc, fun all => other (all n lt)⟩⟩

set_option hygiene false in
/-- The code after a nonzero byte at the place `n` of a round. The next arguments are the
offsets of the targets for a nonzero byte and for a zero hash. -/
macro "scan_left " n:num s:num z:num : tactic => `(tactic|
  (x_run code' $s $z
   refine leads_branch (fun yes => ?_) fun _ => ?_
   · exfalso
     clear * - yes small
     bv_omega
   · first
       | exact .done (.inl (scan_found rfl kept (n := 4 * i) (by omega) other))
       | exact .done (.inl (scan_found rfl (still _) (n := 4 * i + $n) (by omega)
           ((at_ $n) ▸ other)))))

set_option hygiene false in
/-- One round of a copy. The arguments are the function, the register with the end of the hash,
and the offsets of the start, of the test after a nonzero byte, and of the targets for a nonzero
byte and for a zero hash. -/
macro "scan_round " f:term:max e:num h:num t:num s:num z:num : tactic => `(tactic|
  (obtain ⟨code, shown, small, u2, q0, kept, zeros⟩ := now
   have q2 : q $e = b + 32#64 := (kept $e (by simp)).trans u2
   have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
   have code' := code $f
   have still (v : Word) : Keeps txScanKept (put q 0 v) u := by
     clear q2 u2
     x_keeps
   x_run code' $t $z
   simp only [byte_zero]
   refine leads_branch (fun zero => ?_) fun other => ?_
   · x_run code' $t $z
     simp only [byte_zero]
     refine leads_branch (fun one => ?_) fun other => ?_
     · x_run code' $t $z
       simp only [byte_zero]
       refine leads_branch (fun two => ?_) fun other => ?_
       · x_run code' $t $z
         simp only [byte_zero]
         refine leads_branch (fun three => ?_) fun other => ?_
         · have zeros := zeros_four zeros zero ((at_ 1) ▸ one) ((at_ 2) ▸ two) ((at_ 3) ▸ three)
           x_run code' $h $z
           refine leads_branch (fun yes => ?_) fun no => ?_
           · obtain rfl : i = 7 := by
               clear * - yes small
               bv_omega
             exact .done (.inl ⟨rfl, rfl, still _, .inr ⟨rfl, zeros,
               by first | exact yes | exact yes.symm⟩⟩)
           · have more : i ≠ 7 := by
               rintro rfl
               exact no rfl
             refine .done (.inr ⟨rfl, rfl, rfl, code, shown, by omega, u2, ?_, still _, zeros⟩)
             exact at_ 4
         · x_run code' $t $z
           scan_left 3 $s $z
       · x_run code' $t $z
         scan_left 2 $s $z
     · x_run code' $t $z
       scan_left 1 $s $z
   · scan_left 0 $s $z))

set_option maxRecDepth 65536 in
/-- One round of the search of the coinbase test. -/
theorem txScanFirstRound {i : Nat} {u q : Nat → Word} {heap : Memory}
    (now : TxScanning p CoreBlockAMD64.image 2 b i u q heap) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 2059#64, q, g, heap, fs⟩
      (TxScanStep p CoreBlockAMD64.image 2 (coreAMD64CheckTransactionBase + 2059#64)
        (coreAMD64CheckTransactionBase + 2073#64) (coreAMD64CheckTransactionBase + 1885#64)
        b fs i u heap) := by
  scan_round .checkTransaction 2 2059 2064 1885 2073

set_option maxRecDepth 65536 in
/-- One round of the search in the loop over the inputs. -/
theorem txScanEachRound {i : Nat} {u q : Nat → Word} {heap : Memory} (u6 : u 6 = b + 32#64)
    (now : TxScanning p CoreBlockAMD64.image 2 b i u q heap) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1979#64, q, g, heap, fs⟩
      (TxScanStep p CoreBlockAMD64.image 2 (coreAMD64CheckTransactionBase + 1979#64)
        (coreAMD64CheckTransactionBase + 2292#64) (coreAMD64CheckTransactionBase + 1993#64)
        b fs i u heap) := by
  have q6 := (now.kept 6 (by simp)).trans u6
  scan_round .checkTransaction 2 1979 1984 1993 2292

/-- All rounds of a copy. -/
theorem txScan {start none some : Word} {i k : Nat} {u q : Nat → Word} {heap : Memory}
    (round : ∀ i q g, TxScanning p images e b i u q heap →
      Leads p lib ⟨start, q, g, heap, fs⟩
        (TxScanStep p images e start none some b fs i u heap))
    (count : i + k = 8) (now : TxScanning p images e b i u q heap) :
    Leads p lib ⟨start, q, g, heap, fs⟩
      (TxScanned none some b fs u heap) := by
  induction k generalizing i q g with
  | zero => exact absurd now.small (by omega)
  | succ k ih =>
    refine (round i q g now).bind ?_
    rintro ⟨_, w, _, _, _⟩ (over | ⟨pc, same, tls, now⟩)
    · exact .done over
    dsimp only at pc same tls now
    subst pc same tls
    exact ih (by omega) now

/-- The search of the coinbase test. -/
theorem txScanFirst {u : Nat → Word} {heap : Memory} (code : Linked p CoreBlockAMD64.image heap)
    (shown : Shown (reads p) 8 (b, 104)) (u2 : u 2 = b + 32#64) (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 2059#64, u, g, heap, fs⟩
      (TxScanned (coreAMD64CheckTransactionBase + 2073#64)
        (coreAMD64CheckTransactionBase + 1885#64) b fs u heap) :=
  txScan (fun _ _ _ now => txScanFirstRound now) (i := 0) (k := 8) rfl
    ⟨code, shown, by decide, u2, u0.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

/-- The search in the loop over the inputs. -/
theorem txScanEach {u : Nat → Word} {heap : Memory} (code : Linked p CoreBlockAMD64.image heap)
    (shown : Shown (reads p) 8 (b, 104)) (u6 : u 6 = b + 32#64) (u2 : u 2 = b + 32#64)
    (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1979#64, u, g, heap, fs⟩
      (TxScanned (coreAMD64CheckTransactionBase + 2292#64)
        (coreAMD64CheckTransactionBase + 1993#64) b fs u heap) :=
  txScan (fun _ _ _ now => txScanEachRound u6 now) (i := 0) (k := 8) rfl
    ⟨code, shown, by decide, u2, u0.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

end BtcLean.Impl.ISA.X86.Chain
