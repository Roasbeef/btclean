import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Width

/-!
  # btcd's IsFinalizedTransaction on x86-64

  The function compares the lock time of a transaction with the height of a block
  or with a time. A transaction whose inputs all have the last sequence number is
  final at any time.

  Checked claims:
  * `leads_isFinalized`: the function decides `FinalAt`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers InputAt BoxAt count_le count_lt epoch flagWord)
open BtcLean.Impl.ISA.RV64.Chain (height_signed)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx} {height time : Nat}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the inputs. -/
private theorem leads_finalLoop {post : State → Prop}
    (code : Linked G.p BtcdBlockContextAMD64.image m) (still : Still S.I S.start m) {n i : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) (count : i + xs.length = n)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 0 = BitVec.ofNat 64 i)
    (rows : Pointers G.base S (InputAt G.base S) (r 1 + BitVec.ofNat 64 i <<< 3) xs)
    (yes : (∀ x ∈ xs, x.input.sequence.toNat = 4294967295) → ∀ q g,
      Keeps [4, 5, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7c8bfc#64, q, g, m, fs⟩ post)
    (no : (¬∀ x ∈ xs, x.input.sequence.toNat = 4294967295) → ∀ q g,
      Keeps [4, 5, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7c8bf9#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c8bea#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i with
  | nil =>
    xgo_run 124
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact yes (by simp) _ _ (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have sequence := one.sequence
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 121
    have last : BitVec.setWidth 32 (BitVec.ofNat 64 x.input.sequence.toNat) = 4294967295#32 ↔
        x.input.sequence.toNat = 4294967295 := by
      have := x.input.sequence.toNat_lt
      rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      exact iff_of_eq (congrArg (· = 4294967295) (by omega))
    rw [List.forall_mem_cons, ← last] at yes no
    by_cases final : BitVec.setWidth 32 (BitVec.ofNat 64 x.input.sequence.toNat) = 4294967295#32
    · rw [ite_eq_left final]
      xgo_run 106
      exact ih (i := i + 1) (by omega) (by xgo_word) (by xgo_word)
        (by simpa only [↓readPut, readKnown] using rows_next rest)
        (fun h q g kept => yes ⟨final, h⟩ q g (by x_keeps))
        (fun h q g kept => no (fun all => h all.2) q g (by x_keeps))
    · rw [ite_eq_right final]
      exact no (fun all => final all.1) _ _ (by x_keeps)

private theorem unix_word (a : Nat) :
    18446744011573954816#64 + BitVec.ofNat 64 (a + epoch) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, epoch]
  omega

set_option maxRecDepth 65536 in
/-- IsFinalizedTransaction gets a transaction, a height and a time without a monotonic
clock reading. -/
theorem leads_isFinalized (code : Linked G.p BtcdBlockContextAMD64.image m)
    (ready : Ready G S r m [(r 4 + 40#64, 8)] [] G.deep 0)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 40#64, 8)) (at_ : BoxAt G.base S (r 0) tx)
    (level : r 3 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) (wall : r 1 = 0#64)
    (seconds : r 7 = BitVec.ofNat 64 (time + epoch)) (soon : time < 2 ^ 62) :
    Leads G.p G.lib ⟨btcdAMD64IsFinalizedBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64IsFinalizedBase, r, f, m, fs⟩ [(r 4 + 40#64, 8)] 0 fun q _ =>
        ∃ flag, (q 0).setWidth 8 = (if flag then 1#8 else 0#8) ∧
          (flag = true ↔ FinalAt tx height time)) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  obtain ⟨shown', own', version, ins, inputs, outs, outputs, lockTime⟩ := at_.msg
  replace shown' : Shown (reads G.p) 8 _ := shown'
  have insLen := ins.len
  simp only [BitVec.add_assoc, addLiterals] at insLen
  have lt := ins.small
  have short := tx.body.lockTime.toNat_lt
  xgo_leaf
  have skirts := now.skirts
  xgo_run
  have lock : BitVec.setWidth 32 (BitVec.ofNat 64 tx.body.lockTime.toNat) =
      BitVec.ofNat 32 tx.body.lockTime.toNat := BitVec.setWidth_ofNat_of_le (by decide) _
  have wide : BitVec.setWidth 64 (BitVec.ofNat 32 tx.body.lockTime.toNat) =
      BitVec.ofNat 64 tx.body.lockTime.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have zero : BitVec.ofNat 32 tx.body.lockTime.toNat = 0#32 ↔ tx.body.lockTime.toNat = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
    exact .rfl
  rw [lock, wide]
  by_cases no : BitVec.ofNat 32 tx.body.lockTime.toNat = 0#32
  · rw [ite_eq_left no]
    xgo_run
    xgo_return
    exact ⟨true, rfl, iff_of_true rfl (.inl (zero.mp no))⟩
  rw [ite_eq_right no]
  xgo_run
  rw [lock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
  have finish (u : Nat → Word) (g : Flags) (at2 : u 2 = readLE S.start (r 0) 8)
      (at6 : u 6 = BitVec.ofNat 64 tx.body.lockTime.toNat)
      (at1 : u 1 = BitVec.ofNat 64
        (if tx.body.lockTime.toNat < 500000000 then height else time))
      (kept : Keeps [4, 5, 14, 46, 47, 48] u r) : Leads G.p G.lib
        ⟨0x7c8bca#64, u, g, Btcd.RiscV.storeLE 8 m (r 4 + 40#64) (r 6), fs⟩
        (Returned G ⟨btcdAMD64IsFinalizedBase, r, f, m, fs⟩ [(r 4 + 40#64, 8)] 0 fun q _ =>
          ∃ flag, (q 0).setWidth 8 = (if flag then 1#8 else 0#8) ∧
            (flag = true ↔ FinalAt tx height time)) := by
    have less : (BitVec.ofNat 64 tx.body.lockTime.toNat).toInt < (BitVec.ofNat 64
        (if tx.body.lockTime.toNat < 500000000 then height else time)).toInt ↔
          tx.body.lockTime.toNat <
            (if tx.body.lockTime.toNat < 500000000 then height else time) :=
      count_lt (by omega) (by split <;> omega)
    have at4 : u 4 = r 4 := kept 4 (by decide)
    have at5 : u 5 = r 5 := kept 5 (by decide)
    have at14 : u 14 = r 14 := kept 14 (by decide)
    have at46 : u 46 = r 46 := kept 46 (by decide)
    have at47 : u 47 = r 47 := kept 47 (by decide)
    have at48 : u 48 = r 48 := kept 48 (by decide)
    xgo_run
    by_cases yes : (BitVec.ofNat 64 tx.body.lockTime.toNat).toInt < (BitVec.ofNat 64
        (if tx.body.lockTime.toNat < 500000000 then height else time)).toInt
    · rw [ite_eq_left yes]
      xgo_run
      xgo_return
      exact ⟨true, rfl, iff_of_true rfl (.inr (.inl (less.mp yes)))⟩
    rw [ite_eq_right yes]
    xgo_run 106
    refine leads_finalLoop code (now.stores (by region)).world.still (i := 0) lt (slots tx)
      (by omega) (by xgo_word) (by xgo_word)
      (rows_first (by simpa only [↓readPut, readKnown] using inputs))
      (fun all q g same => ?_) fun some q g same => ?_
    all_goals
      have low4 : q 4 = r 4 := (same 4 (by decide)).trans at4
      have low5 : q 5 = r 5 := (same 5 (by decide)).trans at5
      have low14 : q 14 = r 14 := (same 14 (by decide)).trans at14
      have low46 : q 46 = r 46 := (same 46 (by decide)).trans at46
      have low47 : q 47 = r 47 := (same 47 (by decide)).trans at47
      have low48 : q 48 = r 48 := (same 48 (by decide)).trans at48
      xgo_run
      xgo_return
    · exact ⟨true, rfl, iff_of_true rfl (.inr (.inr all))⟩
    · refine ⟨false, rfl, iff_of_false Bool.false_ne_true fun h => ?_⟩
      exact h.elim (fun h => no (zero.mpr h)) fun h => h.elim (fun h => yes (less.mpr h)) some
  by_cases high : 500000000 ≤ tx.body.lockTime.toNat
  · rw [ite_eq_left high]
    xgo_run 74
    refine finish _ _ (by xgo_word) (by xgo_word) ?_ (by x_keeps)
    simp only [↓readPut]
    rw [unix_word, ite_eq_right (by omega)]
  · rw [ite_eq_right high]
    xgo_run 74
    refine finish _ _ (by xgo_word) (by xgo_word) ?_ (by x_keeps)
    simp only [↓readPut]
    rw [height_signed low, ite_eq_left (by omega)]

end BtcLean.Impl.ISA.X86.Chain
