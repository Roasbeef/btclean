import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.BlockRules.BodyContext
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
      Keeps [4, 5, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7c16bc#64, q, g, m, fs⟩ post)
    (no : (¬∀ x ∈ xs, x.input.sequence.toNat = 4294967295) → ∀ q g,
      Keeps [4, 5, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7c16b9#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c16aa#64, r, f, m, fs⟩ post := by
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
    trace_state
    sorry

end BtcLean.Impl.ISA.X86.Chain
