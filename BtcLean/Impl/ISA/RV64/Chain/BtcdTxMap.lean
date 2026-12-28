import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The empty map in btcd's transaction check on RV64

  CheckTransactionSanity sets up a small map in its frame: a header of 48 bytes
  and one group of eight slots. The seed is a random number.

  Checked claims:
  * `zeros_of_words`: a range is zero when its words are zero.
  * `leads_txMap`: the code in front of the loop over the inputs makes a map
    without keys.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory}

/-- A range is zero when its words are zero. -/
theorem zeros_of_words {a : Word} {n k : Nat} (split : k = 8 * n)
    (h : ∀ i < n, readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = 0#64) : Zeros m a k := by
  intro j lt
  have := readLE_byte m (a + BitVec.ofNat 64 (8 * (j / 8))) (w := 8) (i := j % 8) (by decide)
    (Nat.mod_lt _ (by decide))
  rw [h _ (by omega), Tokenizer.word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
  exact this.symm.trans (by simp)

set_option maxRecDepth 65536 in
/-- The function sets up the map and goes on at the loop over the inputs. -/
theorem leads_txMap {post : Btcd.RiscV.State → Prop} {A : Activation}
    {sp a self back : Word} {e : Nat} (lib : BlockLibrary G) (gl : Globals G S)
    (sets : SetLibrary G V)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 584))
    (shown : Shown G.p.readable 8 (a, 64)) (within : Within S.I (a, 64)) {n : Nat}
    (len : readLE S.start (a + 16#64) 8 = BitVec.ofNat 64 n)
    (st : TxState G S A sp a self back (e + G.fee) r m)
    (next : ∀ q heap, q 5 = a → q 6 = S.data (a + 8#64) → q 7 = BitVec.ofNat 64 n → q 8 = 0#64 →
      readLE heap (sp + 56#64) 8 = BitVec.ofNat 64 n →
      V.holds 0x4e91c0#64 heap (sp + 408#64) [(sp + 408#64, 48), (sp + 64#64, 328)] ∅ 0 →
      TxState G S A sp a self back e q heap →
      Leads G.p G.lib ⟨0x2f99a2#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f9904#64, r, m⟩ post := by
  obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
  have still := now.world.still
  have skirts := now.skirts
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  have ctrl : readLE S.start 0x5e2b70#64 8 = 0x8080808080808080#64 :=
    gl.limits.read 136 8 0x8080808080808080 (by decide)
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  go_call lib.rand with q heap _
  go_run 1002
  refine next _ _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) ?_ (by tx_state)
  clear jumps code next still
  refine sets.empty (k := 36) (g := 328) (d := sp + 64#64) (by decide) (by region) ?_ ?_ ?_
    ?_ ?_
  · simp only [readMemory]
  · simp only [BitVec.add_assoc, addLiterals, readMemory]
  · refine zeros_of_words (n := 3) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
  · simp only [readMemory]
  · refine zeros_of_words (n := 40) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
