import BtcLean.Impl.ISA.RV64.GoRuntimeTree
import BtcLean.Impl.ISA.RV64.LeafCode
import BtcLean.Impl.ISA.RV64.LoopLinked
import BtcLean.Impl.ISA.RV64.ModelTapCode
import BtcLean.Impl.ISA.RV64.TreeTools

/-!
  # The example memory holds the code of the Taproot commitment check on RV64

  Checked claims:
  * The example memory holds the code, the constants and the tags of the check of
    a control block, and the code that decides on a tapscript before it runs.
  * One library meets the contracts of both.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.RV64.Taproot (TreeTools treeTexts treeConstants)
open BtcLean.Impl.ISA.RV64.WitnessTree (LeafCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {c : Scene} {fee most : Nat}

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- Check a list entry by entry. -/
local macro "find_symbols" l:ident : tactic => `(tactic| (
  repeat refine List.forall_mem_cons.mpr ⟨by find_symbol $l, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil))

private theorem tree_texts : ∀ t ∈ treeTexts, t ∈ code := by
  unfold treeTexts
  find_symbols code

private theorem tree_constants : ∀ t ∈ treeConstants, t ∈ data := by
  unfold treeConstants
  find_symbols data

private theorem tag_constants (k : Taproot.TapTag) : k.rv64.1 ∈ data ∧ k.rv64.2 ∈ data := by
  cases k <;> simp only [Taproot.TapTag.rv64] <;> constructor <;> find_symbol data

/-- The runtime and the code of the commitment check. -/
theorem tree_tools (l : c.Fits) (small : arena.strict.charge most ≤ fee)
    (word : arena.strict.charge 32 ≤ fee) (fits : most ≤ 2 ^ 40) :
    TreeTools permissions (library arena) arena.strict given c.start 0x1000 fee most where
  base := taproot_hash l le_rfl small word fits
  texts t at_ := linked l (tree_texts t at_)
  constants t at_ := constant l (tree_constants t at_)
  tags k := ⟨constant l (tag_constants k).1, constant l (tag_constants k).2⟩
  calls := Runtime.commits usable (by omega) word
  bytes := Runtime.annexes usable (by omega) small word
  moves := Runtime.moves usable
  keys := Runtime.schnorr
  errors := Runtime.raises usable

/-- The code and the tables that decide on a tapscript before it runs. -/
theorem leaf_code (l : c.Fits) (enough : 160 ≤ fee) :
    LeafCode permissions (library arena) arena.strict thread given c.start fee where
  code J m vm main sub same :=
    ((loop_image l).steady fun x own => ⟨sub x own, same x own⟩).redeem
      (loop_library (depth := 0))
      ⟨by decide, fun _ low _ => readable_pos (Nat.lt_of_lt_of_le (by decide) low)⟩
  scan := linked l (by find_symbol code)
  flags := (loop_image l).hits.mono fun _ => given_readable
  pay n few := by
    change 8 * ((n + 7) / 8) + 8 * ((24 + 7) / 8) ≤ fee
    omega

end BtcLean.Impl.ISA.RV64.Model
