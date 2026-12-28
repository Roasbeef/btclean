import BtcLean.Impl.ISA.RV64.Chain.Model.Library

/-!
  # The library functions for a btcutil.Block

  Several programs of the models have the functions that the theorems about blocks need. This
  structure lists the contracts of these functions.

  Checked claims:
  * `simple_box`: the simple program meets these contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go

/-- The program with the library `serve` meets the contracts for a block. -/
structure BoxLibrary (serve : Word → State → State) : Prop where
  /-- The runtime. -/
  rt : Runtime (program serve)
  /-- The large numbers. -/
  big : BigLibrary (program serve)
  /-- Their arithmetic. -/
  math : BigArithmetic (program serve)
  /-- The hash of a header. -/
  hashes : HashLibrary (program serve)
  /-- The functions that hash. -/
  messages : MessageLibrary (program serve)
  /-- The hash of a byte string. -/
  digest : DigestLibrary (program serve)
  /-- A clock for each time. -/
  clock : ∀ p : Word, Clock (program serve) p (· = p.toNat % 2 ^ 40)
  /-- The small functions. -/
  blocks : BlockLibrary (program serve)
  /-- The sets. -/
  sets : SetLibrary (program serve) sets
  /-- The functions that sort. -/
  sort : SortLibrary (program serve)
  /-- The script tokenizer. -/
  tokens : TokenLibrary (program serve)
  /-- The method `Debugf` of the logger does nothing. -/
  debug : serve 0x2bd950#64 = silent

/-- The simple program meets the contracts for a block. -/
theorem simple_box : BoxLibrary fun pc => (table.lookup pc).getD id :=
  ⟨simple_runtime, simple_bigLibrary, simple_bigArithmetic, simple_hashLibrary,
    simple_messageLibrary, simple_digestLibrary, simple_clock, simple_blockLibrary,
    simple_setLibrary, simple_sortLibrary, simple_tokenLibrary, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
