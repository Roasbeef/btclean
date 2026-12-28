import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Impl.ISA.X86.Chain.Go.Program
import BtcLean.Consensus.Bip30

/-!
  # The hashes of the two repeated blocks in btcd on x86-64

  btcd keeps pointers to the hashes of the blocks at heights 91842 and 91880 in
  two global variables.

  Checked claims: the module defines a type.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.ISA.RV64.Go (Given Text)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide

/-- The global variables with the hashes of the two blocks. -/
structure RepeatHashes (G : Program) (S : Given) : Prop where
  /-- They can be read. -/
  shown : Shown (reads G.p) 8 (0xfc5ff0#64, 16)
  /-- No function changes them. -/
  own : Within S.I (0xfc5ff0#64, 16)
  /-- The first variable is set. -/
  one : S.data 0xfc5ff0#64 ≠ 0#64
  /-- The second one, too. -/
  two : S.data 0xfc5ff8#64 ≠ 0#64
  /-- The first hash. -/
  first : Text G.base S (S.data 0xfc5ff0#64) ChainParams.bip30RepeatHash91842.bytes
  /-- The second hash. -/
  second : Text G.base S (S.data 0xfc5ff8#64) ChainParams.bip30RepeatHash91880.bytes

end BtcLean.Impl.ISA.X86.Go
