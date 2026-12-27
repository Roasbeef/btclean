import BtcLean.Impl.ISA.RV64.Chain.BtcdCountTx
import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderSanity
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootCalc
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSanity

/-!
  # What btcd's checkBlockSanity needs

  The check of a block calls functions of the runtime, of `math/big` and of the
  hash package. It also reads the constants of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The libraries and the constants for `checkBlockSanity`. The time source at
`p` shows one of the `times`. -/
structure SanityLibs (G : Program) (S : Given) (V : SetView) (p : Word) (times : Nat → Prop) :
    Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The comparison of memory and the random numbers. -/
  lib : BlockLibrary G
  /-- The maps without values. -/
  sets : SetLibrary G V
  /-- The functions that hash. -/
  msg : MessageLibrary G
  /-- The functions for the tokenizer. -/
  token : TokenLibrary G
  /-- The package `math/big`. -/
  big : BigLibrary G
  /-- The hash of a header. -/
  hashes : HashLibrary G
  /-- The time source. -/
  clock : Clock G p times
  /-- The global data. -/
  gl : Globals G S
  /-- The types. -/
  types : BtcdTypes S
  /-- The types for the merkle tree. -/
  types' : MerkleTypes S
  /-- The method tables. -/
  tables : BtcdTables G S
  /-- The variables. -/
  globals : BtcdGlobals G S
  /-- The table of bit lengths. -/
  lengths : LenTable G
  /-- The opcode table. -/
  opcodes : OpcodeRecords G S

end BtcLean.Impl.ISA.RV64.Chain
