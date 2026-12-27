import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Clock
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.OpcodeRecords
import BtcLean.Impl.ISA.X86.Chain.Go.SetLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.TokenLibrary
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes

/-!
  # What btcd's checkBlockSanity needs on x86-64

  The check of a block calls functions of the runtime, of `math/big` and of the
  hash package. It also reads the constants of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given SetView)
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
  /-- The opcode table. -/
  opcodes : OpcodeRecords G S

end BtcLean.Impl.ISA.X86.Chain
