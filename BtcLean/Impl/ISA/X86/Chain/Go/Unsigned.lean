import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # A network of btcd without a signet challenge on x86-64

  checkBlockContext checks a signature of each block if the parameters of the network have a
  signet challenge. The theorems about it assume that there is none. That is so for mainnet,
  testnet and regtest.

  Checked claims: none. This module describes a premise about memory.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The network of the chain at `b` has no signet challenge. -/
structure Unsigned (G : Program) (S : Given) (b : Word) : Prop where
  /-- The pointer of the challenge can be read. -/
  shown : Shown (reads G.p) 8 (readLE S.start (b + 48#64) 8 + 80#64, 8)
  /-- No function changes it. -/
  own : Within S.I (readLE S.start (b + 48#64) 8 + 80#64, 8)
  /-- It is nil. -/
  nil : readLE S.start (readLE S.start (b + 48#64) 8 + 80#64) 8 = 0#64

end BtcLean.Impl.ISA.X86.Go
