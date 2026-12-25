import BtcLean.Impl.ISA.RV64.CheckNeeds
import BtcLean.Impl.ISA.RV64.OpCheckSigWitnessRun

/-!
  # What the signature opcodes need in a version-zero witness script on RV64

  A witness script uses the BIP143 signature hash. Its code reads the amount of the
  spent output and the cached hashes of the engine, and it calls more library
  functions than the legacy hash.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop (Job)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Script (SpendContext)

/-- The additional premises of the signature opcodes in a witness script. The
services are the secp256k1 package and errors.As. A call that the hash makes may
use `e` bytes of stack and take `cost` from the heap. -/
structure ProgramNeeds (j : Job) (lib : Library) (V E : Service) (spend : SpendContext)
    (e cost : Nat) : Prop where
  /-- The BIP143 hash. -/
  segwit : ∀ I m, j.extra I m → SegwitGiven j.p lib j.H e cost I spend j.pl.vm m
  /-- The verifier that OP_CHECKSIG uses. Its code can be read. -/
  serves : ∀ I m, j.extra I m → OpCheckSig.WitnessServices j.p lib j.H V (Seen j.p I) e cost m
  /-- The heap for OP_CHECKSIG. -/
  price : OpCheckSig.witnessCost j.H V E cost + j.H.charge 1 ≤ j.fee

end BtcLean.Impl.ISA.RV64.Loop
