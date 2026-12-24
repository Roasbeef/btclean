import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # A hash context in the frame of x86-64 SignatureHash

  A service reads and writes its receiver, which must not overlap the
  stack that the call uses.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The hash receiver is usable by a service called from this frame. -/
structure Receiver (p : Permissions) (sp ctx : Word) : Prop where
  /-- The receiver is readable. -/
  read : UserSpan p.readable ctx 104
  /-- The receiver is writable. -/
  write : UserSpan p.writable ctx 104
  /-- The receiver is apart from the stack used by calls. -/
  apart : DisjointRead (sp + below.1) 4104 ctx 104

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
