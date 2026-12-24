import BtcLean.Impl.ISA.X86.WitnessHashReceiver

/-!
  # Writable ranges in x86-64 SignatureHash

  Each group of calls shares one receiver and one list of ranges that
  may change. These facts stay fixed over the whole group.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The static facts shared by all writes to one context. -/
structure Writer (p : Permissions) (sp ctx : Word) (m : Memory) (rs : List (Word × Nat)) :
    Prop where
  /-- The mapped code and stack block. -/
  env : Env p sp m
  /-- All changed ranges are writable. -/
  own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2
  /-- The stack below the frame may change. -/
  low : (sp + below.1, below.2) ∈ rs
  /-- The context may change. -/
  obj : (ctx, 104) ∈ rs
  /-- The context can be passed to a service. -/
  usable : Receiver p sp ctx

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
