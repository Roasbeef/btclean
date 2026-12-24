import BtcLean.Impl.ISA.RV64.WitnessHashCall

/-!
  # A hash context in the frame of RV64 SignatureHash

  Each group of calls shares one receiver in the frame and one list of
  ranges that may change. These facts stay fixed over the whole group.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The static facts shared by all writes to the context at offset `c`. -/
structure Writer (p : Permissions) (sp c : Word) (m : Memory) (rs : List (Word × Nat)) :
    Prop where
  /-- The mapped code and stack block. -/
  env : Env p sp m
  /-- All changed ranges are writable. -/
  own : ∀ r ∈ rs, Span p.writable r.1 r.2
  /-- The stack below the frame may change. -/
  low : (sp + below.1, below.2) ∈ rs
  /-- The context may change. -/
  obj : (sp + c, 104) ∈ rs
  /-- The context is aligned in the frame. -/
  slot : Slot c 8
  /-- It ends inside the frame. -/
  fits : (c - below.1).toNat + 104 ≤ 4928
  /-- It lies above the stack used by calls. -/
  apart : DisjointRead (sp + below.1) 4096 (sp + c) 104

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
