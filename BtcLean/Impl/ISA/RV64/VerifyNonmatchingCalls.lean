import BtcLean.Impl.ISA.RV64.VerifyNonmatching

/-!
  # Two RV64 calls on nonmatching scripts

  The verifier can establish both negative results from a short
  size alone or use the linked template proofs on original bytes.

  Checked claims:
  * Each predicate returns zero under either input representation.
  * Both restore the registers and preserve memory outside their frames.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {base sp low guard obj : Word} {keep next : Word → Nat → Prop}

/-- Both ways to rule out a P2SH template lead to a checked false return. -/
theorem Nonmatching.p2sh (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (safe : DisjointRead sp 32 base coreRV64IsPayToScriptHash.size)
    (read : Span p.readable sp 32) (write : Span p.writable sp 32)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 32)
    (link : r 1 &&& ~~~1 = r 1)
    (cell : DataAccess p.readable (base + 0x6b1602#64) 8)
    (ptr : readLE m (base + 0x6b1602#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 32 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (input : Nonmatching p m (r 10) keep)
    (gap : ∀ a n, keep a n → DisjointRead sp 32 a n)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size) :
    Returns p ⟨base, r, m⟩ (ShortReturn r m sp 32) := by
  rcases input with short | ⟨data, stop, bytes, layout, view, access, span, obj, script, no, _⟩
  · exact shortP2SH mapped safe read write aligned stack link cell ptr valid apart length short ex
  have result := P2SH.returns_matches mapped safe read write aligned stack link cell ptr valid
    apart length access layout view (gap _ _ obj) (gap _ _ script) span ex
  rw [no] at result
  exact result

/-- Both ways to rule out a witness program lead to a checked false return. -/
theorem Nonmatching.witness (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead sp 96 base coreRV64IsWitnessProgram.size)
    (read : Span p.readable sp 96) (write : Span p.writable sp 96)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 96)
    (link : r 1 &&& ~~~1 = r 1)
    (cell : DataAccess p.readable (base + 0x6b1054#64) 8)
    (cellGap : DisjointRead sp 96 (base + 0x6b1054#64) 8)
    (sizeGap : DisjointRead sp 96 (r 10 + 28) 4)
    (ptr : readLE m (base + 0x6b1054#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 96 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (input : Nonmatching p m (r 10) keep)
    (gap : ∀ a n, keep a n → DisjointRead sp 96 a n)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size) :
    Returns p ⟨base, r, m⟩ (ShortReturn r m sp 96) := by
  rcases input with short | ⟨data, stop, bytes, layout, view, access, span, obj, script, _, no⟩
  · exact shortWitness mapped safe read write aligned stack link cell cellGap sizeGap ptr
      valid apart length short ex
  exact Witness.returns_none mapped safe read write aligned stack link cell cellGap ptr valid
    apart length access layout view (gap _ _ obj) (gap _ _ script) span ex no

end BtcLean.Impl.ISA.RV64.Verify
