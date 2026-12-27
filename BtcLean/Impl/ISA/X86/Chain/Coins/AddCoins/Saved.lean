import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
# The frame of `AddCoins` on x86-64

The function saves six registers and the guard on its stack.

Checked claims:

* `PutSaved.copied`: the frame survives a call that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {r : Nat → Word} {m mid heap : Memory}

/-- The frame of `AddCoins`. -/
structure PutSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8
  /-- The code of the function. -/
  code : Linked p CoreCoinsAMD64.image heap

/-- The frame survives a step that keeps its bytes. -/
theorem PutSaved.copied (h : PutSaved p fs r m mid) (host : Host p lib fs)
   
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) :
    PutSaved p fs r m heap := by
  have guard := fixed_copy (p := user p) same host.guardFixed
  obtain ⟨back, s15, s14, s13, s12, s5, s3, sg, code⟩ := h
  have code := code.frozen same
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
