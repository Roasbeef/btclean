import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Site
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
# The frame of `CheckTxInputs` on x86-64

Checked claims:

* `FeeSaved.copied`: the frame survives a step that keeps its bytes.
* `FeeSaved.copy`: a call that may change the view keeps every byte of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Through Watching fixed_copy taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {tx : Tx} {utxos coins : UtxoSet} {F F' T : List (Word × Nat)}
  {k spent height : Nat} {m mid heap : Memory}

/-- The frame of `CheckTxInputs`. -/
structure FeeSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop where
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
  /-- The address of the fee. -/
  fee : readLE heap (r 4 - 736#64) 8 = r 8
  /-- The code of the function. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- The code of the coin cache. -/
  coins : Linked p CoreCoinsAMD64.image heap

/-- The frame survives a step that keeps its bytes. -/
theorem FeeSaved.copied (h : FeeSaved p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 760#64) (r 4 - 760#64) 768) :
    FeeSaved p fs r m heap := by
  have guard := fixed_copy (p := user p) same host.guardFixed
  obtain ⟨back, s15, s14, s13, s12, s5, s3, sg, fee, code, coins⟩ := h
  have code := code.frozen same
  have coins := coins.frozen same
  constructor <;> x_fact

/-- A call that may change the view and the stack below the frame keeps the frame. -/
theorem FeeSaved.copy {R : Memory → Nat → Prop} (site : FeeSite V r tx utxos height F m)
    (now : Watching V (r 4 - 66344#64, 66344) (r 2) coins F m spent F' mid)
    (step : Through H R F' T k mid heap) (apart : ∀ q ∈ T, Apart q (r 4 - 760#64, 768)) :
    Copy mid heap (r 4 - 760#64) (r 4 - 760#64) 768 := by
  have stack := site.stack
  have top := site.top
  have frame : Part (r 4 - 760#64, 768) (r 4 - 66344#64, 66352) := by region
  refine step.copy (taken_part (now.step.owned site.taken site.off) frame) fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact (now.grown.apart (n := 66352) site.taken site.off q mem).mono_right frame
  · exact apart q mem

end BtcLean.Impl.ISA.X86.Chain
