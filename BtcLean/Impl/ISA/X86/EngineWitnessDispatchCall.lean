import BtcLean.Impl.ISA.X86.EngineWitnessDispatchImages

/-!
  # The signature checker sees the returned digest

  Checked claims:
  * The measured verifier frame supplies the receiver and
    cache word at the checked +269 call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- The 104-byte local record begins above the five argument words. -/
def packetPtr : Word := removalSP + 56

/-- The two clears, all twelve slice stores and the checker link. -/
def dispatchMem (y : State) : Memory :=
  let localMem := checkBlankMem y.mem (removalSP + 8)
  let fields := dispatchFields localMem (removalSP + 8) (resultSP + 432) y.regs
  storeLE 8 fields removalSP (btcdAMD64BaseSigVerifierVerifyBase + 269)

/-- The actual digest result reaches the linked checker without
a cache. Its single changed region stays below both saved links. -/
structure DispatchCall (y d : State) : Prop where
  /-- The trace starts at the real hash return. -/
  trace : CheckedTrace permissions y d
  /-- The next instruction is the checker entry. -/
  pc : d.pc = btcdAMD64CheckSignatureBase
  /-- The engine's nil cache pointer is in AX. -/
  cache : d.regs 0 = 0
  /-- The other argument is the current stack record. -/
  packet : d.regs 3 = packetPtr
  /-- The caller frame and Go thread survive. -/
  caller : d.regs 4 = removalSP ∧ d.regs 5 = removalSP + 160 ∧
    d.regs 14 = 0x6000 ∧ d.fsBase = y.fsBase ∧ d.regs 46 = 0 ∧ d.regs 47 = 0
  /-- All stores are exactly those issued by the linked code. -/
  mem : d.mem = dispatchMem y

/-- The digest continuation and restored caller reach the cache
test using the measured receiver and engine slots. -/
theorem DispatchCall.resume (pos : y.pc = btcdAMD64BaseSigVerifierVerifyBase + 101)
    (top : y.regs 4 = removalSP + 8) (bp : y.regs 5 = removalSP + 160)
    (thread : y.regs 14 = 0x6000) (lo : y.regs 46 = 0) (hi : y.regs 47 = 0)
    (images : DispatchImages y.mem)
    (slot : readLE y.mem (removalSP + 176) 8 = resultSP + 432)
    (engine : readLE y.mem (resultSP + 432) 8 = window 0)
    (nil : readLE y.mem (window 0 + 88) 8 = 0) : ∃ d, DispatchCall y d := by
  obtain ⟨code, ex, _⟩ := images.base
  have write : UserSpan permissions.writable (removalSP + 8) 152 :=
    writable (by decide) (by decide)
  obtain ⟨u, first, entry, cleared, regs, tls⟩ :=
    dispatchBlank code ex write pos top lo hi
  have arg : readLE u.mem (removalSP + 8 + 168) 8 = resultSP + 432 := by
    rw [cleared, checkBlankMem_frame _ _ (separate (by decide) (by decide) (by decide))]
    exact slot
  obtain ⟨v, mid, pc, copied, kept, seg⟩ := dispatchFill (Eval.preserve first code ex) ex write
    (readable (by decide)) (readable (by decide)) entry (by rw [regs]; exact top) arg
  have frame : Framed y.mem v.mem (removalSP + 8) 152 := by
    rw [copied, cleared]
    exact fun a n gap => (dispatchFields_frame a n gap).trans (checkBlankMem_frame _ _ gap)
  have next := first.trans mid
  have vm : readLE v.mem (resultSP + 432) 8 = window 0 :=
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans engine
  obtain ⟨addr, sp, base, gor, low, high, dx, _⟩ := kept
  rw [regs] at sp base gor low high dx
  obtain ⟨_, d, last, site, fs, store, cache, bx, rsp, rbp, g, l, h⟩ :=
    dispatchCheck (sp := removalSP) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve next code ex) ex (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) addr vm (sp.trans top)
  rw [← pc] at last
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), nil] at cache
  exact ⟨d, next.trans last, site, cache, bx.trans dx,
    ⟨rsp, rbp.trans (base.trans bp), g.trans (gor.trans thread), fs.trans (seg.trans tls),
      l.trans (low.trans lo), h.trans (high.trans hi)⟩,
    by rw [store, copied, cleared, regs]; rfl⟩

/-- The real receiver and engine from the selected input supply the
checker arguments after the missing-output hash return. -/
theorem SingleReturned.dispatch (returned : SingleReturned g y)
    (images : DispatchImages y.mem)
    (slot : readLE y.mem (removalSP + 176) 8 = resultSP + 432)
    (engine : readLE y.mem (resultSP + 432) 8 = window 0)
    (nil : readLE y.mem (window 0 + 88) 8 = 0) : ∃ d, DispatchCall y d :=
  DispatchCall.resume returned.pc returned.caller.1 returned.caller.2.1
    returned.caller.2.2.1 returned.caller.2.2.2.2.1 returned.caller.2.2.2.2.2
    images slot engine nil

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
