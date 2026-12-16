import BtcLean.Impl.ISA.X86.EngineWitnessDispatchRoute

/-!
  # Selecting ECDSA through the reached signature packet

  Checked claims:
  * The measured zero tag branches to the ECDSA call and
    its three argument triples come from the checker memory.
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


/-- The linked signature call has a live return link and the exact
argument registers read from the earlier check record. -/
structure CryptoAt (d e f : State) : Prop where
  /-- The selector reaches this exact state. -/
  trace : CheckedTrace permissions e f
  /-- The primitive is reached at its real entry point. -/
  pc : f.pc = btcdAMD64ECDSAVerifyBase
  /-- The incoming nine registers carry three arguments. -/
  args : DispatchArgs d.mem packetPtr f.regs
  /-- The stack pointer and caller registers reach the primitive. -/
  caller : f.regs 4 = ecdsaSP ∧ f.regs 5 = ecdsaSP + 80 ∧ f.regs 14 = 0x6000 ∧
    f.fsBase = d.fsBase ∧ f.regs 46 = 0 ∧ f.regs 47 = 0
  /-- Only the saved BP and pushed link change on this second call. -/
  mem : f.mem = storeLE 8 (storeLE 8 e.mem (ecdsaSP + 80) (e.regs 5)) ecdsaSP
    (btcdAMD64VerifySigCheckBase + 113)

/-- The zero tag on the cache miss path passes the original record
to the ECDSA primitive through the checked nine loads. -/
theorem SelectorAt.invoke (route : SelectorAt d e) (h : DispatchAt j y d) :
    ∃ f, CryptoAt d e f := by
  obtain ⟨mapped, ex, _⟩ := h.images.kind
  obtain ⟨top, _, thread, tls, lo, hi⟩ := route.caller
  have prior : readLE e.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [route.mem, DisjointRead.read_store, DisjointRead.read_store, h.images.original.guard]
    all_goals exact separate (by decide) (by decide) (by decide)
  have tag : readLE e.mem packetPtr 1 = 0 := by
    rw [route.mem, DisjointRead.read_store, DisjointRead.read_store, h.call.tag]
    all_goals exact separate (by decide) (by decide) (by decide)
  obtain ⟨_, z, path, pc, ptr, sp, mem, bp, g, seg, l, k⟩ :=
    dispatchKind (sp := ecdsaSP) (r := e.regs) (f := e.flags) (fs := e.fsBase)
      (Eval.preserve route.trace mapped ex) ex (writable (by decide) (by decide))
      (by rw [thread]; exact readable (by decide))
      (by rw [thread, prior]; decide) top (by rw [route.packet]; exact readable (by decide))
      (by rw [route.packet]; exact separate (by decide) (by decide) (by decide))
      (by rw [route.packet]; exact tag)
  rw [← route.pc] at path
  have first : CheckedTrace permissions e z := path
  obtain ⟨_, f, last, target, stack, store, base, gor, fs, low, high, args⟩ :=
    dispatchInvoke (sp := ecdsaSP) (r := z.regs) (f := z.flags) (fs := z.fsBase)
      (Eval.preserve (route.trace.trans first) mapped ex) ex (writable (by decide) (by decide))
      (by rw [ptr, route.packet]; exact readable (by decide)) sp
  rw [← pc] at last
  refine ⟨f, first.trans last, target, ?_, ⟨stack, base.trans bp, gor.trans (g.trans thread),
    fs.trans (seg.trans tls), low.trans (l.trans lo), high.trans (k.trans hi)⟩, ?_⟩
  · rw [ptr, route.packet, mem, route.mem] at args
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [DispatchArgs, DisjointRead.read_store] at args
    exact args
  rw [store, mem]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
