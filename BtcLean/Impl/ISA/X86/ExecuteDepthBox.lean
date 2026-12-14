import BtcLean.Impl.ISA.X86.ExecuteDepthError
import BtcLean.Impl.ISA.X86.ExecuteDepthFrame

/-!
  # Copying the x86-64 stack-size error

  Step invokes convT directly when the sum of the depths first
  exceeds 1,000. The caller supplies a response for that linked
  request and protects its own live reads and suspended frames.

  Checked claims:
  * Step passes error 16 and the 38-byte message header to convT.
  * The response resumes Step at the pushed link with a nonzero
    pointer to the copied error and the final engine state intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script len sigCap main alt bp ra g data index : Word}
  {s t u start : State} {f : Flags} {bytes : List UInt8} {respond : State → Option State}
  {tokens : List Script.Token} {cap : Nat} {capacity : Word}

/-- The first depth error uses the conversion entry and linked
error table without reaching DropN or the final Boolean test. -/
structure DepthImages (p : Permissions) (live : Word → Prop) (old : Word)
    (m : Memory) : Prop where
  /-- The call reaches the mapped runtime helper. -/
  convert : Loaded live old m btcdAMD64ConvTBase btcdAMD64ConvT
    (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
  /-- The concrete error itab is initialized and readable. -/
  table : Loaded live old m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
    (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)

/-- The runtime pops the link to Step and returns a nonzero
pointer to the copied header. All caller links survive. -/
def DepthCopy (live : Word → Prop) (m : Memory) (old fs vm main bp ra g index : Word)
    (size : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 1839 ∧ t.regs 4 = child old + 128 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 ≠ 0 ∧ Spend.ErrorAt t.mem (t.regs 0) 16 0xad0283 38 ∧
  SavedCalls t.mem (child old) vm bp ra ∧ DepthFields t.mem vm main index size ∧
  Preserved live old 296 m t.mem

/-- The linked depth branch calls convT with the exact error
object and receives the copy with the suspended slots intact. -/
theorem PushResult.boxDepth
    (h : PushResult p live m old fs vm main bp ra g data index bytes cap tokens t)
    (depth : tokens.length = 1001) (images : Images p live old m)
    (read : UserSpan p.readable (child old) 440) (write : UserSpan p.writable (child old) 440)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (clear : Clear old vm 440) (box : DepthImages p live old m)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdAMD64EngineStepBase + 1839) 16 0xad0283 38 t u ∧
      DepthCopy live m old fs vm main bp ra g index bytes.length u := by
  have method := images.method.after h.kept
  have gap := separate (free _ _ method.2.2.1 method.2.2.2)
  have size : readLE t.mem (vm + 296) 8 = 1001 := by
    simpa [BitVec.add_assoc, depth, word] using h.header.2.1
  have saved := h.saved.2.2.2.2.2.2.2
  have alt := h.context.2.2.2.1
  obtain ⟨pc, rs, flags, mem, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, nil, _⟩ := h.back
  dsimp only at addr top thread seg lo hi nil saved size alt
  subst pc tls
  obtain ⟨_, call, path, target, stack, tg, segment, low, high, ty, arg, frame, link, fields⟩ :=
    stackExcess (f := flags) (fs := fs) method.1 method.2.1 read write gap engine.1.2.1
      top nil saved size alt lo hi
  have kept := h.depthKeep free frame
  have entry := box.convert.after kept
  rw [← arg] at fields
  rw [← stack] at link
  obtain ⟨u, via, dest, back, goroutine, tls, l, h', keep, nz, copy⟩ :=
    convert runtime path target entry.1 entry.2.1 link
      (by rw [stack]; exact Spend.xSlot read (by decide)) low high ty
      (by rw [arg]; exact Spend.xSlot read (by decide)) fields
  obtain ⟨calls, finalFields⟩ := h.depthFrame depth clear frame regions keep
  rw [stack, BitVec.add_assoc] at back
  refine ⟨u, via, dest, back, goroutine.trans (tg.trans thread), tls.trans segment, l, h', nz,
    copy, calls, finalFields, ?_⟩
  intro a n held outside
  exact (keep.read (regions.outside a n held outside)).trans (kept a n held outside)

end BtcLean.Impl.ISA.X86.Execute
