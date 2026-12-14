import BtcLean.Impl.ISA.X86.ExecuteDepthBox
import BtcLean.Impl.ISA.X86.ExecuteFalseReturn

/-!
  # Propagating the x86-64 stack-size error to the caller

  The depth failure returns directly from Step. The loop and the
  public Execute wrapper forward its nonnil error interface.

  Checked claims:
  * Three checked returns preserve the type, copied error and
    exact engine counters at the first excess stack item.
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

/-- The recovered caller sees a nonnil error interface with code
16 and its machine nil test gives the reported verdict. -/
def DepthRejected (live : Word → Prop) (m : Memory) (old fs vm main bp ra g index : Word)
    (size : Nat) (verdict : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = old + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧
  t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) 16 0xad0283 38 ∧ DepthFields t.mem vm main index size ∧
  Preserved live old 296 m t.mem ∧ (t.regs 0 == 0) = verdict

/-- The conversion continuation, loop and wrapper use their
original links to return the same error and reject the script. -/
theorem DepthCopy.finish {n : Nat}
    (back : DepthCopy live m old fs vm main bp ra g index n t)
    (images : Images p live old m) (box : DepthImages p live old m)
    (read : UserSpan p.readable (child old) 440) (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (DepthRejected live m old fs vm main bp ra g index n false) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, thread, seg, lo, hi, nz, err, links, fields, kept⟩ := back
  dsimp only at addr top thread seg lo hi nz err kept links fields
  subst pc tls
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have itab := box.table.after kept
  obtain ⟨caller, original, outer, base, _, inner, saved, _⟩ := links
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, call, _, ret, dest, stack, _, tg, seg, l, h,
    mem, _, typ, value⟩ :=
    leaveDepthError (f := flags) (fs := fs) method.1 method.2.1 read top saved inner
  dsimp only at dest stack tg seg l h mem typ value
  subst pc heap tls
  obtain ⟨_, ⟨pc, b, fl', heap, tls⟩, run, _, last, target, sp', _, g', seg, l', h',
    same, tab, obj⟩ :=
    leaveFailedLoop (f := fl) (fs := fs) loop.1 loop.2.1 read typ stack base outer
  dsimp only at target sp' g' seg l' h' same tab obj
  subst pc heap tls
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, bp', goroutine, segment, low, high,
    endMem, forward, result⟩ :=
    leaveWrapper (f := fl') (fs := fs) wrapper.1 wrapper.2.1 read sp' original caller canonical
  have nonnil : u.regs 0 = btcdAMD64ErrorITabBase := forward.trans (tab.trans typ)
  have ptr : u.regs 3 = rs 0 := result.trans (obj.trans value)
  refine ⟨before, u, (call.tail ret).trans ((run.tail last).trans tail), decoded, finalStep,
    pc, rsp.trans (callerTop old), bp', goroutine.trans (g'.trans (tg.trans thread)), segment,
    low.trans (l'.trans (l.trans lo)), high.trans (h'.trans (h.trans hi)), nonnil, ?_⟩
  rw [endMem, ptr, nonnil]
  exact ⟨nz, itab.1, err, fields, kept, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
