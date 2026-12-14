import BtcLean.Impl.ISA.X86.ExecutePushContext
import BtcLean.Impl.ISA.X86.ExecuteRepeat
import BtcLean.Impl.ISA.X86.ExecuteLimit

/-!
  # Returning to Step after an x86-64 data push

  The main stack has gained one entry. A nonempty suffix means
  Step must return false with a nil error, and the loop reloads the
  receiver and enters Step again.

  Checked claims:
  * A push within the stack limit followed by another byte reaches
    the next Step call. The opcode index and link are the only stores
    on this path from the checked dispatch return.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- The repeated call enters Step on the same goroutine and engine,
with the advanced ordinal and the loop link in its original slot. -/
def AtRepeat (m : Memory) (sp fs vm g ordinal : Word) (s : State) : Prop :=
  s.pc = btcdAMD64EngineStepBase ∧ s.regs 4 = sp + 376 ∧ s.regs 5 = sp + 400 ∧
  s.regs 0 = vm ∧ s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.mem = repeatCall m sp vm ordinal

/-- After a successful dispatch, Step checks the updated depth,
returns to Execute and is called again on the remaining bytes. -/
theorem repeatAfter {threadID : Word}
    (addr : t.pc = btcdAMD64EngineStepBase + 331)
    (top : t.regs 4 = sp + 128)
    (thread : t.regs 14 = threadID) (seg : t.fsBase = fs)
    (lo : t.regs 46 = 0) (hi : t.regs 47 = 0) (nil : t.regs 0 = 0)
    (input : Input t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap)
    (idx : readLE t.mem (vm + 160) 8 = ordinal)
    (main : readLE t.mem (vm + 296) 8 = word d)
    (access : StepAccess p sp vm g data bytes)
    (write : UserSpan p.writable vm 440)
    (saved : SavedCalls t.mem sp vm bp ra)
    (method : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep t.mem)
    (loop : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop t.mem)
    (exec : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (empty : readLE t.mem (vm + 328) 8 = 0) (depth : d ≤ 1000)
    (more : pos < bytes.length) (bound : bytes.length ≤ 10000) :
    CheckedArrives p t (AtRepeat t.mem sp fs vm threadID ordinal) := by
  have err : readLE t.mem (vm + 248) 8 = 0 := by
    simpa [BitVec.add_assoc] using input.clear
  have cursor : signed32 (readLE t.mem (vm + 204) 4) = pos := by
    simpa [BitVec.add_assoc] using input.view.cursor
  have size : readLE t.mem (vm + 184) 8 = word bytes.length := by
    simpa [BitVec.add_assoc] using input.view.size
  obtain ⟨pc, rs, flags, heap, tls⟩ := t
  obtain ⟨_, _, _, _, receiver, link, base, engine⟩ := saved
  dsimp only at addr top thread seg lo hi nil engine method idx err cursor size empty main ⊢
  subst pc tls
  obtain ⟨initial, ⟨pc, a, fl, mem, tls⟩, run, ready, stack, _, reg, segment, l, h, ptr, same⟩ :=
    stackLimitWithin (f := flags) (fs := fs) method access.step access.read access.engine
      top nil engine main depth empty
  dsimp only at ready stack reg segment l h ptr same
  subst pc mem tls
  obtain ⟨_, ⟨pc, b, f, mem, tls⟩, path, _, last, dest, rsp, rbp, reg', seg', low, high,
      memory, cont, err', _⟩ :=
    returnMore (f := fl) (fs := fs) method access.step (missesText write access.step)
      access.engine write access.read access.apart stack base link ptr idx err cursor
      size more bound
  dsimp only at dest rsp rbp reg' seg' low high memory cont err'
  subst pc mem tls
  have reload := (access.apart.flip.storeField 160 8 (by decide)).field 416 8 (by decide)
  have text := loop.afterStore 8 (ordinal + 1) ((missesText write exec).storeField 160 8
    (by decide))
  obtain ⟨_, v, tail, entry, rsp', rbp', g', fs', lo', hi', vm', mem'⟩ :=
    Execute.again (f := f) (fs := fs) text exec access.read access.write rsp
      ((reload.read_store _ _).trans receiver) cont err'
  exact ⟨initial, v, (run.trans (path.tail last)).trans tail, entry, rsp', rbp'.trans rbp,
    vm', g'.trans (reg'.trans (reg.trans thread)), fs', lo'.trans (low.trans (l.trans lo)),
    hi'.trans (high.trans (h.trans hi)), mem'⟩

/-- With an empty alternate stack and a nonempty suffix, the
successful push passes the aggregate depth check up to 1000 and
the linked return and loop enter Step again. -/
theorem PushedSlice.again
    (done : PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t)
    (access : StepAccess p sp vm g data bytes)
    (write : UserSpan p.writable vm 440)
    (saved : SavedCalls t.mem sp vm bp ra)
    (method : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep t.mem)
    (loop : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop t.mem)
    (exec : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (empty : readLE t.mem (vm + 328) 8 = 0) (depth : d + 1 ≤ 1000)
    (more : pos + token.byteSize < bytes.length) (bound : bytes.length ≤ 10000) :
    CheckedArrives p t (AtRepeat t.mem sp s.fsBase vm (s.regs 14) ordinal) := by
  obtain ⟨addr, top, _, thread, seg, lo, hi, nil, _, _, header, _⟩ := done.back
  have main : readLE t.mem (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using header.2.1
  exact repeatAfter addr top thread seg lo hi nil done.next done.position main
    access write saved method loop exec empty depth more bound

end BtcLean.Impl.ISA.X86.Execute
