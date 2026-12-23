import BtcLean.Impl.ISA.X86.ExecutePushSequence
import BtcLean.Impl.ISA.X86.ExecutePushObserve

/-!
  # The x86-64 stack limit and final DropN call after data pushes

  The final cursor accounts for the encoded script bytes, while
  the updated opcode index counts stack items. The flag word and
  plain-script fields come from the constructor.

  Checked claims:
  * The final Step needs a positive depth even when the top payload is empty.
  * On a plain locking script, the checked sequence retains the
    caller's clean-stack setting and the final top slice.
  * The total depth passes the inclusive limit of 1000 and Step
    calls DropN with a zero count on the empty alternate stack.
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

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields)

/-- The caller has disabled the clean-stack policy in the engine. -/
def CleanOff (m : Memory) (vm : Word) : Prop :=
  (((readLE m (vm + 0) 4).truncate 32).zeroExtend 64).getLsbD 5 = false

/-- At the last stack check, the constructor's plain second
script and clean-stack setting are still in force. -/
theorem PushResult.plain
    (done : PushResult p live m old fs vm main (r 5) ra (r 14) data 1 bytes cap tokens t)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false) :
    Plain t.mem vm 1 ∧ CleanOff t.mem vm := by
  obtain ⟨idx, count, _, _, tap, _⟩ := done.context
  obtain ⟨_, _, marker, witness, _⟩ := initialPlain h
  refine ⟨⟨idx, count, control.2.1.trans marker, control.2.2.trans witness, tap⟩, ?_⟩
  have src : readLE s.mem (vm + 0) 4 = ((r 8).truncate 32).zeroExtend 64 := by
    have model := returnedFrame h
    simp (disch := decide) only [model.bytes.read, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    simpa using stacksModel_flags vm pair 0 r main alt
  rw [CleanOff, control.1, src]
  simpa [BitVec.zeroExtend, BitVec.truncate] using clean

/-- Once a nonempty push sequence exhausts the script, Step checks
the depth and calls DropN without inspecting the last payload. -/
theorem dropAtEnd
    (back : t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = child old + 128 ∧
      t.regs 5 = child old + 368 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧
      t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0)
    (calls : SavedCalls t.mem (child old) vm (r 5) ra)
    (kept : Preserved live old 296 m t.mem)
    (context : PushContext t.mem vm index)
    (input : Input t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes bytes.length capacity.toNat)
    (position : readLE t.mem (vm + 160) 8 = word (d - 1))
    (slots : SliceAt t.mem (vm + 288) main (word d) (word 1003))
    (nz : 0 < d)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (images : Images p live old m) (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (bound : bytes.length ≤ 10000) (depth : d ≤ 1000) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm (r 14) (word d)) := by
  have count : word (d - 1) + 1 = word d := by
    have eq : word (d - 1) + 1 = word (d - 1 + 1) :=
      BitVec.ofNat_add_ofNat (d - 1) 1
    rw [eq, Nat.sub_add_cancel nz]
  have err : readLE t.mem (vm + 248) 8 = 0 := by
    simpa [BitVec.add_assoc] using input.clear
  have cursor : readLE t.mem (vm + 204) 4 = word bytes.length := by
    have pos := congrArg (BitVec.ofInt 32) input.view.cursor
    rw [BitVec.add_assoc, signed32, BitVec.ofInt_toInt, BitVec.ofInt_natCast] at pos
    change (readLE t.mem (vm + 204) 4).truncate 32 = _ at pos
    rw [← Next.readFour, pos]
    apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.zeroExtend]
    omega
  have size : readLE t.mem (vm + 184) 8 = word bytes.length := by
    simpa [BitVec.add_assoc] using input.view.size
  have header : readLE t.mem (vm + 296) 8 = word d := by
    simpa [BitVec.add_assoc] using slots.2.1
  have layout := ctx.access.layout
  have method := images.method.after kept
  have saved := calls.2.2.2.2.2.2.2
  obtain ⟨_, _, _, alt, _, depth', _⟩ := context
  have idx := position
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _⟩ := back
  dsimp only at addr top base thread seg lo hi nil header alt saved idx err cursor size depth' ⊢
  subst pc tls
  obtain ⟨initial, ⟨pc, a, fl, mem, tls⟩, run, ready, stack, bp, g, segment, l, u, ptr, same⟩ :=
    stackLimitWithin (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      engine.1.2.1 top nil saved header depth alt
  dsimp only at ready stack bp g segment l u ptr same
  subst pc mem tls
  obtain ⟨_, v, route, call⟩ :=
    terminalDone (f := fl) (fs := fs) method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 (region layout.write env.write) stack (bp.trans base)
      (l.trans lo) (u.trans hi) ptr idx err cursor size depth' alt
  rw [g, thread, count] at call
  exact ⟨initial, v, run.trans route, call⟩

/-- On either script, the last push passes the linked depth check and Step calls
DropN after advancing its opcode index to the token count. -/
theorem PushResult.dropAt
    (done : PushResult p live m old fs vm main (r 5) ra (r 14) data index bytes capacity.toNat
      tokens t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (images : Images p live old m) (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (bound : bytes.length ≤ 10000) (depth : tokens.length ≤ 1000) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm (r 14) (word tokens.length)) := by
  obtain ⟨_, last, _⟩ := done.top
  have nz : 0 < tokens.length := List.length_pos_of_ne_nil (by rintro rfl; simp at last)
  exact dropAtEnd done.back done.saved done.kept done.context done.input done.position
    done.header nz engine env images ctx bound depth


/-- The last push passes the linked depth check and Step calls
DropN after advancing its opcode index to the token count. -/
theorem PushResult.drop
    (done : PushResult p live m old fs vm main (r 5) ra (r 14) (r 0) 1 bytes (r 1).toNat
      tokens t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (images : Images p live old m) (ctx : ParseInput p live m old (r 14) (r 0) (r 1) bytes)
    (bound : bytes.length ≤ 10000) (depth : tokens.length ≤ 1000) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm (r 14) (word tokens.length)) :=
  done.dropAt engine env images ctx bound depth

end BtcLean.Impl.ISA.X86.Execute
