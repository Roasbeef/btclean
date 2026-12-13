import BtcLean.Impl.ISA.X86.ExecutePositiveFrame

/-!
  # The x86-64 return to Step after a positive push

  The dispatcher and opcode method return through the saved links.
  The first positive constant leaves a one-byte stack item with
  no opcode error.

  Checked claims:
  * Both checked returns preserve the item and caller reads.
  * From Execute, the path to the Step continuation needs one
    allocation for the number.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- Step has regained its frame and both error words are nil. The
first item names the byte written by the number encoder. -/
def AfterPositive (p : Permissions) (live protect : Word → Prop) (m heap : Memory)
    (old fs vm main bp ra g buf : Word) (op : UInt8) (n : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = child old + 128 ∧
  t.regs 5 = child old + 368 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ Numbered p protect heap old vm main bp ra buf op n t.mem ∧
  SliceAt t.mem (vm + 288) main 1 1003 ∧ SliceAt t.mem main buf 1 9 ∧
  readLE t.mem buf 1 = BitVec.ofNat 64 n ∧ Preserved live old 296 m t.mem

/-- The two linked returns restore the Step caller with the encoded
number and a nil error. -/
theorem Pushed.resume
    (req : Pushed p protect s.mem old fs vm main (r 5) ra (r 14) buf op n t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (item : DisjointRead main 24 (child old) 440) (read : UserSpan p.readable (child old) 440)
    (hi : n ≤ 16) :
    Returns p t
      (AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi', result⟩ := req
  dsimp only at addr top thread seg lo hi' result
  subst pc tls
  have kept := result.kept regions h free frame
  obtain ⟨base, link, bp, caller⟩ := result.links regions clear item
  have fields := result.fields regions h clear frame hi
  obtain ⟨_, ⟨pc, c, f', heap, tls⟩, run, _, ret, next, pos, _, tg, seg, low, high, mem,
    nil, zero⟩ :=
    leavePositive (f := flags) (fs := fs) (code.dispatch.after kept).1 code.dispatch.2.1 read
      top base link
  dsimp only at next pos tg seg low high mem nil zero
  subst pc heap tls
  obtain ⟨before, res, finish, decode, last, final, stack, saved, thread', segment, l, u,
    same, err, value⟩ :=
    leaveOpcode (f := f') (fs := fs) (code.execute.after kept).1 code.execute.2.1
      read pos bp caller
  refine ⟨before, res, (run.tail ret).trans finish, decode, last, final, stack, saved,
    thread'.trans (tg.trans thread), segment, l.trans (low.trans lo), u.trans (high.trans hi'),
    err.trans nil, value.trans zero, ?_⟩
  rw [same]
  exact ⟨result, fields.1, fields.2.1, fields.2.2, kept⟩

/-- Execute reaches Step after pushing the single positive constant
and receiving the nil result of the opcode method. -/
theorem firstPositive (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [op])
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (item : DisjointRead main 24 (child old) 440)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (runtime : NumberRuntime p protect respond (numberBase old) fs (r 14) (invoke s ra)) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) fs (r 14) buf (invoke s ra) u ∧
      AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n u := by
  obtain ⟨buf, t, path, req⟩ := firstPushed ret env images ctx code push support elem stack
    free apart frame regions room size lo hi opcode ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, run, _, endStep, result⟩ := req.resume success code free clear frame regions
    item (region ctx.access.layout.read env.read) hi
  exact ⟨buf, u, path.append (run.tail endStep), result⟩

end BtcLean.Impl.ISA.X86.Execute
