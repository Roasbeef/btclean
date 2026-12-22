import BtcLean.Impl.ISA.X86.ExecutePushReturn
import BtcLean.Impl.ISA.X86.ExecuteZeroPush
import BtcLean.Impl.ISA.RV64.ExecuteZeroStored

/-!
  # The x86-64 nil-slice push on a fresh script stack

  The OP_0 jump target reads the original header and stores the nil
  slice. The measured two returns restore the Step caller.

  Checked claims:
  * OP_0 uses the shared first-slot memory update and returns a nil error.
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

variable {main ptr len capacity : Word} {d slots : Nat}

/-- The selected OP_0 handler on an empty stack returns the checked
nil slice through both of its original links. -/
def EmptyHandler (p : Permissions) : Prop :=
  ∀ {m : Memory} {sp fs vm g data main : Word} {bytes : List UInt8} {t : State},
    HandlerWith (sliceStores m sp 0) sp fs vm g 0 0 0 0 t →
    StepAccess p sp vm g data bytes →
    PushSpace p sp vm main data bytes.length 0 1003 →
    SliceAt m (vm + 288) main 0 1003 →
    Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode t.mem →
    UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size →
    Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode t.mem →
    UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size →
    readLE m (sp + 120) 8 = btcdAMD64EngineStepBase + 331 →
    readLE m btcdAMD64Barrier 4 = 0 →
    Returns p t (SliceBack m sp fs vm g main 0 1003 0 0 0)

/-- The measured OP_0 target implements the nil-slice handler on a fresh stack. -/
theorem HandlerWith.pushEmpty : EmptyHandler p := by
  intro m sp fs vm g data main bytes t req access space stack mapped ex method code link disabled
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, engine, _, _, _, _, _, mem⟩ := req
  dsimp only at addr top thread seg lo hi engine mem mapped method
  change pc = Opcode.target 0 at addr
  rw [Opcode.constant_targets.1] at addr
  change out = pushSpills m sp vm 0 0 0 at mem
  subst pc out tls
  have header := pushSpills_stack (d := 0) (slots := 1003) access.apart stack 0 0 0
  have flag : readLE (pushSpills m sp vm 0 0 0) btcdAMD64Barrier 4 = 0 :=
    (pushSpills_framed _ _ _ _ _ _ _ _ (fun i h => le_trans (by decide)
      (access.stackFlag i h))).trans disabled
  obtain ⟨_, ⟨pc, a, f, heap, tls⟩, pre, dest, sp', _, g₁, segment, l, u, array, v, one, same⟩ :=
    skipGrowth (f := flags) (fs := fs) mapped ex access.engine engine header
  dsimp only at dest sp' g₁ segment l u array v one same
  subst pc heap tls
  have item : UserSpan p.writable main 24 := by
    simpa [UserSpan] using space.items.field 0 24 (by decide)
  have off : DisjointRead main 24 btcdAMD64Barrier 4 := by
    simpa using space.slotFlag.storeField 0 24 (by decide)
  obtain ⟨_, ⟨pc, b, fl, out, tls⟩, stores, back, rsp, _, g', seg', l', u', endMem⟩ :=
    pushZero (f := f) (fs := fs) mapped ex (missesText space.write ex) (missesText item ex)
      space.write item space.flag off access.barrier flag v array one
  dsimp only at back rsp g' seg' l' u' endMem
  rw [RV64.Execute.pushedZero_eq_write] at endMem
  subst pc out tls
  have path := pre.trans stores
  obtain ⟨base, caller, bp, step⟩ :=
    pushMemory_links (d := 0) access.apart (space.frame.storeField 0 24 (by decide))
      link 0 0 0
  obtain ⟨_, ⟨pc, c, f', heap, tls⟩, run, _, ret, next, pos, _, tg, seg, low, high, mem,
    nil, zero⟩ :=
    leaveZero (f := fl) (fs := fs) (Eval.preserve path mapped ex) ex access.read
      (rsp.trans (sp'.trans top)) base caller
  dsimp only at next pos tg seg low high mem nil zero
  subst pc heap tls
  have through := path.trans (run.tail ret)
  obtain ⟨before, res, finish, decode, last, final, stack', saved, thread', segment, l₂, u₂,
    same, err, value⟩ :=
    leaveOpcode (f := f') (fs := fs) (Eval.preserve through method code) code
      access.read pos bp step
  refine ⟨before, res, through.trans finish, decode, last, final, stack', saved, ?_, segment,
    ?_, ?_, err.trans nil, value.trans zero, same, ?_⟩
  · exact thread'.trans (tg.trans (g'.trans (g₁.trans thread)))
  · exact l₂.trans (low.trans (l'.trans (l.trans lo)))
  · exact u₂.trans (high.trans (u'.trans (u.trans hi)))
  rw [same]
  exact StackPush.fields (d := 0) (slots := 1003) header
    (space.away.storeField 0 24 (by decide)) 0 0 0

end BtcLean.Impl.ISA.X86.Execute
