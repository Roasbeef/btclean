import BtcLean.Impl.ISA.RV64.ExecuteSwitchFirst

/-!
  # A sequence of RV64 unlocking pushes before the script switch

  Each nonterminal Step updates the opcode index. The next Step
  saves the tokenizer pointer again. Neither operation changes the
  original pair of scripts or the earlier stack items.

  Checked claims:
  * The last push reaches the depth check with every slice intact.
  * The byte cursor reaches the end and the ordinal counts pushes.
  * Step retains the inputs needed to select the locking script.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- All unlocking pushes retain the fixed engine fields and the two headers. -/
theorem FirstPush.beforeSwitchHolding
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat token rest s t)
    (success : Success p live old vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) script sigCap bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (clearPair : Clear old pair 48) (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (seq : Spend.PushSequence rest tokens) (count : tokens.length + 1 ≤ 1000) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) script 0 bytes bytes.length sigCap.toNat
        (tokens.length + 1) tokens.length 0 w ∧
      PushItems p live m old main script sigCap.toNat (token :: tokens) w.mem ∧
      PushControl vm s.mem w.mem ∧
      SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) w.mem ∧
      LockFields vm pair s.mem w.mem) := by
  obtain ⟨suffix, w, run, state, item, control, inputs, fixed⟩ :=
    req.beginHolding success env image ctx clear free clearPair away frame array
      nonempty size parsed
  rw [suffix] at seq
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  have engine := (returnedFrame success).engine
  obtain ⟨v, loop, cursor, _, within, tailSeq, done, items, next, final⟩ :=
    state.loopKeeping (prior := [token]) (tokens := tokens) (more := []) item.singleton
      (by simp) (by simpa using pushFits nonempty parsed) (by simp)
      (by simpa using seq) (by simp; omega)
      (fun heap => SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) heap ∧
        LockFields vm pair s.mem heap) ⟨inputs, fixed⟩ (by
        intro u atByte depth item tail found held enough inside whole read lo hi bounded
        obtain ⟨held, before⟩ := held
        obtain ⟨_, _, path, _, last, _, _, _, _, _, _, stored, step, go, mem, ready⟩ :=
          found.nextStep ctx env images image engine clear size inside enough
        have same := mem.trans stored
        obtain ⟨remaining, _, after, push, post, slot, prev, ctrl, out, effects, pushed⟩ :=
          ready.pushEffects (.inl rfl) (.of success) env images image ctx code dispatch table
            clear free frame array (by omega) size inside whole read lo hi bounded
        have stack := h.atDepth (i := depth) (by omega)
        have extra := pushed.switchStored effects (initial := u.mem)
          (fun a k _ gap => by rw [same]; exact gap.read_store _ _)
          held.zero held.ptr held.locking success stack clear clearPair away array
        have fixed := pushed.lockFields effects (initial := u.mem)
          (fun a k _ gap => by rw [same]; exact gap.read_store _ _) success stack clear
          clearPair away
        refine ⟨remaining, after, ((path.tail last).trans go).trans push, post,
          slot, ?_, ?_, extra, before.trans fixed⟩
        · intro i hi off fits
          refine (prev i hi off fits).trans ?_
          rw [same]
          exact priorSlots_index h.away (d := depth) (by omega) _ _ i hi off fits
        refine PushControl.trans ?_ ctrl
        rw [same]
        exact PushControl.ordinalStore ..)
  have consumed := congrArg List.length (tailSeq.nil_iff.mpr rfl)
  rw [List.length_drop, List.length_nil] at consumed
  obtain rfl : cursor = bytes.length := by omega
  exact ⟨v, run.trans loop, by simpa using done, items, control.trans next, final⟩

/-- An unlocking push followed by any number of further bounded
pushes reaches the end of scriptSig with its entire stack, control
fields and locking-script header intact. -/
theorem FirstPush.beforeSwitchSequence
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat token rest s t)
    (success : Success p live old vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) script sigCap bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (clearPair : Clear old pair 48) (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (seq : Spend.PushSequence rest tokens) (count : tokens.length + 1 ≤ 1000) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) script 0 bytes bytes.length sigCap.toNat
        (tokens.length + 1) tokens.length 0 w ∧
      PushItems p live m old main script sigCap.toNat (token :: tokens) w.mem ∧
      PushControl vm s.mem w.mem ∧
      SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) w.mem) := by
  obtain ⟨v, run, state, items, ctrl, inputs, _⟩ :=
    req.beforeSwitchHolding success env images image ctx code dispatch table clear free
      clearPair away frame array nonempty size parsed seq count
  exact ⟨v, run, state, items, ctrl, inputs⟩

end BtcLean.Impl.ISA.RV64.Execute
