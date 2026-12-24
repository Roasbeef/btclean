import BtcLean.Impl.ISA.RV64.ExecuteSwitchLoop
import BtcLean.Impl.ISA.RV64.ExecuteDataEffects

/-!
  # A second RV64 push consumes the rest of the unlocking script

  Checked claims:
  * The second push preserves the first slot and both script headers.
  * The cursor reaches the exact end even when either payload is empty.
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

/-- A complete second data push finishes the unlocking script with
both slots in order, preserving the engine inputs for the switch. -/
theorem FirstPush.beforeSwitchPair {op : UInt8} {tail : List UInt8}
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat
      token (op :: tail) s t)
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
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, op :: tail))
    (second : Script.Token.read op tail = some (next, []))
    (kind : (1 ≤ next.opcode.toNat ∧ next.opcode.toNat ≤ 78) ∨ next = ⟨0, []⟩)
    (bound : next.data.length ≤ 520) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) script 0 bytes bytes.length sigCap.toNat
        2 1 0 w ∧
      PushItems p live m old main script sigCap.toNat [token, next] w.mem ∧
      PushControl vm s.mem w.mem ∧
      SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) w.mem ∧
      LockFields vm pair s.mem w.mem) := by
  obtain ⟨suffix, w, run, state, item, control, inputs, fixed⟩ :=
    req.beginHolding success env image ctx clear free clearPair away frame array
      nonempty size parsed
  have inside : token.byteSize < bytes.length := by
    have length := congrArg List.length suffix
    rw [List.length_cons, List.length_drop] at length
    omega
  have whole : Spend.Parses (bytes.drop token.byteSize) := by
    rw [← suffix]
    exact (Spend.parses_cons op tail).mpr ⟨_, _, second, Spend.parses_nil⟩
  rw [List.drop_eq_getElem_cons inside] at suffix
  obtain ⟨rfl, rfl⟩ := List.cons.inj suffix
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  have engine := (returnedFrame success).engine
  obtain ⟨_, _, path, _, last, _, _, _, _, _, _, stored, step, go, mem, ready⟩ :=
    state.nextStep ctx env images image engine clear size inside (by decide)
  have same := mem.trans stored
  obtain ⟨remaining, _, after, push, post, slot, prev, ctrl, out, effects, pushed⟩ :=
    ready.pushDataEffects (.inl rfl) (.of success) env images image ctx code dispatch table
      clear free frame array (by decide) size inside whole second kind bound
  have stack := h.atDepth (i := 1) (by decide)
  have extra := pushed.switchStored effects (initial := w.mem)
    (fun a k _ gap => by rw [same]; exact gap.read_store _ _)
    inputs.zero inputs.ptr inputs.locking success stack clear clearPair away array
  have locked := pushed.lockFields effects (initial := w.mem)
    (fun a k _ gap => by rw [same]; exact gap.read_store _ _) success stack clear clearPair away
  have saved : PriorSlots main 1 w.mem after.mem := by
    intro i hi off fits
    refine (prev i hi off fits).trans ?_
    rw [same]
    exact priorSlots_index h.away (d := 1) (by decide) _ _ i hi off fits
  have kept := item.singleton.keep saved post.kept
  have all := kept.append (token := next) (by simpa using slot)
  have consumed := congrArg List.length remaining
  rw [List.length_drop, List.length_nil] at consumed
  have fits := pushFits inside second
  have endPos : token.byteSize + next.byteSize = bytes.length := by omega
  rw [endPos] at post
  refine ⟨after, run.trans (((path.tail last).trans go).trans push), post, all,
    control.trans (PushControl.trans ?_ ctrl), extra, fixed.trans locked⟩
  rw [same]
  exact PushControl.ordinalStore ..

end BtcLean.Impl.ISA.RV64.Execute
