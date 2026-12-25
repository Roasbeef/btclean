import BtcLean.Impl.ISA.RV64.ExecutePushSequence

/-!
  # The first excess main-stack item in RV64 btcd

  The two loop segments use the original constructor allocation.
  Slot 1,000 is still inside the array of 1,003 headers. Step
  checks the consensus limit after the dispatcher returns.

  Checked claims:
  * The first 1,000 pushes reach the depth check with a single
    remaining token and all 1,000 payloads in order.
  * One more push reaches the same check at the end of the script.
    The uncharged opcode has index 1,000 and the depth is 1,001.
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

variable {prior tokens : List Script.Token}

/-- The two consecutive depth checks expose the checked prefix,
the final read, and all stack slots before and after the last push. -/
def ExcessPush (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g data index : Word) (bytes : List UInt8) (capacity : Nat)
    (tokens : List Script.Token) (start t : State) : Prop :=
  ∃ prior token pos u, tokens = prior ++ [token] ∧ prior.length = 1000 ∧
    pos = (prior.map Script.Token.byteSize).sum ∧ pos < bytes.length ∧
    Spend.PushSequence (bytes.drop pos) [token] ∧
    CheckedTrace p start u ∧
    PushAfter live m old vm main ra g data index bytes pos capacity 1000 999 0 u ∧
    PushItems p live m old main data capacity prior u.mem ∧
    CheckedTrace p u t ∧
    PushAfter live m old vm main ra g data index bytes bytes.length capacity 1001 1000 0 t ∧
    PushItems p live m old main data capacity tokens t.mem

/-- Starting at Execute on the returned engine, all 1,001 dispatches
fit in the original allocation. The first excess depth is reached
immediately after the final push, before advancing its opcode index. -/
theorem executePushLimit
    (ret : Returned p live respond old vm pair main alt r m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity)
    (bound : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes tokens)
    (depth : tokens.length = 1001) (ra : Word) :
    ∃ t, ExcessPush p live m old vm main ra (r 27) data (if len = 0 then 1 else 0)
      bytes capacity.toNat tokens (invoke s ra) t := by
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have full : Spend.PushSequence (bytes[0] :: bytes.drop 1) tokens := by
    rw [← List.drop_eq_getElem_cons nonempty, List.drop_zero]
    exact seq
  obtain ⟨head, tail, more, rfl, parsed, pos, limit, later⟩ := full.read
  obtain ⟨lo, hi⟩ := Spend.pushBounds parsed pos
  obtain ⟨_, _, _, req⟩ :=
    firstPush ret env images image ctx code dispatch table stack free apart frame array ptr size
      space nonempty bound parsed lo hi limit ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨suffix, _, a, start, done, slot, _⟩ :=
    req.afterControl success env image ctx clear free frame array nonempty parsed
  rw [suffix] at later
  rw [List.length_cons] at depth
  have ne : more ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  obtain ⟨middle, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize more.getLast ne = token at eq
  subst more
  have count : ([head] ++ middle).length = 1000 := by
    simp at depth ⊢
    omega
  have index : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  obtain ⟨u, run, cursor, offset, within, rest, ready, items, _⟩ :=
    done.loopUntil (tokens := middle) (more := [token]) slot.singleton index (.of success) env
      images image ctx code dispatch table clear free frame array bound (by simp)
      (by simpa using pushFits nonempty parsed) (by simp) later
      (by rw [← List.length_append, count]; decide)
  have inside : cursor < bytes.length := by
    by_contra! ge
    cases rest.nil_iff.mp (List.drop_eq_nil_of_le ge)
  obtain ⟨t, finish, last, _, fits, exhausted, finalState, allItems, _⟩ :=
    ready.loopUntil (tokens := [token]) (more := []) items index (.of success) env images image ctx
      code dispatch table clear free frame array bound offset within (by omega) rest
      (by rw [count]; exact Nat.le_refl _)
  have endPos := congrArg List.length (exhausted.nil_iff.mpr rfl)
  rw [List.length_drop, List.length_nil] at endPos
  obtain rfl : last = bytes.length := by omega
  have total : (([head] ++ middle) ++ [token]).length = 1001 := by
    rw [List.length_append, count]
    rfl
  rw [count] at ready
  rw [total] at finalState
  exact ⟨t, [head] ++ middle, token, cursor, u, rfl, count, offset, inside, rest,
    start.trans run, ready, items, finish, finalState, allItems⟩

end BtcLean.Impl.ISA.RV64.Execute
