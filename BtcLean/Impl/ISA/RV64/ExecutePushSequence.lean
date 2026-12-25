import BtcLean.Impl.ISA.RV64.ExecutePushLoop
import BtcLean.Impl.ISA.Spend.InitialPushSequence

/-!
  # RV64 Execute through all pushes on the selected script.

  The constructor chooses the unlocking script when it is nonempty
  and the locking script otherwise. The first Step starts on the
  returned engine. Each later Step starts at the checked loop call.

  Checked claims:
  * An OP_0 signature still leaves the final nonempty key in its slot.
  * A first push and a sequence of data pushes on the same bytes
    determine the exact remaining reads and the entire stack.
  * On either selected script of at most 10,000 bytes, a nonempty
    sequence of at most 1,000 pushes reaches Step +214 after the
    last dispatch. All stack slots retain the original payloads.
  * The last payload determines the independent Boolean result.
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

/-- The last item in either unlocking form is a nonempty bounded
payload at its exact offset in the original script. -/
theorem PushItems.lastInitial (items : PushItems p live m old main data n tokens heap)
    (seq : Spend.InitialPushSequence bytes tokens) (nonempty : 0 < bytes.length) :
    ∃ token, tokens.getLast? = some token ∧ 0 < token.data.length ∧ token.data.length ≤ 520 ∧
      Spend.pushTruth tokens = Script.castToBool token.data ∧
      PushItem p live m old main data (tokens.length - 1) (bytes.length - token.byteSize)
        n token heap := by
  have ne := mt seq.nil_iff.mpr (List.ne_nil_of_length_pos nonempty)
  obtain ⟨prior, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize tokens.getLast ne = token at eq
  subst tokens
  obtain ⟨pos, bound⟩ := seq.lastBounds (key := token) (by simp)
  have sum := seq.parses
  rw [Spend.Parses, seq.readAll, List.map_append, List.sum_append] at sum
  refine ⟨token, by simp, pos, bound, by simp [Spend.pushTruth], ?_⟩
  simpa [← sum] using items.top

/-- At the last slot the nonempty payload has the exact original
script offset and its Boolean value is the independent push verdict. -/
theorem PushItems.last (items : PushItems p live m old main data n tokens heap)
    (seq : Spend.PushSequence bytes tokens) (nonempty : 0 < bytes.length) :
    ∃ token, tokens.getLast? = some token ∧ 0 < token.data.length ∧ token.data.length ≤ 520 ∧
      Spend.pushTruth tokens = Script.castToBool token.data ∧
      PushItem p live m old main data (tokens.length - 1) (bytes.length - token.byteSize)
        n token heap := by
  exact PushItems.lastInitial items (.inl seq) nonempty

/-- The checked first read and the independent sequence agree on
the suffix. Running it leaves every item on the stack at the final
stack-limit check and preserves the constructor's control fields. -/
theorem FirstPush.sequenceControl
    (req : FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s t)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (size : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes (token :: tokens))
    (count : tokens.length + 1 ≤ 1000) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes
        bytes.length capacity.toNat (tokens.length + 1) tokens.length 0 w ∧
      PushItems p live m old main data capacity.toNat (token :: tokens) w.mem ∧
      PushControl vm s.mem w.mem) := by
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun empty =>
    absurd (seq.nil_iff.mp empty) (by simp)
  have full : Spend.PushSequence (bytes[0] :: bytes.drop 1) (token :: tokens) := by
    rw [← List.drop_eq_getElem_cons nonempty, List.drop_zero]
    exact seq
  obtain ⟨_, tail, _, eq, parsed, _, _, more⟩ := full.read
  cases eq
  have same : rest = tail := by
    obtain ⟨_, _, _, path, _⟩ := req
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
    have suffix := post.2.1.2.1
    rw [post.1, Nat.zero_add] at suffix
    have tailEq := (Script.Token.read_consumes parsed).2.2.1
    rw [← List.drop_eq_getElem_cons nonempty, List.drop_zero] at tailEq
    exact suffix.trans tailEq.symm
  subst tail
  obtain ⟨suffix, _, u, start, done, slot, first⟩ :=
    req.afterControl success env image ctx clear free frame array nonempty parsed
  rw [suffix] at more
  obtain ⟨w, run, result, allItems, next⟩ :=
    done.loopControl slot.singleton (.first (by split <;> simp)) (.of success) env images image ctx
    code dispatch
      table clear free frame array size (by simp) (by simpa using pushFits nonempty parsed)
      (by simp) more (by simp; omega)
  exact ⟨w, start.trans run, by simpa using result, allItems, first.trans next⟩

/-- The checked first read and the independent sequence agree on
the suffix. Running it leaves every item on the stack at the final
stack-limit check, with the cursor exactly at the end. -/
theorem FirstPush.sequence
    (req : FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s t)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (size : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes (token :: tokens))
    (count : tokens.length + 1 ≤ 1000) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes
        bytes.length capacity.toNat (tokens.length + 1) tokens.length 0 w ∧
      PushItems p live m old main data capacity.toNat (token :: tokens) w.mem) := by
  obtain ⟨w, run, state, items, _⟩ :=
    req.sequenceControl success env images image ctx code dispatch table clear free frame array
      size seq count
  exact ⟨w, run, state, items⟩

/-- Execute on the returned engine checks every push of the
selected nonempty script through the last linked dispatcher
return. The final stack depth and opcode index count tokens,
and the script control fields remain unchanged. -/
theorem executePushSequenceControl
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
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes
        bytes.length capacity.toNat tokens.length (tokens.length - 1) 0 w ∧
      PushItems p live m old main data capacity.toNat tokens w.mem ∧
      PushControl vm s.mem w.mem) := by
  have full : Spend.PushSequence (bytes[0] :: bytes.drop 1) tokens := by
    rw [← List.drop_eq_getElem_cons nonempty, List.drop_zero]
    exact seq
  obtain ⟨_, _, _, rfl, parsed, pos, limit, _⟩ := full.read
  obtain ⟨lo, hi⟩ := Spend.pushBounds parsed pos
  obtain ⟨_, _, _, req⟩ := firstPush ret env images image ctx code dispatch table stack free apart
    frame array ptr size space nonempty bound parsed lo hi limit ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  simpa using req.sequenceControl success env images image ctx code dispatch table clear free frame
    array bound seq count
/-- Execute on the returned engine checks every push of the
selected nonempty script through the last linked dispatcher
return. The final stack depth and opcode index count tokens,
the cursor counts bytes and no operation has been charged. -/
theorem executePushSequence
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
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes
        bytes.length capacity.toNat tokens.length (tokens.length - 1) 0 w ∧
      PushItems p live m old main data capacity.toNat tokens w.mem) := by
  obtain ⟨w, run, state, items, _⟩ :=
    executePushSequenceControl ret env images image ctx code dispatch table stack free apart frame
      array ptr size space nonempty bound seq count ra
  exact ⟨w, run, state, items⟩

end BtcLean.Impl.ISA.RV64.Execute
