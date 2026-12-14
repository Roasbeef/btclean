import BtcLean.Impl.ISA.RV64.ExecuteSecondPush
import BtcLean.Impl.ISA.RV64.ExecutePushItems
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The RV64 Step loop over a sequence of nonempty pushes.

  The next call starts at the cursor reached by the preceding
  checked dispatch. The byte offset sums encoded sizes while the
  stack depth counts items and the opcode index starts at zero.

  Checked claims:
  * A selected prefix of up to 1,001 total pushes stops before the
    next depth check with the remaining script intact.
  * Every remaining push returns to Step with all earlier items intact.
  * The last push reaches the stack-limit check at the exact end
    of the script with zero charged operations.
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

/-- A successful independent read fits in the bytes after the cursor. -/
theorem pushFits (inside : pos < bytes.length)
    (read : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    pos + token.byteSize ≤ bytes.length := by
  have h := (Script.Token.read_consumes read).2.2.2
  rw [List.length_cons, List.length_drop] at h
  omega

/-- The bounded push loop keeps any memory invariant established on
the first push and preserved by a checked transition to the next. -/
theorem PushAfter.loopKeeping {more : List Script.Token}
    (done : PushAfter live m old vm main ra g data index bytes pos n
      prior.length (prior.length - 1) 0 t)
    (items : PushItems p live m old main data n prior t.mem)
    (offset : pos = (prior.map Script.Token.byteSize).sum)
    (fits : pos ≤ bytes.length) (positive : 0 < prior.length)
    (seq : Spend.PushSequence (bytes.drop pos) (tokens ++ more))
    (count : prior.length + tokens.length ≤ 1001)
    (keep : Memory → Prop) (start : keep t.mem)
    (advance : ∀ {u : State} {atByte depth : Nat} {item : Script.Token} {tail : List UInt8},
      PushAfter live m old vm main ra g data index bytes atByte n depth (depth - 1) 0 u →
      keep u.mem → depth ≤ 1000 → ∀ (inside : atByte < bytes.length),
      Spend.Parses (bytes.drop atByte) →
      Script.Token.read bytes[atByte] (bytes.drop (atByte + 1)) = some (item, tail) →
      1 ≤ item.opcode.toNat → item.opcode.toNat ≤ 78 → item.data.length ≤ 520 →
      tail = bytes.drop (atByte + item.byteSize) ∧
      CheckedArrives p u (fun v =>
        PushAfter live m old vm main ra g data index bytes (atByte + item.byteSize) n
          (depth + 1) (depth - 1 + 1) 0 v ∧
        PushItem p live m old main data depth atByte n item v.mem ∧
        PriorSlots main depth u.mem v.mem ∧ PushControl vm u.mem v.mem ∧ keep v.mem)) :
    CheckedArrives p t (fun w =>
      ∃ atByte, atByte = ((prior ++ tokens).map Script.Token.byteSize).sum ∧
      atByte ≤ bytes.length ∧ Spend.PushSequence (bytes.drop atByte) more ∧
      PushAfter live m old vm main ra g data index bytes atByte n
        (prior ++ tokens).length ((prior ++ tokens).length - 1) 0 w ∧
      PushItems p live m old main data n (prior ++ tokens) w.mem ∧
      PushControl vm t.mem w.mem ∧ keep w.mem) := by
  induction tokens generalizing prior pos t with
  | nil =>
    rw [List.append_nil]
    exact ⟨t, .refl, pos, offset, fits, seq, done, items, ⟨rfl, rfl, rfl⟩, start⟩
  | cons token tokens ih =>
    have inside : pos < bytes.length := by
      by_contra! ge
      cases seq.nil_iff.mp (List.drop_eq_nil_of_le ge)
    have whole := seq.parses
    rw [List.drop_eq_getElem_cons inside] at seq
    obtain ⟨_, rest, _, eq, read, nz, bounded, next⟩ := seq.read
    cases eq
    obtain ⟨lo, hi⟩ := Spend.pushBounds read nz
    rw [List.length_cons] at count
    obtain ⟨remaining, w, run, after, item, earlier, control, retained⟩ :=
      advance done start (by omega) inside whole read lo hi bounded
    have prefixItems := items.keep earlier after.kept
    have pushed := prefixItems.append (token := token) (by rw [← offset]; exact item)
    have length : (prior ++ [token]).length = prior.length + 1 := by simp
    have ordinal : (prior ++ [token]).length - 1 = prior.length - 1 + 1 := by omega
    rw [remaining] at next
    obtain ⟨last, steps, cursor, sum, within, tailSeq, finished, allItems, ctrl, finalKeep⟩ :=
      ih (prior := prior ++ [token]) (pos := pos + token.byteSize) (t := w)
      (by rw [ordinal, length]; exact after) pushed
      (by simp [offset]) (pushFits inside read) (by omega) next (by omega) retained
    rw [List.append_assoc, List.singleton_append] at sum finished allItems
    exact ⟨last, run.trans steps, cursor, sum, within, tailSeq, finished, allItems,
      control.trans ctrl, finalKeep⟩

/-- The engine executes a prefix ending at depth at most 1,001.
It reaches the depth check with the exact remaining suffix, every
item in order and the original control fields intact. -/
theorem PushAfter.loopUntil {more : List Script.Token}
    (done : PushAfter live m old vm main ra (r 27) data index bytes pos capacity.toNat
      prior.length (prior.length - 1) 0 t)
    (items : PushItems p live m old main data capacity.toNat prior t.mem)
    (valid : index = 0 ∨ index = 1)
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
    (size : bytes.length ≤ 10000)
    (offset : pos = (prior.map Script.Token.byteSize).sum)
    (fits : pos ≤ bytes.length) (positive : 0 < prior.length)
    (seq : Spend.PushSequence (bytes.drop pos) (tokens ++ more))
    (count : prior.length + tokens.length ≤ 1001) :
    CheckedArrives p t (fun w =>
      ∃ atByte, atByte = ((prior ++ tokens).map Script.Token.byteSize).sum ∧
      atByte ≤ bytes.length ∧ Spend.PushSequence (bytes.drop atByte) more ∧
      PushAfter live m old vm main ra (r 27) data index bytes atByte capacity.toNat
        (prior ++ tokens).length ((prior ++ tokens).length - 1) 0 w ∧
      PushItems p live m old main data capacity.toNat (prior ++ tokens) w.mem ∧
      PushControl vm t.mem w.mem) := by
  have h := pushStackOfReturn success env ctx free clear frame array
  obtain ⟨w, path, atByte, sum, within, tailSeq, after, allItems, ctrl, _⟩ :=
    done.loopKeeping items offset fits positive seq count (fun _ => True) trivial (by
      intro u atByte depth item tail found _ enough inside whole read lo hi bounded
      obtain ⟨v, path, ready, prev, first⟩ := found.resumeControl ctx env images image
        (returnedFrame success).engine clear h.away size inside enough
      obtain ⟨remaining, _, w, run, after, slot, earlier, second⟩ :=
        ready.pushControl valid success env images image ctx code dispatch table clear free
          frame array (by omega) size inside whole read lo hi bounded
      exact ⟨remaining, w, path.trans run, after, slot,
        fun i hi off fits => (earlier i hi off fits).trans (prev i hi off fits),
        first.trans second, trivial⟩)
  exact ⟨w, path, atByte, sum, within, tailSeq, after, allItems, ctrl⟩

/-- After a nonempty prefix, the remaining pushes on the selected
script run to the final Step stack check. Every payload is present
in order and the original engine control fields are intact. -/
theorem PushAfter.loopControl
    (done : PushAfter live m old vm main ra (r 27) data index bytes pos capacity.toNat
      prior.length (prior.length - 1) 0 t)
    (items : PushItems p live m old main data capacity.toNat prior t.mem)
    (valid : index = 0 ∨ index = 1)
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
    (size : bytes.length ≤ 10000)
    (offset : pos = (prior.map Script.Token.byteSize).sum)
    (fits : pos ≤ bytes.length) (positive : 0 < prior.length)
    (seq : Spend.PushSequence (bytes.drop pos) tokens)
    (count : prior.length + tokens.length ≤ 1000) :
    CheckedArrives p t (fun w =>
      PushAfter live m old vm main ra (r 27) data index bytes bytes.length capacity.toNat
        (prior ++ tokens).length ((prior ++ tokens).length - 1) 0 w ∧
      PushItems p live m old main data capacity.toNat (prior ++ tokens) w.mem ∧
      PushControl vm t.mem w.mem) := by
  obtain ⟨w, run, cursor, _, within, suffix, after, allItems, ctrl⟩ :=
    done.loopUntil (tokens := tokens) (more := []) items valid success env images image ctx code
      dispatch table clear free frame array size offset fits positive
      (by simpa using seq) (by omega)
  have endPos := congrArg List.length (suffix.nil_iff.mpr rfl)
  rw [List.length_drop, List.length_nil] at endPos
  obtain rfl : cursor = bytes.length := by omega
  exact ⟨w, run, after, allItems, ctrl⟩

/-- After a nonempty prefix, the remaining pushes on the selected
script run to the final Step stack check. Every payload is present
in order and the opcode count stays at zero. -/
theorem PushAfter.loop
    (done : PushAfter live m old vm main ra (r 27) data index bytes pos capacity.toNat
      prior.length (prior.length - 1) 0 t)
    (items : PushItems p live m old main data capacity.toNat prior t.mem)
    (valid : index = 0 ∨ index = 1)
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
    (size : bytes.length ≤ 10000)
    (offset : pos = (prior.map Script.Token.byteSize).sum)
    (fits : pos ≤ bytes.length) (positive : 0 < prior.length)
    (seq : Spend.PushSequence (bytes.drop pos) tokens)
    (count : prior.length + tokens.length ≤ 1000) :
    CheckedArrives p t (fun w =>
      PushAfter live m old vm main ra (r 27) data index bytes bytes.length capacity.toNat
        (prior ++ tokens).length ((prior ++ tokens).length - 1) 0 w ∧
      PushItems p live m old main data capacity.toNat (prior ++ tokens) w.mem) := by
  obtain ⟨w, path, result, stack, _⟩ :=
    done.loopControl items valid success env images image ctx code dispatch table clear free
      frame array size offset fits positive seq count
  exact ⟨w, path, result, stack⟩

end BtcLean.Impl.ISA.RV64.Execute
