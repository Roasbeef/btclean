import BtcLean.Impl.ISA.X86.InterpreterBinaryCode
import BtcLean.Impl.ISA.X86.InterpreterBinaryEndCode
import BtcLean.Impl.ISA.X86.InterpreterBinaryTable
import BtcLean.Impl.ISA.X86.InterpreterHelperCall
import BtcLean.Impl.ISA.X86.InterpreterUnary
import BtcLean.Impl.ISA.X86.InterpreterVerify

/-!
  # The binary arithmetic opcodes on x86-64

  Checked claims:
  * `binaryRuns`: OP_ADD, OP_SUB, OP_BOOLAND, OP_BOOLOR, the comparisons,
    OP_MIN and OP_MAX have the result of the reference. They fail with the
    status 17 if an operand is missing.
  * `numEqualVerifyRuns`: OP_NUMEQUALVERIFY also has the result of the
    reference. It fails with the status 14 on different numbers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode ScriptNum.read ScriptNum.encode)
open BtcLean.Script.Interpreter (binary readNumber boolNumber)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap op : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop} {a b : Int}

/-- The bytes of the binary arithmetic opcodes. -/
def binaryBytes : List UInt8 :=
  [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4]

/-- They share one handler. -/
theorem binaryPlaces {op : UInt8} (is : op ∈ binaryBytes) :
    handlerPlace op.toNat = 2304 ∧ op.toNat ∈
      [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4] := by
  revert is
  revert op
  decide

/-- A result has at most 32 bits. -/
theorem binaryValue_small (op : Nat) (smallA : a.natAbs < 2 ^ 31) (smallB : b.natAbs < 2 ^ 31) :
    (binaryValue op a b).natAbs < 2 ^ 32 := by
  have bit (q : Prop) [Decidable q] : (boolNumber q).natAbs < 2 ^ 32 := by
    unfold boolNumber
    split <;> decide
  have either {c : Prop} [Decidable c] {x y : Int} (hx : x.natAbs < 2 ^ 32)
      (hy : y.natAbs < 2 ^ 32) : (if c then x else y).natAbs < 2 ^ 32 := by
    split
    · exact hx
    · exact hy
  exact either (by omega) (either (by omega) (either (bit _) (either (bit _) (either (bit _)
    (either (bit _) (either (bit _) (either (bit _) (either (bit _) (either (bit _)
      (either (by omega) (by omega)))))))))))

/-- A slot keeps its value while another slot of the frame changes. -/
private theorem slot_kept {o z : Word × Nat} {m heap : Memory}
    (keep : Changes (StackBlock.spots E.sp [z]) m heap) (far : SlotsApart z o) :
    readLE heap (E.sp + o.1) o.2 = readLE m (E.sp + o.1) o.2 :=
  keep.read (Clear.apart (r := (E.sp + o.1, o.2)) (List.forall_mem_singleton.mpr far.spots))

/-- The handler up to the count after the push. -/
private theorem binaryPushed {encode : Point → Vector UInt8 64}
    {pair : Nat → Nat → Vector UInt8 64} {front : List StackRow} {lower upper : StackRow}
    (is : op ∈ [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4])
    (services : Services p H lib S base encode pair) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + (5 + wide (front ++ [lower] ++ [upper]).length)) u.mem n
      old room last out cap (front ++ [lower] ++ [upper]) [])
    (site : EvalSite fs E (evalEntry + 2304) u)
    (code : readLE u.mem (E.sp + 180#64) 4 = word op) (few : front.length ≤ 3999998)
    (readA : ScriptNum.read false 4 lower.bytes = some a)
    (readB : ScriptNum.read false 4 upper.bytes = some b)
    (smallA : a.natAbs < 2 ^ 31) (smallB : b.natAbs < 2 ^ 31)
    (next : ∀ w out' cap' row, EvalSite fs E (evalEntry + 12221) w →
      row.bytes = ScriptNum.encode (binaryValue op a b) →
      readLE w.mem (E.sp + 180#64) 4 = word op →
      Stage H S base start E mine k w.mem n old room last out' cap' (front ++ [row]) [] →
      Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have vecCell {j : Nat} {heap : Memory} {rows' : List StackRow}
      (stage : Stage H S base start E mine j heap n old room last out cap rows' []) :
      readLE heap (E.sp + 160#64) 8 = E.vec :=
    stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have size : (front ++ [lower] ++ [upper]).length = front.length + 2 := by simp
  -- the lower operand is read
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g3, g5, g12⟩ := binaryEnter
    (f := f) (fs := fsV) (fixed.linked.work fixed.ses h.work) room' top frame (vecCell h) readVec
    h.stack.first (size ▸ h.stack.last) (by omega)
    (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  replace code := (slot_kept (o := (180#64, 4)) keep (by decide)).trans code
  replace code := (slot_kept (o := (180#64, 4)) (link_changes call) (by decide)).trans code
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (h.numberCall services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 224#64) (i := front.length) (limit := 4) (v := a) (by decide) (by decide)
    to_ (by simp) from_ two one (by decide) (by simpa using readA) fun w site slotA quiet h => ?_)
  replace code := (quiet 180#64 4 (by decide) (by decide)).trans code
  clear quiet call keep path to_ from_ two one top frame df
  -- the upper operand is read
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans (g12.trans script)
  replace g3 := regs.1.trans g3
  replace g5 := regs.2.1.trans g5
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g5', g12⟩ := binaryNext
    (f := f) (fs := fsW) (count := front.length + 1) (fixed.linked.work fixed.ses h.work) room'
    top g5 g3 (vecCell h) readVec h.stack.first (size ▸ h.stack.last) (by omega)
  replace code := (slot_kept (o := (180#64, 4)) keep (by decide)).trans code
  replace code := (slot_kept (o := (180#64, 4)) (link_changes call) (by decide)).trans code
  replace slotA := (slot_kept (o := (224#64, 8)) keep (by decide)).trans slotA
  replace slotA := (slot_kept (o := (224#64, 8)) (link_changes call) (by decide)).trans slotA
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (h.numberCall services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 232#64) (i := front.length + 1) (limit := 4) (v := b) (by decide)
    (by decide) to_ (by simp) from_ two one (by decide) (by simpa using readB)
    fun w site slotB quiet h => ?_)
  replace code := (quiet 180#64 4 (by decide) (by decide)).trans code
  replace slotA := (quiet 224#64 8 (by decide) (by decide)).trans slotA
  clear quiet call keep path to_ from_ two one top df
  -- the operation
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans (g12.trans script)
  replace g5 := regs.2.1.trans g5'
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, value, same⟩ := binaryCompute (f := f)
    (fs := fsW) (fixed.linked.work fixed.ses h.work) room' services.numeric
    (services.numeric.work fixed.ses h.work).2.2 top g5 code slotA slotB smallA smallB is
  replace df := path.direction.trans df
  replace script := scriptT.trans script
  refine .code path ?_
  clear regs path
  -- both removals
  obtain ⟨header, last_, fewer, source, -, -⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsT⟩ := t
  dsimp only at *
  subst pcT tlsT same
  refine h.removed fixed df (binaryPop (f := f) (fs := fsT) (fixed.linked.work fixed.ses h.work)
    room' topT frameT (vecCell h) readVec writeVec h.stack.first last_ rfl fewer source
    (h.topVec fixed) header.first header.stop) fun x dfX there quiet h => ?_
  obtain ⟨⟨pcX, tlsX, topX, frameX, scriptX⟩, valueX, r0, r1⟩ := there
  replace code := (quiet 180#64 4 (by decide)).trans code
  replace script := scriptX.trans script
  replace value := valueX.trans value
  clear quiet topT frameT scriptX valueX last_ fewer source
  obtain ⟨header, -, fewer, source, -, -⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsT⟩ := x
  dsimp only at *
  subst pcX tlsX
  refine h.removed fixed dfX (binaryPopLower (f := f) (fs := fsT)
    (fixed.linked.work fixed.ses h.work) room' topX frameX (vecCell h) writeVec r1
    (r0.trans ?_) rfl fewer source (h.topVec fixed) header.first header.stop)
    fun x dfY there quiet h => ?_
  · rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * front.length) 24).symm
  obtain ⟨⟨pcX, tlsX, topX, frameX, scriptX⟩, valueX⟩ := there
  replace code := (quiet 180#64 4 (by decide)).trans code
  replace script := scriptX.trans script
  replace value := valueX.trans value
  -- the push
  obtain ⟨pc, r, f, m, fsT⟩ := x
  dsimp only at *
  subst pcX tlsX
  obtain ⟨-, y, path, g', call, to', from', push⟩ := binaryStore (f := f) (fs := fsT)
    (fixed.linked.work fixed.ses h.work) room' topX frameX script
  exact .code path ((h.readyNumber (by simp; omega)).pushNumber services.numeric fixed (by decide)
    (by decide) call (path.direction.trans dfY) (by decide) to' (from'.trans value)
    (binaryValue_small _ smallA smallB) (by omega) push
    fun w out' cap' row site same kept stage => next w out' cap' row site same
      ((kept (180#64, 4) (by decide) (by decide)).trans code) stage)

/-- The meaning of the opcodes except NUMEQUALVERIFY. -/
theorem binaryMeaning {op : UInt8} (is : op ∈ binaryBytes) (other : op ≠ 0x9d)
    (c : Context) (data : List UInt8) (next : Nat) (s : ExecState) :
    Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      binary (binaryValue op.toNat) s := by
  simp only [binaryBytes, List.mem_cons, List.not_mem_nil, or_false] at is
  rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inl => exact absurd rfl other
  case inr.inr.inr.inr.inl =>
    change (binary (fun a b => boolNumber (a = b)) s).bind (fun s => .ok s) =
      binary (fun a b => boolNumber (a = b)) s
    cases binary (fun a b => boolNumber (a = b)) s <;> rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    exact congrArg (binary · s) (funext₂ fun a b => (by split <;> omega :
      (if a < b then a else b) = min a b))
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    exact congrArg (binary · s) (funext₂ fun a b => (by split <;> omega :
      (if a > b then a else b) = max a b))
  all_goals rfl

/-- The common part of the binary opcodes: a missing operand, both operands
and the push. -/
private theorem binaryRun {op : UInt8} (is : op ∈ binaryBytes) {table tx cache : Word}
    {ctx : Script.CheckContext} {c : Context} {encode : Point → Vector UInt8 64}
    {pair : Nat → Nat → Vector UInt8 64} {data : List UInt8} {s : ExecState}
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (at_ : AtStack H S base start fs E mine (k + (5 + wide rows.length)) op old room data out cap
      rows s u)
    (numbers : binary (binaryValue op.toNat) s ≠ .error .invalidNumber)
    (short : binary (binaryValue op.toNat) s = .error .invalidStackOperation →
      Failing p H lib post S base start fs E mine k 17)
    (next : ∀ a b front, front.length ≤ 3999998 → binary (binaryValue op.toNat) s =
        .ok { s with stack := ScriptNum.encode (binaryValue op.toNat a b) :: stackItems front } →
      ∀ w out' cap' row, EvalSite fs E (evalEntry + 12221) w →
        row.bytes = ScriptNum.encode (binaryValue op.toNat a b) →
        readLE w.mem (E.sp + 180#64) 4 = word op.toNat →
        Stage H S base start E mine k w.mem s.opCount old room data out' cap' (front ++ [row]) [] →
        Served p lib post w) : Served p lib post u := by
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨place, is'⟩ := binaryPlaces is
  have site := at_.site
  rw [target, place] at site
  have few := at_.few
  have code := at_.opcode
  unfold binary at numbers short next
  rcases two_rows rows with one | ⟨front, lower, upper, rfl⟩
  · have room' := fixed.frame.room fixed.ses (by decide)
    have linked := fixed.linked.work fixed.ses h.work
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, heap, keep, failed⟩ := binaryShort (f := f) (fs := fsV) linked room' top
      frame (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]))
      (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)) h.stack.first h.stack.last
      one (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    have done : Failing p H lib post S base start fsV E mine k 17 := by
      refine short ?_
      rw [← at_.items]
      match rows, one with
      | [], _ => rfl
      | [_], _ => rfl
    exact .code path (Failing.next (j := _) done fixed (h.changes fixed keep (by decide)
      (by decide)) (script ▸ failed) (path.direction.trans df) (by decide))
  have items : s.stack = upper.bytes :: lower.bytes :: stackItems front := by
    rw [← at_.items, stackItems_snoc, stackItems_snoc]
  rw [items] at numbers next
  obtain ⟨a, readA, okA, smallA⟩ := read_operand (bytes := lower.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [okA] at numbers
  obtain ⟨b, readB, okB, smallB⟩ := read_operand (bytes := upper.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [List.length_append, List.length_singleton] at few
  exact binaryPushed is' around.services fixed h site code (by omega) readA readB smallA smallB
    (next a b front (by omega) (by simp only [okA, okB]; rfl))

/-- The arithmetic opcodes with two operands, except NUMEQUALVERIFY. -/
theorem binaryRuns {op : UInt8} (is : op ∈ binaryBytes) (other : op ≠ 0x9d) :
    StackGrows 5 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  rw [binaryMeaning is other] at done numbers
  refine binaryRun is around at_ numbers (fun bad => by rw [bad] at done; exact done)
    fun a b front few eq w out' cap' row site same code h => ?_
  rw [eq] at done
  replace done : Checking p H lib post S base start fs E mine k s.opCount
      (ScriptNum.encode (binaryValue op.toNat a b) :: stackItems front) := done
  have size : (front ++ [row]).length = front.length + 1 := by simp
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, sameT⟩ := binaryCount
    (f := f) (fs := fsW) (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses (by decide)) frame
    (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]))
    (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)) h.stack.first h.stack.last
    (by omega) code op.toNat_lt (fun eq => other (UInt8.toNat_inj.mp eq))
    (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells]))
  exact .code path (done t old room data out' cap' (front ++ [row]) ⟨pcT, topT.trans top, frameT,
    scriptT.trans script, tlsT, path.direction.trans df⟩ r13 r15 r2
    (by rw [stackItems_snoc, same]) (sameT.symm ▸ h))

/-- The two numbers that stand for the truth values. -/
private theorem encodeAnswers : ScriptNum.encode 1 = [1] ∧ ScriptNum.encode 0 = [] := by
  decide +kernel

/-- The only byte of the number one. -/
private theorem oneByte {m : Memory} {x : Word}
    (data : ShaReply.argument m x (word 1) = [1]) : readLE m x 1 = 1 := by
  have first := congrArg (·[0]?) data
  simp only [ShaReply.argument, List.getElem?_ofFn, show 0 < (word 1).toNat by decide, ↓reduceDIte,
    List.getElem?_cons_zero, Option.some.injEq] at first
  have byte : m x = 1#8 := by
    rw [show x + word 0 = x from BitVec.add_zero x] at first
    exact congrArg UInt8.toBitVec first
  simp [readLE, byte]

/-- NUMEQUALVERIFY. -/
theorem numEqualVerifyRuns : StackGrows 5 0x9d := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have meaning : Script.Interpreter.execute c data next (Opcode.ofByte 0x9d) s =
      (binary (binaryValue (0x9d : UInt8).toNat) s).bind
        (Script.Interpreter.verifyTop .numEqualVerify) := rfl
  rw [meaning] at done numbers
  refine binaryRun (by decide) around at_ (fun bad => numbers (by rw [bad]; rfl))
    (fun bad => by rw [bad] at done; exact done)
    fun a b front few eq w out' cap' row site same code h => ?_
  rw [eq] at done
  have size : (front ++ [row]).length = front.length + 1 := by simp
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  -- the index is checked
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, g, call, first, last_, index, g3, g5, g12⟩ := verifyIndex (f := f)
    (fs := fsW) (count := front.length) (fixed.linked.work fixed.ses h.work) room' top frame
    (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec h.stack.first
    (size ▸ h.stack.last) (by omega) code
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (h.rangeCall around.services.helpers fixed call (path.direction.trans df)
    (by decide) first (size.symm ▸ last_) index (by omega) fun w site _ h => ?_)
  clear path call first last_ index top frame df
  have regs := calleeSaved_all.mp site.kept
  replace g3 := regs.1.trans g3
  replace g5 := regs.2.1.trans g5
  replace script := regs.2.2.1.trans (g12.trans script)
  obtain ⟨header, -, -, source, -, -⟩ := h.top fixed
  have can := h.topBytes fixed
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsT⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  have begin_ := header.first
  have end_ := header.last
  have data_ := header.data
  -- the number is tested
  have value : binaryValue (0x9d : UInt8).toNat a b = boolNumber (a = b) := rfl
  rw [value] at done same
  by_cases equal : a = b
  · have one : row.bytes = [1] := by rw [same, boolNumber, ite_eq_left equal, encodeAnswers.1]
    rw [one] at end_ data_ can
    replace done : Checking p H lib post S base start fsT E mine k s.opCount
        (stackItems front) := by
      rw [boolNumber, ite_eq_left equal, encodeAnswers.1] at done
      exact done
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, sameT⟩ := verifyOne (f := f)
      (fs := fsT) (fixed.linked.work fixed.ses h.work) room' top g5 vecAt readVec h.stack.first g3
      source begin_ end_ (can (by simp)).1 (oneByte data_)
    exact .code path (verifyPop fixed (sameT.symm ▸ h) ⟨pcT, topT, frameT, scriptT.trans script,
      tlsT, path.direction.trans df⟩ done)
  · have none : row.bytes = [] := by rw [same, boolNumber, ite_eq_right equal, encodeAnswers.2]
    rw [none] at end_
    replace done : Failing p H lib post S base start fsT E mine k 14 := by
      rw [boolNumber, ite_eq_right equal, encodeAnswers.2] at done
      exact done
    obtain ⟨-, t, path, failed⟩ := verifyZero (f := f) (fs := fsT)
      (fixed.linked.work fixed.ses h.work) room' top g5 vecAt readVec h.stack.first g3 source
      begin_ (end_.trans (BitVec.add_zero _)) (h.cells (152#64, 8, E.err)
        (by simp [EvalCall.cells])) (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := 0) done fixed h (script ▸ failed)
      (path.direction.trans df) (by decide))

end BtcLean.Impl.ISA.X86.Interpreter
