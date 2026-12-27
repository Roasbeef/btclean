import BtcLean.Impl.ISA.RV64.CoreEvalBinaryCode
import BtcLean.Impl.ISA.RV64.CoreEvalBinaryEndCode
import BtcLean.Impl.ISA.RV64.CoreEvalBinaryTable
import BtcLean.Impl.ISA.RV64.CoreEvalHelperPop
import BtcLean.Impl.ISA.RV64.CoreEvalUnary

/-!
  # The binary arithmetic opcodes on RV64

  Checked claims:
  * `binaryRuns`: OP_ADD, OP_SUB, OP_BOOLAND, OP_BOOLOR, the comparisons,
    OP_MIN and OP_MAX have the result of the reference. They fail with the
    status 17 if an operand is missing.
  * `numEqualVerifyRuns`: OP_NUMEQUALVERIFY also has the result of the
    reference. It fails with the status 14 on different numbers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (Context ExecState Opcode ScriptNum.read ScriptNum.encode)
open BtcLean.Script.Interpreter (binary readNumber boolNumber)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap op : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop} {a b : Int}

/-- The bytes of the binary arithmetic opcodes. -/
def binaryBytes : List UInt8 :=
  [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4]

/-- They share one handler. -/
theorem binaryPlaces {op : UInt8} (is : op ∈ binaryBytes) :
    handlerPlace op.toNat = 1460 ∧ op.toNat ∈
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

/-- The registers with the factor of the element count and the result. -/
private abbrev factorAnd (x : Word) : List (Nat × Word) := [(20, third), (25, x)]

/-- Calls keep them. -/
private theorem factor_held {x : Word} : ∀ v ∈ factorAnd x, v.1 ∈ CoreSha.saved := by
  simp [CoreSha.saved]

/-- The second half of the handler: both operands are removed, and the result
is pushed. -/
private theorem binaryFinish {front : List StackRow} {lower upper : StackRow} {value : Int}
    (numeric : Numeric p H S base) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + growth front.length cap + 4) u.mem n old room last out cap
      (front ++ [lower] ++ [upper]) [])
    (site : EvalSite E (evalEntry + 6792) u)
    (regs : Regs (factorAnd (BitVec.ofInt 64 value)) u.regs)
    (code : readLE u.mem (E.sp + 204#64) 4 = word op) (few : front.length ≤ 3999998)
    (small : value.natAbs < 2 ^ 32)
    (next : ∀ w out' cap' row, EvalSite E (evalEntry + 6906) w → w.regs 20 = third →
      row.bytes = ScriptNum.encode value → readLE w.mem (E.sp + 204#64) 4 = word op →
      Stage H S base start E mine k w.mem n old room last out' cap' (front ++ [row]) [] →
      Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec := span_part fixed.ses.write fixed.inside fixed.ses.gap
  -- the push
  have push : ∀ x : State, x.pc = evalEntry + 6868 → EvalHold E x.regs →
      Regs (factorAnd (BitVec.ofInt 64 value)) x.regs →
      readLE x.mem (E.sp + 204#64) 4 = word op →
      Stage H S base start E mine (k + growth front.length cap + 4) x.mem n old room last out cap
        front [] →
      Served p lib post x := by
    rintro ⟨pc, q, m⟩ pcX hold regs code stage
    dsimp only at *
    subst pcX
    obtain ⟨y, path, g, call, to_, from_, push⟩ := binaryStore
      (fixed.linked.work fixed.ses stage.work) room' hold
      (regs (25, BitVec.ofInt 64 value) (by simp)) (regs (20, third) (by simp))
    have mem := call.mem
    exact .code path ((mem.symm ▸ stage).pushNumber numeric fixed
      (by decide) (by decide) (by decide) call (by decide) to_ from_ small (by omega) push
      fun w out' cap' row pc fin same kept stage => next w out' cap' row ⟨pc, fin.1⟩ fin.2 same
        ((kept (204#64, 4) (by decide) (by decide)).trans (mem.symm ▸ code)) stage)
  -- the lower operand is removed
  have lowerPop : ∀ x : State, x.pc = evalEntry + 6834 → EvalHold E x.regs →
      Regs (factorAnd (BitVec.ofInt 64 value)) x.regs → x.regs 13 = out →
      x.regs 15 = nextPlace out (front ++ [lower]) →
      readLE x.mem (E.sp + 204#64) 4 = word op →
      Stage H S base start E mine (k + growth front.length cap + 4) x.mem n old room last out cap
        (front ++ [lower]) [] →
      Served p lib post x := by
    rintro ⟨pc, q, m⟩ pcX hold regs r13 r15 code stage
    dsimp only at *
    subst pcX
    obtain ⟨header, ended, fewer, source, -, -⟩ := stage.top fixed
    refine stage.cutTop (back := evalEntry + 6868) fixed hold regs (by decide) factor_held
      (binaryPopLower (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 writeVec
        fixed.vecEven r13 (r15.trans (stage.stack.last.symm.trans ended)) rfl fewer source
        (place_even h.even front) (stage.topVec fixed) header.first header.stop)
      (fun t pc hold regs quiet stage => push t pc hold regs
        ((quiet.1 _ _ (by decide)).trans code) stage)
      (fun t pc hold regs quiet stage => push t pc hold regs
        ((quiet.1 _ _ (by decide)).trans code) stage)
  -- the upper operand is removed
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨header, ended, fewer, source, -, -⟩ := h.top fixed
  refine h.cutTop (back := evalEntry + 6830) fixed hold regs (by decide) factor_held
    (binaryPop (fixed.linked.work fixed.ses h.work) hold.all.2.2.2.1 readVec writeVec
      fixed.vecEven h.stack.first ended rfl fewer source (place_even h.even _)
      (h.topVec fixed) header.first header.stop)
    (fun t there hold regs quiet stage => lowerPop t there.1 hold regs there.2.1 there.2.2
      ((quiet.1 _ _ (by decide)).trans code) stage) ?_
  rintro ⟨pc, q, m⟩ pcX hold regs quiet stage
  replace code := (quiet.1 204#64 4 (by decide)).trans code
  dsimp only at *
  subst pcX
  obtain ⟨t, path, pc, r13, r15, kept, same⟩ := binaryAgain
    (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 readVec fixed.vecEven
    stage.stack.first stage.stack.last
  refine .code path (lowerPop t pc (hold.keep fun j mem => kept j (List.mem_append_left _ mem))
    (fun v mem => (kept v.1 ?_).trans (regs v mem)) r13 r15 (same ▸ code) (same ▸ stage))
  exact List.mem_append_right _ (List.mem_map_of_mem mem)

/-- The handler up to the count after the push. -/
private theorem binaryPushed {encode : Point → Vector UInt8 64}
    {pair : Nat → Nat → Vector UInt8 64} {front : List StackRow} {lower upper : StackRow}
    (is : op ∈ [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4])
    (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + (5 + wide (front ++ [lower] ++ [upper]).length)) u.mem n
      old room last out cap (front ++ [lower] ++ [upper]) [])
    (site : EvalSite E (evalEntry + 1460) u)
    (code : readLE u.mem (E.sp + 204#64) 4 = word op) (few : front.length ≤ 3999998)
    (readA : ScriptNum.read false 4 lower.bytes = some a)
    (readB : ScriptNum.read false 4 upper.bytes = some b)
    (smallA : a.natAbs < 2 ^ 31) (smallB : b.natAbs < 2 ^ 31)
    (next : ∀ w out' cap' row, EvalSite E (evalEntry + 6906) w → w.regs 20 = third →
      row.bytes = ScriptNum.encode (binaryValue op a b) →
      readLE w.mem (E.sp + 204#64) 4 = word op →
      Stage H S base start E mine k w.mem n old room last out' cap' (front ++ [row]) [] →
      Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have size : (front ++ [lower] ++ [upper]).length = front.length + 2 := by simp
  -- the lower operand is read
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, ratio, same⟩ := binaryEnter
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first (size ▸ h.stack.last) (by omega) (h.cells (104#64, 8, 0)
      (by simp [EvalCall.cells])) (fixed.third.now h.work) fixed.third.read
  rw [← same] at h code
  refine .code path (h.numberCall (vals := [(20, third)]) services.helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := front.length) (limit := 4) (v := a)
    (by simp) from_ minimal largest (by decide) (hold.keep kept) (by simpa [Regs] using ratio)
    (by decide) (by simpa using readA) fun w pc hold regs slotA quiet h => ?_)
  replace code := (quiet 204#64 4 (by decide) (by decide)).trans code
  clear quiet to_ from_ minimal largest link path ratio
  -- the upper operand is read
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  have ratio : r 20 = third := regs (20, third) (by simp)
  obtain ⟨-, ended, fewer, -, -, -⟩ := h.top fixed
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, same⟩ := binaryNext
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first ended rfl fewer (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← same] at h code slotA
  refine .code path (h.numberCall (vals := [(20, third)]) services.helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := (front ++ [lower]).length)
    (limit := 4) (v := b) (by simp) from_ minimal largest (by decide)
    (hold.keep fun j mem => kept j (List.mem_append_left _ mem))
    (by simpa [Regs] using (kept 20 (by decide)).trans ratio)
    (by decide) (by simpa using readB) fun w pc hold regs slotB quiet h => ?_)
  replace code := (quiet 204#64 4 (by decide) (by decide)).trans code
  replace slotA := (quiet 248#64 8 (by decide) (by decide)).trans slotA
  clear quiet to_ from_ minimal largest link path ratio
  -- the operation
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, kept, value, same⟩ := binaryCompute (fixed.linked.work fixed.ses h.work)
    room' services.numeric h.work hold.all.1 code slotA slotB smallA smallB is
  rw [← same] at h code
  refine .code path (binaryFinish services.numeric fixed
    (h.less (by
      have := growth_share (m := front.length) (n := (front ++ [lower] ++ [upper]).length) cap
        (by simp; omega)
      unfold wide
      omega)) ⟨pcT, hold.keep fun j mem => kept j (List.mem_cons_of_mem _ mem)⟩ ?_ code few
    (binaryValue_small _ smallA smallB) next)
  exact List.forall_mem_cons.mpr ⟨(kept 20 (by decide)).trans (regs (20, third) (by simp)),
    List.forall_mem_singleton.mpr value⟩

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
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (at_ : AtStack H S base start E mine (k + (5 + wide rows.length)) op old room data out cap rows
      s u)
    (numbers : binary (binaryValue op.toNat) s ≠ .error .invalidNumber)
    (short : binary (binaryValue op.toNat) s = .error .invalidStackOperation →
      Failing p H lib post S base start E mine k 17)
    (next : ∀ a b front, front.length ≤ 3999998 → binary (binaryValue op.toNat) s =
        .ok { s with stack := ScriptNum.encode (binaryValue op.toNat a b) :: stackItems front } →
      ∀ w out' cap' row, EvalSite E (evalEntry + 6906) w → w.regs 20 = third →
        row.bytes = ScriptNum.encode (binaryValue op.toNat a b) →
        readLE w.mem (E.sp + 204#64) 4 = word op.toNat →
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
  · obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, failed⟩ := binaryShort (fixed.linked.work fixed.ses h.work)
      (fixed.frame.room fixed.ses) hold.all.1 hold.all.2.2.2.1
      (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven h.stack.first
      h.stack.last one hold.all.2.2.2.2.2.1
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
      (fixed.third.now h.work) fixed.third.read
    have done : Failing p H lib post S base start E mine k 17 := by
      refine short ?_
      rw [← at_.items]
      match rows, one with
      | [], _ => rfl
      | [_], _ => rfl
    exact .code path (Failing.next (j := _) done fixed h hold failed (by decide))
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
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  rw [binaryMeaning is other] at done numbers
  refine binaryRun is around at_ numbers (fun bad => by rw [bad] at done; exact done)
    fun a b front few eq w out' cap' row site ratio same code h => ?_
  rw [eq] at done
  replace done : Checking p H lib post S base start E mine k s.opCount
      (ScriptNum.encode (binaryValue op.toNat a b) :: stackItems front) := done
  have size : (front ++ [row]).length = front.length + 1 := by simp
  obtain ⟨pc, r, m⟩ := w
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  refine Checking.done h hold (binaryCount (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold.all.1 hold.all.2.2.2.1
    (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven h.stack.first
    h.stack.last (by omega) ratio code op.toNat_lt (fun eq => other (UInt8.toNat_inj.mp eq))
    (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells]))) ?_
  rw [stackItems_snoc, same]
  exact done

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
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have meaning : Script.Interpreter.execute c data next (Opcode.ofByte 0x9d) s =
      (binary (binaryValue (0x9d : UInt8).toNat) s).bind
        (Script.Interpreter.verifyTop .numEqualVerify) := rfl
  rw [meaning] at done numbers
  refine binaryRun (by decide) around at_ (fun bad => numbers (by rw [bad]; rfl))
    (fun bad => by rw [bad] at done; exact done)
    fun a b front few eq w out' cap' row site ratio same code h => ?_
  rw [eq] at done
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨header, ended, fewer, source, -, -⟩ := h.top fixed
  have can := h.topBytes fixed
  obtain ⟨pc, r, m⟩ := w
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have begin_ := header.first
  have end_ := header.last
  have data_ := header.data
  -- the number is tested
  have value : binaryValue (0x9d : UInt8).toNat a b = boolNumber (a = b) := rfl
  rw [value] at done same
  by_cases equal : a = b
  · have one : row.bytes = [1] := by rw [same, boolNumber, ite_eq_left equal, encodeAnswers.1]
    rw [one] at end_ data_ can
    replace done : Checking p H lib post S base start E mine k s.opCount
        (stackItems front) := by
      rw [boolNumber, ite_eq_left equal, encodeAnswers.1] at done
      exact done
    obtain ⟨t, path, pc, link, to_, kept, sameT⟩ := verifyOne
      (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec
      fixed.vecEven h.stack.first ended rfl fewer source (place_even h.even front) code begin_
      end_ (⟨Nat.mod_one _, (can (by simp)).1⟩) (oneByte data_)
    rw [← sameT] at h
    refine .code path (h.popCallWith (vals := [(20, third)]) fixed pc link (by decide) to_
      (hold.keep fun j mem => kept j (List.mem_cons_of_mem _ mem))
      (by simpa [Regs] using (kept 20 (by decide)).trans ratio) (by decide) (by simp)
      fun w pc hold regs _ h => ?_)
    obtain ⟨pcW, q, m'⟩ := w
    dsimp only at *
    subst pc
    exact Checking.done h hold (verifyBack (fixed.linked.work fixed.ses h.work) room'
      hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven h.stack.first h.stack.last (by omega)
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (regs (20, third) (by simp)))
      done
  · have none : row.bytes = [] := by rw [same, boolNumber, ite_eq_right equal, encodeAnswers.2]
    rw [none] at end_
    replace done : Failing p H lib post S base start E mine k 14 := by
      rw [boolNumber, ite_eq_right equal, encodeAnswers.2] at done
      exact done
    obtain ⟨t, path, failed⟩ := verifyZero (fixed.linked.work fixed.ses h.work) room'
      hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven h.stack.first ended rfl fewer source
      (place_even h.even front) code begin_ (end_.trans (BitVec.add_zero _))
      hold.all.2.2.2.2.2.1 (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := 0) done fixed h hold failed (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
