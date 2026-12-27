import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumberCall
import BtcLean.Impl.ISA.RV64.CoreEvalHelperPop
import BtcLean.Impl.ISA.RV64.CoreEvalSigAddCode
import BtcLean.Impl.ISA.RV64.CoreEvalTapCheckRuns
import BtcLean.Impl.ISA.RV64.CoreEvalUnary

/-!
  # OP_CHECKSIGADD in a tapscript on RV64

  The handler reads the middle operand as a number before the signature
  check, as the reference does. The proof first adds the execution data to
  the blocks that may change, since EvalChecksig charges the budget there.
  Inside, it restarts the state for the number, and again after the call for
  the three removals and the push of the sum.

  Checked claims:
  * `tapSigAddRun`: OP_CHECKSIGADD has the contract that the loop asks for in
    a tapscript call whose checker objects are `TapSigning`. It charges five
    requests, for the push of the sum.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script (Context ExecState Opcode CheckContext)
open BtcLean.Script.Interpreter (checkSignature readNumber)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow}
variable {c : Context} {s : ExecState} {front : List StackRow} {sig num key : StackRow}
variable {P : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {encode : Point → Vector UInt8 64}

/-- A stack with three elements or fewer. -/
private theorem three_rows (rows : List StackRow) :
    rows.length ≤ 2 ∨ ∃ front a b c, rows = front ++ [a] ++ [b] ++ [c] := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, c, rfl⟩
  · exact .inl (by simp)
  rcases two_rows front with few | ⟨front, a, b, rfl⟩
  · exact .inl (by simp; omega)
  · exact .inr ⟨front, a, b, c, rfl⟩

/-- The reference CHECKSIGADD with fewer than three operands. -/
private theorem sigAdd_short (tap : c.sigVersion = .tapscript) (few : rows.length ≤ 2)
    (stack : s.stack = stackItems rows) :
    Script.Interpreter.checkSigAdd c s = .error .invalidStackOperation := by
  unfold Script.Interpreter.checkSigAdd
  rw [ite_eq_right (by simp [tap]), stack]
  match rows, few with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

/-- The number is read before the check. -/
private theorem sigAdd_read (tap : c.sigVersion = .tapscript)
    (stack : s.stack = key.bytes :: num.bytes :: sig.bytes :: stackItems front)
    (numbers : Script.Interpreter.checkSigAdd c s ≠ .error .invalidNumber) :
    readNumber num.bytes ≠ .error .invalidNumber := fun bad => numbers (by
  unfold Script.Interpreter.checkSigAdd
  rw [ite_eq_right (by simp [tap]), stack]
  simp [bad, bind, Except.bind])

/-- The reference CHECKSIGADD with three operands and a good number. -/
private theorem sigAdd_three {v : Int} (tap : c.sigVersion = .tapscript)
    (stack : s.stack = key.bytes :: num.bytes :: sig.bytes :: stackItems front)
    (read : readNumber num.bytes = .ok v) :
    Script.Interpreter.checkSigAdd c s =
      match checkSignature c s sig.bytes key.bytes with
      | .ok (bit, s') =>
        .ok { s' with
          stack := Script.ScriptNum.encode (v + if bit then 1 else 0) :: stackItems front }
      | .error e => .error e := by
  unfold Script.Interpreter.checkSigAdd
  rw [ite_eq_right (by simp [tap]), stack]
  simp only [read, bind, Except.bind]
  cases checkSignature c s sig.bytes key.bytes with
  | ok r => rfl
  | error e => rfl

/-- The header `i` places above the first one. -/
private theorem header_at (i j : Nat) : out + word i + word j = out + word (i + j) := by
  rw [BitVec.add_assoc]
  exact congrArg (out + ·) (X86.Counts.add i j)

/-- The handler up to the return of EvalChecksig: the number is read into
the frame, then the signature is checked. -/
private theorem sigAddOperands {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64}
    {u : State} {post : State → Prop} {v₀ : Int}
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (front ++ [sig] ++ [num] ++ [key]) [])
    (site : EvalSite E (evalEntry + 2572) u) (few : front.length ≤ 3999997)
    (number : Script.ScriptNum.read false 4 num.bytes = some v₀)
    (next : ∀ v returned, v.pc = evalEntry + 5724 → EvalHold E v.regs → v.regs 20 = third →
      v.regs 10 = (if returned then 1 else 0) →
      readLE v.mem (E.sp + 288#64) 8 = BitVec.ofInt 64 v₀ →
      (∀ e, checkSignature c s sig.bytes key.bytes = .error e →
        returned = false ∧ readLE v.mem E.err 4 = word (Spend.statusCode e).toNat) →
      (∀ bit s', checkSignature c s sig.bytes key.bytes = .ok (bit, s') →
        returned = true ∧ readLE v.mem (E.sp + 203#64) 1 = (if bit then 1#64 else 0#64) ∧
        s' = { s with
          validationWeight := X86.TapCheckSig.budgetAfter sig.bytes s.validationWeight }) →
      ExecHeld start v.mem E.exec E.single
        { s with
          validationWeight := X86.TapCheckSig.budgetAfter sig.bytes s.validationWeight } →
      Stage H S base start E mine k v.mem n old room last out cap
        (front ++ [sig] ++ [num] ++ [key]) [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := around.fixed
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have fixed0 := h.fixed fixed
  have h0 := h.restart
  obtain ⟨news, trail, listed⟩ := h.trail
  have room' := fixed.frame.room fixed.ses
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have size : (front ++ [sig] ++ [num] ++ [key]).length = front.length + 3 := by simp
  have ended : readLE u.mem (E.vec + 8#64) 8 = out + word (24 * (front.length + 3)) := by
    rw [h.stack.last, size]
  obtain ⟨t, path, pcT, memT, holdT, r20T, linkT, x10, x11, x12, x13, x8⟩ := sigAddEnter
    (fixed.linked.work fixed.ses h.work) room' site.hold tap3 readVec fixed.vecEven
    h.stack.first ended rfl (by omega) (fixed.third.now h.work) fixed.third.read
    (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← site.pc] at path
  refine .code path ?_
  obtain ⟨pcU, rT, mT⟩ := t
  dsimp only at *
  subst memT
  have from_ : rT 11 = out + word (24 * (front.length + 1)) := by
    rw [x11, header_at, Nat.mul_succ]
  refine h0.numberCall (vals := [(8, out + word (24 * front.length)), (20, third)])
    around.services.helpers fixed0 pcT linkT (by decide) (o := 288#64) (by decide) (by decide)
    (by decide) x10 (i := front.length + 1) (limit := 4) (v := v₀) (by simp) from_ x12 x13
    (by decide) holdT (by simp [Regs, x8, r20T])
    (by intro v mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [saved]) (by simpa using number)
    fun w pcW holdW regsW slotN _ stage0 => ?_
  obtain ⟨pc, r, m⟩ := w
  dsimp only at *
  subst pcW
  have endedW : readLE m (E.vec + 8#64) 8 = out + word (24 * (front.length + 3)) := by
    have last := stage0.stack.last
    rw [size] at last
    exact last
  obtain ⟨t, path, keep, holdC, r20C, pcC, linkC, y10, y11, y14, y15, y16, y17, errAt,
    outAt⟩ := sigAddCall (r := r) (fixed0.linked.work fixed0.ses stage0.work) room' holdW
    stage0.cells readVec fixed.vecEven stage0.stack.first endedW rfl (by omega)
    (regsW (8, _) (by simp))
  refine .code path ?_
  have stage1 := stage0.changes fixed0 keep (by decide) (by decide)
  obtain ⟨more, trailT, -⟩ := stage1.trail
  have heldT := held_after exec tap3 h.work trailT.keeps held
  have stage := Stage.resume trail (fun b mem => .inr (listed b mem)) stage1
  have slotT : readLE t.mem (E.sp + 288#64) 8 = BitVec.ofInt 64 v₀ := by
    refine (keep.read (Clear.apart (r := (E.sp + 288#64, 8)) (List.forall_mem_map.mpr
      fun o mem => SlotsApart.spots (s := (288#64, 8)) ?_))).trans slotN
    exact (show ∀ o ∈ sigAddSlots, SlotsApart o (288#64, 8) by decide) o mem
  refine Stage.tapCheck around exec tap objects heldT weight stage (i := front.length)
    (j := front.length + 2) (second := sig) (row := key) (by simp) (by simp) (by simp)
    (by simp) (.inr rfl) (by decide) pcC holdC.all.1 linkC y10 (y11.trans (header_at _ _))
    y14 y15 y16 y17 errAt outAt fun z returned siteZ al keepZ errs oks heldZ stageZ => ?_
  exact next z returned siteZ.pc (holdC.back siteZ)
    ((siteZ.kept 20 (by simp [saved])).trans (r20C.trans ((regsW (20, third) (by simp)))))
    al
    ((tap_frame fixed exec tap3 (by decide) (by decide) (by decide) stage.work keepZ).trans slotT)
    errs oks heldZ stageZ

/-- The sum as a word. -/
private theorem sum_word (bit : Bool) (v₀ : Int) :
    (if bit then 1#64 else 0#64) + BitVec.ofInt 64 v₀ =
      BitVec.ofInt 64 (v₀ + if bit then 1 else 0) := by
  cases bit
  · simp
  · simp only [ite_true, BitVec.ofInt_add]
    exact BitVec.add_comm _ _

/-- The handler after the return of EvalChecksig: the three removals and the
push of the sum, or the failure. -/
private theorem sigAddAfter {returned : Bool} {v₀ : Int} {code : Nat} {v : State}
    {post : State → Prop}
    (numeric : Numeric p H S base) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + (5 + wide (front ++ [sig] ++ [num] ++ [key]).length))
      v.mem n old room last out cap (front ++ [sig] ++ [num] ++ [key]) [])
    (pcV : v.pc = evalEntry + 5724) (hold : EvalHold E v.regs) (r20 : v.regs 20 = third)
    (answer : v.regs 10 = if returned then 1 else 0)
    (numAt : readLE v.mem (E.sp + 288#64) 8 = BitVec.ofInt 64 v₀) (small : v₀.natAbs < 2 ^ 31)
    (few : front.length ≤ 3999997)
    (good : returned = true → ∃ bit : Bool,
      readLE v.mem (E.sp + 203#64) 1 = (if bit then 1#64 else 0#64) ∧
      Checking p H lib post S base start E mine k n
        (Script.ScriptNum.encode (v₀ + if bit then 1 else 0) :: stackItems front))
    (bad : returned = false → readLE v.mem E.err 4 = word code ∧
      Failing p H lib post S base start E mine k code) :
    Served p lib post v := by
  have room' := fixed.frame.room fixed.ses
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := h.cells _ mem
  obtain ⟨tr, path, rest⟩ := sigAddReturned (returned := returned) (r := v.regs)
    (altLo := E.altFirst) (altHi := E.altLast) (fixed.linked.work fixed.ses h.work) room' hold
    answer (cell 336#64 8 _ (by simp [EvalCall.cells])) (cell 344#64 8 _ (by simp [EvalCall.cells]))
  rw [← pcV] at path
  refine .code path ?_
  cases returned
  · obtain ⟨status, failing⟩ := bad rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    have same : tr.mem = v.mem := rest.2.2.2.2.2
    exact failing tr v.regs n old room last out cap _ hold (same.symm ▸ rest) (same.symm ▸ status)
      (same.symm ▸ h.fewer)
  obtain ⟨bit, bitAt, checking⟩ := good rfl
  simp only [↓reduceIte] at rest
  obtain ⟨pcT, linkT, x10, holdT, r20T, same⟩ := rest
  rw [← same] at h bitAt numAt
  refine h.popCallWith (rows := front ++ [sig] ++ [num]) (row := key) (vals := [(20, third)])
    fixed pcT linkT (by decide) x10 holdT (by simp [Regs, r20T, r20]) (by decide)
    (by simp) fun v1 pc1 hold1 regs1 quiet1 stage1 => ?_
  obtain ⟨pc, r, m1⟩ := v1
  dsimp only at *
  subst pc1
  obtain ⟨t2, path, pc2, link2, x10, hold2, r20', same2⟩ := sigAddPop (o := 5738)
    (fixed.linked.work fixed.ses stage1.work) hold1 (by simp)
  refine .code path ?_
  rw [← same2] at stage1
  refine stage1.popCallWith (rows := front ++ [sig]) (row := num) (vals := [(20, third)])
    fixed pc2 link2 (by decide) x10 hold2 (by simp [Regs, r20', regs1 (20, third)])
    (by simp [saved]) (by simp) fun v2 pc2 hold2 regs2 quiet2 stage2 => ?_
  obtain ⟨pc, r, m2⟩ := v2
  dsimp only at *
  subst pc2
  obtain ⟨t3, path, pc3, link3, x10, hold3, r20'', same3⟩ := sigAddPop (o := 5744)
    (fixed.linked.work fixed.ses stage2.work) hold2 (by simp)
  refine .code path ?_
  rw [← same3] at stage2
  refine stage2.popCallWith (rows := front) (row := sig) (vals := [(20, third)])
    fixed pc3 link3 (by decide) x10 hold3 (by simp [Regs, r20'', regs2 (20, third)])
    (by simp [saved]) (by simp) fun v3 pc3 hold3 regs3 quiet3 stage3 => ?_
  obtain ⟨pc, r, m3⟩ := v3
  dsimp only at *
  subst pc3
  have quiet (o : Word) (i : Nat) (q : Quiet helperPopSlots o i) :
      readLE m3 (E.sp + o) i = readLE tr.mem (E.sp + o) i := by
    refine (quiet3.1 o i q).trans ?_
    rw [same3]
    refine (quiet2.1 o i q).trans ?_
    rw [same2]
    exact quiet1.1 o i q
  obtain ⟨y, path, g, call, to_, from_, push⟩ := sigAddSerialize
    (fixed.linked.work fixed.ses stage3.work) room' hold3 (regs3 (20, third) (by simp))
    ((quiet 203#64 1 (by decide)).trans bitAt) ((quiet 288#64 8 (by decide)).trans numAt)
  refine .code path ((call.mem.symm ▸ stage3.readyNumber (by simp; omega)).pushNumber numeric fixed
    (by decide) (by decide) (by decide) call (by decide) to_ (from_.trans (sum_word bit v₀)) ?_
    (by omega) push
    fun w out' cap' row pcW fin sameRow _ stageW => ?_)
  · cases bit <;> simp <;> omega
  · refine Checking.counted fixed stageW ⟨pcW, fin.1⟩ fin.2 ?_
    rw [stackItems_snoc, sameRow]
    exact checking

/-- OP_CHECKSIGADD in a tapscript. The handler needs five requests for the
sum on the stack. -/
theorem tapSigAddRun {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64}
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode) :
    OpcodeRun p H lib S base start E c mine 5 0xba := by
  intro k data next s L u post at_ numbers done
  obtain ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ := L
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right fun cond => absurd cond (by decide)
  have between := at_.between
  have items := between.items
  have payload : last = data := at_.payload
  subst payload
  have handled : Spend.handle c 0xba last next s = Script.Interpreter.checkSigAdd c s := by
    rw [Spend.handle, ite_eq_left live]
    rfl
  rw [handled] at done numbers
  have fixed := around.fixed
  have exec := at_.exec
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have weight := at_.budget tap3
  have heldS := between.held tap3
  have site := at_.site
  rw [show target 0xba = evalEntry + 2572 by decide] at site
  have few := at_.few
  rw [← items, stackItems_length] at few
  rcases three_rows rows with short | ⟨front, sig, num, key, rfl⟩
  · rw [sigAdd_short tap short items.symm] at done
    have h0 := between.stage.restart
    have fixed0 := between.stage.fixed fixed.during
    have room' := fixed0.frame.room fixed0.ses
    have readVec : Span p.readable E.vec 24 :=
      span_part fixed0.ses.read fixed0.inside ⟨_, fixed0.ses.last⟩
    have failing : Failing p H lib post S base u.mem ((E.during s ⟨old, room, last, out, cap,
        rows, altOut, altCap, altRows⟩).owning (stageBlocks old room out cap rows []))
        (stackBlocks altOut altCap altRows ++ mine) k 17 := by
      intro v r n' old' room' last' out' cap' rows' hold failed status stage
      exact done v r { s with stack := stackItems rows', opCount := n' }
        (Layout.main ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ old' room'
          last' out' cap' rows') hold (FailedAt.exit failed) status
        (between.resume (z := E.cursor) fixed exec rfl stage)
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, failed⟩ := sigAddShort (fixed0.linked.work fixed0.ses h0.work) room' hold
      tap3 readVec fixed.vecEven h0.stack.first h0.stack.last short
      (fixed0.third.now h0.work) fixed0.third.read
      (h0.cells (336#64, 8, ((E.during s ⟨old, room, last, out, cap, rows, altOut, altCap,
        altRows⟩).owning (stageBlocks old room out cap rows [])).altFirst)
        (by simp [EvalCall.cells]))
      (h0.cells (344#64, 8, ((E.during s ⟨old, room, last, out, cap, rows, altOut, altCap,
        altRows⟩).owning (stageBlocks old room out cap rows [])).altLast)
        (by simp [EvalCall.cells])) fixed0.errSome (err_write fixed0)
    exact .code path (failing.next fixed0 h0 hold failed (by decide))
  · have stack := items
    rw [stackItems_snoc, stackItems_snoc, stackItems_snoc] at stack
    obtain ⟨v₀, readN, okN, smallN⟩ := read_operand (sigAdd_read tap stack.symm numbers)
    rw [sigAdd_three tap stack.symm okN] at done
    simp only [List.length_append, List.length_singleton] at few
    have own1 : ∀ b ∈ [(E.exec, E.execSize)], b ∈ (E.during s
        ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
          altRows⟩).blocks := by
      intro b mem
      rw [List.mem_singleton.mp mem]
      exact exec.listed
    have fixed1 := between.stage.fixedWith fixed.during own1
    have h1 := between.stage.restartWith [(E.exec, E.execSize)]
    have around1 := around.owning fixed1
    have exec1 : EvalExec S ((E.during s
        ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
          altRows⟩).owning
        ([(E.exec, E.execSize)] ++
          stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [])) :=
      ⟨exec.inside, exec.apart, exec.vec, List.mem_append_left _ List.mem_cons_self, exec.err,
        exec.even⟩
    have objects1 := objects.restart (E' := (E.during s
        ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
          altRows⟩).owning
        ([(E.exec, E.execSize)] ++
          stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
      heldS rfl rfl rfl
    refine sigAddOperands around1 exec1 tap objects1 (ExecHeld.self heldS) weight h1
      ⟨site.pc, site.hold⟩ (by omega) readN ?_
    intro v returned pcV holdV r20V al numV errs oks heldV stageV
    obtain ⟨news, trailV, ownV⟩ := stageV.trail
    have fixed2 := stageV.fixed fixed1
    have h2 := stageV.restart
    have later (w : Memory) {n' old' room' last' out' cap' rows'}
        (stageW : Stage H S base v.mem (((E.during s
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩).owning
          ([(E.exec, E.execSize)] ++
            stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [])
          ).owning (stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
          (stackBlocks altOut altCap altRows ++ mine) k w n' old' room' last' out' cap' rows' []) :
        Stage H S base u.mem (((E.at_ E.cursor).during s
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩).owning
          ([(E.exec, E.execSize)] ++
            stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
          (stackBlocks altOut altCap altRows ++ mine) k w n' old' room' last' out' cap' rows' [] ∧
        ExecHeld start w E.exec E.single
          { s with
            validationWeight := X86.TapCheckSig.budgetAfter sig.bytes s.validationWeight } :=
        by
      obtain ⟨_, trailW, -⟩ := stageW.trail
      exact ⟨Stage.resume trailV (fun b mem => .inr (ownV b mem)) stageW,
        ExecHeld.rebase (held_after exec tap3 stageV.work trailW.keeps heldV) heldS⟩
    have own : ∀ b ∈ [(E.exec, E.execSize)] ++
        stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [],
        b ∈ stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [] ∨
          b = (E.exec, E.execSize) := by
      intro b mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inr (List.mem_singleton.mp mem)
      · exact .inl mem
    have finish (stack : List (List UInt8))
        (next : Handled p H lib post S base start E mine k (.ok { s with
          stack := stack
          validationWeight := X86.TapCheckSig.budgetAfter sig.bytes s.validationWeight })) :
        Checking p H lib post S base v.mem (((E.during s
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩).owning
          ([(E.exec, E.execSize)] ++
            stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [])
          ).owning (stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
          (stackBlocks altOut altCap altRows ++ mine) k s.opCount stack := by
      intro w old' room' last' out' cap' rows' siteW r25 r26 r20 r12 itemsW stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      have joined := between.resumeWith (z := E.cursor)
        (weight := X86.TapCheckSig.budgetAfter sig.bytes s.validationWeight) fixed exec itemsW
        own stageU fun _ => heldW
      exact next w (Layout.main
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩
          old' room' last' out' cap' rows')
        ⟨siteW.pc, siteW.hold⟩ r25 r26 r20 r12 joined
    have fail (e : Script.ScriptError)
        (next : Handled p H lib post S base start E mine k (.error e)) :
        Failing p H lib post S base v.mem (((E.during s
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩).owning
          ([(E.exec, E.execSize)] ++
            stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [])
          ).owning (stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
          (stackBlocks altOut altCap altRows ++ mine) k (Spend.statusCode e).toNat := by
      intro w r n' old' room' last' out' cap' rows' hold failed status stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      exact next w r { s with
          stack := stackItems rows'
          opCount := n'
          validationWeight := X86.TapCheckSig.budgetAfter sig.bytes s.validationWeight }
        (Layout.main ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut,
          altCap, altRows⟩ old' room' last' out' cap' rows') hold (FailedAt.exit failed) status
        (between.resumeWith (z := E.cursor) fixed exec rfl own stageU fun _ => heldW)
    cases result : checkSignature c s sig.bytes key.bytes with
    | error e =>
      rw [result] at done
      obtain ⟨failed, status⟩ := errs e result
      exact sigAddAfter (code := (Spend.statusCode e).toNat) around.services.numeric fixed2 h2
        pcV holdV r20V al numV smallN (by omega)
        (fun yes => absurd (failed.symm.trans yes) (by decide)) fun _ => ⟨status, fail e done⟩
    | ok pair' =>
      obtain ⟨bit, s'⟩ := pair'
      rw [result] at done
      obtain ⟨returned_, byte, eq⟩ := oks bit s' result
      subst eq
      exact sigAddAfter (code := 0) around.services.numeric fixed2 h2 pcV holdV r20V al numV
        smallN (by omega) (fun _ => ⟨bit, byte, finish _ done⟩)
        fun no => absurd (returned_.symm.trans no) (by decide)

end BtcLean.Impl.ISA.RV64.CoreEval
