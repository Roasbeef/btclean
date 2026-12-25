import BtcLean.Impl.ISA.X86.InterpreterHelperNumberCall
import BtcLean.Impl.ISA.X86.InterpreterNumberRun
import BtcLean.Impl.ISA.X86.InterpreterPopCall
import BtcLean.Impl.ISA.X86.InterpreterSigAddCode
import BtcLean.Impl.ISA.X86.InterpreterTapCheckRuns
import BtcLean.Impl.ISA.X86.InterpreterUnary

/-!
  # OP_CHECKSIGADD in a tapscript on x86-64

  The handler reads the middle operand as a number before the signature
  check, as the reference does. The proof first adds the execution data to
  the blocks that may change, since EvalChecksig charges the budget there.
  Inside, it restarts the state for the number and for the call, and again
  after the call for the three removals and the push of the sum.

  Checked claims:
  * `Stage.popQuiet`: a call of popstack also keeps the slots of the frame
    that the call does not use.
  * `three_rows`: a stack has at most two elements or ends in three.
  * `tapSigAddRun`: OP_CHECKSIGADD has the contract that the loop asks for in
    a tapscript call whose checker objects are `TapSigning`. It charges five
    requests, for the push of the sum.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode SpendContext)
open BtcLean.Script.Interpreter (checkSignature readNumber)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {g : Nat → Word} {w : State} {post : State → Prop}

/-- The call removes the top element and keeps the quiet slots of the
frame. -/
theorem Stage.popQuiet (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) [])
    (call : Calling E.sp fs g m coreAMD64PopStackBase back w) (arg : w.regs 7 = E.vec)
    (df : w.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite E.sp fs g back v →
      (∀ o i, Quiet popSlots o i → readLE v.mem (E.sp + o) i = readLE m (E.sp + o) i) →
      Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v) :
    Served p lib post w := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have linked := link_changes call
  have early (o : Word) (i : Nat) (quiet : Quiet popSlots o i) :
      readLE w.mem (E.sp + o) i = readLE m (E.sp + o) i :=
    linked.read (Clear.apart (r := (E.sp + o, i))
      (List.forall_mem_singleton.mpr (quiet.2 _ List.mem_cons_self).spots))
  have stage := h.changes fixed linked (by decide) (by decide)
  have linkedW := fixed.linked.work fixed.ses stage.work
  obtain ⟨header, end_, few, source, away, short⟩ := stage.top fixed
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  refine stage.popped (os := popSlots) (g := g) (back := back)
    (Q := fun t => t.pc = back ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      ∀ j ∈ calleeSaved, t.regs j = g j) fixed df user (by decide) (by decide) ?_ ?_ ?_
  · obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
    obtain ⟨pcE, tls, mem, topW, kept⟩ := call
    dsimp only at *
    subst pcE tls
    rw [linkSlot_eq] at topW
    have := popBody (f := fW) (fs := fsW) (back := back) (guard := E.guard) linkedW
      room' topW arg user linkAt
      ((fixed.ses.canary stage.work).trans fixed.guard) fixed.ses.tls
      (fixed.frame.guard fixed.ses) readVec writeVec fixed.apart away
      (fixed.ses.away.mono fixed.inside).reads stage.stack.first end_ rfl few source
      (stage.topVec fixed) header.first header.stop
    obtain ⟨user, t, pathT, keep, ended, tlsT, keptT, rest⟩ := this
    refine ⟨user, t, pathT, t.mem, keep, ended, ?_⟩
    have keptT' (j : Nat) (mem : j ∈ calleeSaved) := (keptT j mem).trans (kept j mem)
    by_cases none : row.ptr = 0
    · rw [ite_eq_left none] at rest ⊢
      exact ⟨⟨rest.1, tlsT, rest.2, keptT'⟩, rfl⟩
    · rw [ite_eq_right none] at rest ⊢
      have linkT := (keep.read (Clear.apart (r := (E.sp + 18446744073709551608#64, 8))
        (List.forall_mem_cons.mpr ⟨((fixed.apart.mono (E.slot 18446744073709551608#64 8
          (by decide))).mono_right (vecEnd E)).symm, List.forall_mem_singleton.mpr
            (SlotsApart.spots (r := (18446744073709551576#64, 32))
              (s := (18446744073709551608#64, 8)) (by decide))⟩))).trans linkAt
      rw [← linkSlot_eq] at linkT
      exact ⟨⟨rest.1, tlsT, (same_store linkT).symm, rest.2.1.trans (linkSlot_eq _).symm, keptT'⟩,
        rest.2.2⟩
  · intro t dfT done quiet stageT
    obtain ⟨pcT, tlsT, topT, keptT⟩ := done
    exact next t ⟨pcT, topT, keptT, tlsT, dfT⟩ (fun o i q => (quiet o i q).trans (early o i q))
      stageT
  · exact fun v site quiet stageV => next v site
      (fun o i q => (quiet o i q).trans (early o i q)) stageV

/-- A stack with three elements or fewer. -/
theorem three_rows (rows : List StackRow) :
    rows.length ≤ 2 ∨ ∃ front a b c, rows = front ++ [a] ++ [b] ++ [c] := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, c, rfl⟩
  · exact .inl (by simp)
  rcases two_rows front with few | ⟨front, a, b, rfl⟩
  · exact .inl (by simp; omega)
  · exact .inr ⟨front, a, b, c, rfl⟩

variable {c : Context} {s : ExecState} {front : List StackRow} {sig num key : StackRow}
variable {P : SchnorrPlaces} {ctx : SpendContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {encode : Point → Vector UInt8 64}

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


/-- A slot apart from a changed one is kept. -/
private theorem kept_slot {o z : Word × Nat} {m heap : Memory}
    (keep : Changes (spots E.sp [z]) m heap) (far : SlotsApart z o) :
    readLE heap (E.sp + o.1) o.2 = readLE m (E.sp + o.1) o.2 :=
  keep.read (Clear.apart (r := (E.sp + o.1, o.2)) (List.forall_mem_singleton.mpr far.spots))

/-- The handler up to the return of EvalChecksig: the number is read into
the frame, then the signature is checked. -/
private theorem sigAddOperands {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64}
    {u : State} {v₀ : Int}
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (front ++ [sig] ++ [num] ++ [key]) [])
    (site : EvalSite fs E (evalEntry + 5483) u)
    (number : Script.ScriptNum.read false 4 num.bytes = some v₀)
    (next : ∀ v returned, v.pc = evalEntry + 20546 → v.regs 4 = E.sp - 32#64 →
      v.regs 5 = E.sp + 1840#64 → v.regs 12 = E.script → v.fsBase = fs →
      v.directionFlag = false →
      (v.regs 0).truncate 8 = (if returned then 1#8 else 0#8) →
      readLE v.mem (E.sp + 264#64) 8 = BitVec.ofInt 64 v₀ →
      (∀ e, checkSignature c s sig.bytes key.bytes = .error e →
        returned = false ∧ readLE v.mem E.err 4 = word (Spend.statusCode e).toNat) →
      (∀ bit s', checkSignature c s sig.bytes key.bytes = .ok (bit, s') →
        returned = true ∧ readLE v.mem (E.sp + 179#64) 1 = (if bit then 1#64 else 0#64) ∧
        s' = { s with
          validationWeight := TapCheckSig.budgetAfter sig.bytes s.validationWeight }) →
      ExecHeld start v.mem E.exec E.single
        { s with validationWeight := TapCheckSig.budgetAfter sig.bytes s.validationWeight } →
      Stage H S base start E mine k v.mem n old room last out cap
        (front ++ [sig] ++ [num] ++ [key]) [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := around.fixed
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have fixed0 := h.fixed fixed
  have h0 := h.restart
  obtain ⟨news, trail, listed⟩ := h.trail
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have size : (front ++ [sig] ++ [num] ++ [key]).length = front.length + 3 := by simp
  have few := h.stack.fits
  have small := h.stack.small
  rw [size] at few
  have last_ := h.stack.last
  rw [size] at last_
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, r7, r6, r2, r1, g3, g5, g12⟩ := sigAddEnter
    (f := f) (fs := fsU) (fixed.linked.work fixed.ses h.work) room' top frame
    ((h.cells (168#64, 4, E.version) (by simp [EvalCall.cells])).trans tap3)
    (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec h.stack.first last_
    (by omega) (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  have h0 := h0.changes fixed0 keep (by decide) (by decide)
  have h0 := h0.changes fixed0 (link_changes call) (by decide) (by decide)
  refine .code path (h0.numberCall around.services.helpers fixed0 call (path.direction.trans df)
    (by decide) (o := 264#64) (i := front.length + 1) (limit := 4) (v := v₀) (by decide)
    (by decide) r7 (by simp) r6 r2 r1 (by decide) (by simpa using number)
    fun w siteW slotN quiet h0 => ?_)
  clear quiet call keep path r7 r6 r2 r1 top df
  have regs := calleeSaved_all.mp siteW.kept
  replace g3 := regs.1.trans g3
  replace g5 := regs.2.1.trans g5
  replace g12 := regs.2.2.1.trans (g12.trans script)
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcW, topW, -, tlsW, dfW⟩ := siteW
  dsimp only at *
  subst pcW tlsW
  obtain ⟨-, t, path, heap, keep, call, r7, r6, r9, a1, a2, a3, a4, r8⟩ := sigAddCall
    (f := f) (fs := fsW) (fixed.linked.work fixed.ses h0.work) room' topW g5 g3
    (h0.cells (160#64, 8, E.vec) (by simp [EvalCall.cells, EvalCall.owning])) readVec
    h0.stack.first (size ▸ h0.stack.last) (by omega)
    (h0.cells (104#64, 4, E.flags) (by simp [EvalCall.cells, EvalCall.owning]))
    (h0.cells (152#64, 8, E.err) (by simp [EvalCall.cells, EvalCall.owning]))
    (h0.cells (72#64, 8, E.checker) (by simp [EvalCall.cells, EvalCall.owning]))
    (h0.cells (80#64, 8, E.exec) (by simp [EvalCall.cells, EvalCall.owning]))
  have h0 := h0.changes fixed0 keep (by decide) (by decide)
  have link : Changes (spots E.sp [(18446744073709551576#64, 8)]) heap t.mem := by
    rw [call.mem, show E.sp - 32#64 - 8 = E.sp + 18446744073709551576#64 by bv_omega]
    exact storeLE_changes
  have h0 := h0.changes fixed0 link (by decide) (by decide)
  replace slotN := (kept_slot (o := (264#64, 8)) link (by decide)).trans
    ((keep.read (Clear.apart (r := (E.sp + 264#64, 8)) (List.forall_mem_map.mpr
      fun o mem => SlotsApart.spots (s := (264#64, 8))
        ((show ∀ o ∈ sigAddSlots, SlotsApart o (264#64, 8) by decide) o mem)))).trans slotN)
  obtain ⟨more, trailT, -⟩ := h0.trail
  have heldT := held_after exec tap3 h.work trailT.keeps held
  have stage := Stage.resume trail (fun b mem => .inr (listed b mem)) h0
  refine .code path (Stage.tapCheck around exec tap objects heldT weight stage
    (i := front.length) (j := front.length + 2) (second := sig) (row := key) (by simp)
    (by simp) (by simp) (by simp) (.inr rfl) (by decide) call (path.direction.trans dfW) r7 r6 r8
    r9 a1 (by rw [a2, tap3]; rfl) a3 a4
    fun v returned siteV al changesV errs oks heldV stageV => ?_)
  have regsV := calleeSaved_all.mp siteV.kept
  exact next v returned siteV.pc siteV.top (regsV.2.1.trans g5) (regsV.2.2.1.trans g12)
    siteV.tls siteV.direction al ((tap_slot fixed exec tap3 changesV (by decide)
      (by decide)).trans slotN) errs oks heldV stageV

/-- The sum as a word. -/
private theorem sum_word (bit : Bool) (v₀ : Int) :
    (if bit then 1#64 else 0#64) + BitVec.ofInt 64 v₀ =
      BitVec.ofInt 64 (v₀ + if bit then 1 else 0) := by
  cases bit
  · simp
  · simp only [ite_true, BitVec.ofInt_add]
    exact BitVec.add_comm _ _

/-- The pops of the handler return in turn. -/
private theorem pop_back : evalEntry + 20572 + 8#64 = evalEntry + 20580 ∧
    evalEntry + 20580 + 8#64 = evalEntry + 20588 := by
  constructor <;> rw [BitVec.add_assoc] <;> rfl

/-- The handler after the return of EvalChecksig: the three removals and the
push of the sum, or the failure. -/
private theorem sigAddAfter {returned : Bool} {v₀ : Int} {code : Nat} {v : State}
    (numeric : Numeric p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 5) v.mem n old room last out cap
      (front ++ [sig] ++ [num] ++ [key]) [])
    (pcV : v.pc = evalEntry + 20546) (top : v.regs 4 = E.sp - 32#64)
    (frame : v.regs 5 = E.sp + 1840#64) (script : v.regs 12 = E.script) (tls : v.fsBase = fs)
    (df : v.directionFlag = false)
    (answer : (v.regs 0).truncate 8 = if returned then 1#8 else 0#8)
    (numAt : readLE v.mem (E.sp + 264#64) 8 = BitVec.ofInt 64 v₀) (small : v₀.natAbs < 2 ^ 31)
    (few : front.length ≤ 1024)
    (good : returned = true → ∃ bit : Bool,
      readLE v.mem (E.sp + 179#64) 1 = (if bit then 1#64 else 0#64) ∧
      Checking p H lib post S base start fs E mine k n
        (Script.ScriptNum.encode (v₀ + if bit then 1 else 0) :: stackItems front))
    (bad : returned = false → readLE v.mem E.err 4 = word code ∧
      Failing p H lib post S base start fs E mine k code) :
    Served p lib post v := by
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m₀, fsV⟩ := v
  dsimp only at *
  subst pcV tls
  obtain ⟨-, t, path, after⟩ := sigAddReturned (returned := returned) (f := f) (fs := fsV)
    (fixed.linked.work fixed.ses h.work) room' top frame answer
    (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]))
    (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells]))
  refine .code path ?_
  cases returned
  · obtain ⟨status, failing⟩ := bad rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at after
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r13, r15, r14, same⟩ := after
    exact failing t n old room last out cap _ ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
      path.direction.trans df⟩ r13 r15 r14 (same ▸ status) (same ▸ h.fewer)
  obtain ⟨bit, bitAt, checking⟩ := good rfl
  simp only [↓reduceIte] at after
  obtain ⟨g, call, r7, g14, g3, g5, g12⟩ := after
  replace g5 := g5.trans frame
  replace g12 := g12.trans script
  refine Stage.popQuiet fixed (rows := front ++ [sig] ++ [num]) (row := key) h call r7
    (path.direction.trans df) (by decide) fun x site quiet1 h => ?_
  obtain ⟨pc, r, f, m1, fsX⟩ := x
  obtain ⟨pcX, topX, keptX, tlsX, df1⟩ := site
  have regs := calleeSaved_all.mp keptX
  dsimp only at *
  subst pcX tlsX
  obtain ⟨-, t, path, g, call, r7, g14', g3', g5', g12'⟩ := sigAddPop (f := f) (fs := fsX)
    (.inl rfl) (fixed.linked.work fixed.ses h.work) room' topX (regs.2.2.2.2.1.trans g14)
  refine .code path (Stage.popQuiet fixed (rows := front ++ [sig]) (row := num) h call r7
    (path.direction.trans df1) (by decide) fun x site quiet2 h => ?_)
  replace g5 := g5'.trans (regs.2.1.trans g5)
  replace g12 := g12'.trans (regs.2.2.1.trans g12)
  clear g3 g3' g14 regs
  obtain ⟨pc, r, f, m2, fsX⟩ := x
  obtain ⟨pcX, topX, keptX, tlsX, df2⟩ := site
  have regs := calleeSaved_all.mp keptX
  dsimp only at *
  rw [pop_back.1] at pcX
  subst pcX tlsX
  obtain ⟨-, t, path, g, call, r7, g14, -, g5', g12'⟩ := sigAddPop (f := f) (fs := fsX)
    (.inr rfl) (fixed.linked.work fixed.ses h.work) room' topX (regs.2.2.2.2.1.trans g14')
  refine .code path (Stage.popQuiet fixed (rows := front) (row := sig) h call r7
    (path.direction.trans df2) (by decide) fun x site quiet3 h => ?_)
  replace g5 := g5'.trans (regs.2.1.trans g5)
  replace g12 := g12'.trans (regs.2.2.1.trans g12)
  clear g14' regs
  obtain ⟨pc, r, f, m3, fsX⟩ := x
  obtain ⟨pcX, topX, keptX, tlsX, df3⟩ := site
  have regs := calleeSaved_all.mp keptX
  dsimp only at *
  rw [pop_back.2] at pcX
  subst pcX tlsX
  have quiet (o : Word) (i : Nat) (q : Quiet popSlots o i) :
      readLE m3 (E.sp + o) i = readLE m₀ (E.sp + o) i :=
    (quiet3 o i q).trans ((quiet2 o i q).trans (quiet1 o i q))
  obtain ⟨-, t, path, g, call, r7, r6, push⟩ := sigAddSerialize (f := f) (fs := fsX) (E := E)
    (fixed.linked.work fixed.ses h.work) room' topX (regs.2.1.trans g5)
    (regs.2.2.1.trans g12) (regs.2.2.2.2.1.trans g14)
    ((quiet 179#64 1 (by decide)).trans bitAt) ((quiet 264#64 8 (by decide)).trans numAt)
  refine .code path (h.pushNumber numeric fixed (by decide) (by decide) call
    (path.direction.trans df3) (by decide) r7 (r6.trans (sum_word bit v₀)) ?_ (by omega) push
    fun w out' cap' row site same _ stage => Checking.pushed fixed checking site same stage)
  cases bit <;> simp <;> omega

/-- OP_CHECKSIGADD in a tapscript. The handler needs five requests for the
sum on the stack. -/
theorem tapSigAddRun {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64}
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode) :
    OpcodeRun p H lib S base start fs E c mine 5 0xba := by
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
  have site : EvalSite fs E (evalEntry + 5483) u := at_.site
  have few := at_.few
  rw [← items, stackItems_length] at few
  rcases three_rows rows with short | ⟨front, sig, num, key, rfl⟩
  · rw [sigAdd_short tap short items.symm] at done
    have h0 := between.stage.restart
    have fixed0 := between.stage.fixed fixed.during
    have room' := fixed0.frame.room fixed0.ses (by decide)
    have linked := fixed0.linked.work fixed0.ses h0.work
    have cell (o : Word) (i : Nat) (w : Word)
        (mem : (o, i, w) ∈ ((E.during s ⟨old, room, last, out, cap, rows, altOut, altCap,
          altRows⟩).owning (stageBlocks old room out cap rows [])).cells) :
        readLE u.mem (E.sp + o) i = w := h0.cells _ mem
    have write := err_write fixed0
    have versionAt : readLE u.mem (E.sp + 168#64) 4 = 3#64 :=
      (cell 168#64 4 E.version (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning])).trans
        tap3
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, heap, keep, failed⟩ := sigAddShort (f := f) (fs := fsV) linked room' top
      frame versionAt (cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during,
        EvalCall.owning])) (span_part fixed0.ses.read fixed0.inside (by decide : 24 < 2 ^ 47))
      h0.stack.first h0.stack.last short
      (cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning]))
      (cell 320#64 8 altOut (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning]))
      (cell 328#64 8 (altOut + word (24 * altRows.length))
        (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning]))
      fixed0.errSome write
    have failing : Failing p H lib post S base m fsV ((E.during s ⟨old, room, last, out, cap,
        rows, altOut, altCap, altRows⟩).owning (stageBlocks old room out cap rows []))
        (stackBlocks altOut altCap altRows ++ mine) k 17 := by
      intro v n' old' room' last' out' cap' rows' siteV r13 r15 r14 status stage
      exact done v _ (Layout.main ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ old'
          room' last' out' cap' rows')
        (.inl ⟨siteV.move rfl rfl, r13⟩) r15 r14 status
        (between.resume (z := E.cursor) fixed exec rfl stage)
    exact .code path (Failing.next (j := 5) failing fixed0 (h0.changes fixed0 keep (by decide)
      (by decide)) (script ▸ failed) (path.direction.trans df) (by decide))
  · have stack := items
    rw [stackItems_snoc, stackItems_snoc, stackItems_snoc] at stack
    obtain ⟨n, readN, okN, smallN⟩ := read_operand (sigAdd_read tap stack.symm numbers)
    rw [sigAdd_three tap stack.symm okN] at done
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
      ⟨exec.inside, exec.apart, exec.vec, List.mem_append_left _ List.mem_cons_self, exec.err⟩
    have objects1 := objects.restart (E' := (E.during s
        ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
          altRows⟩).owning
        ([(E.exec, E.execSize)] ++
          stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
      heldS rfl rfl rfl
    have few' : front.length ≤ 1024 := by
      simp only [List.length_append, List.length_singleton] at few
      omega
    refine sigAddOperands around1 exec1 tap objects1 (ExecHeld.self heldS) weight h1
      (site.move rfl rfl) readN ?_
    intro v returned pcV topV frameV scriptV tlsV dfV al numV errs oks heldV stageV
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
          { s with validationWeight := TapCheckSig.budgetAfter sig.bytes s.validationWeight } :=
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
        (next : Handled p H lib post S base start fs E mine k (.ok { s with
          stack := stack
          validationWeight := TapCheckSig.budgetAfter sig.bytes s.validationWeight })) :
        Checking p H lib post S base v.mem fs (((E.during s
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩).owning
          ([(E.exec, E.execSize)] ++
            stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [])
          ).owning (stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
          (stackBlocks altOut altCap altRows ++ mine) k s.opCount stack := by
      intro w old' room' last' out' cap' rows' siteW r13 r15 r2 itemsW stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      have joined := between.resumeWith (z := E.cursor)
        (weight := TapCheckSig.budgetAfter sig.bytes s.validationWeight) fixed exec itemsW own
        stageU fun _ => heldW
      exact next w (Layout.main
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩
          old' room' last' out' cap' rows')
        (siteW.move rfl rfl) r13 r15 r2 joined
    have fail (e : Script.ScriptError)
        (next : Handled p H lib post S base start fs E mine k (.error e)) :
        Failing p H lib post S base v.mem fs (((E.during s
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩).owning
          ([(E.exec, E.execSize)] ++
            stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) [])
          ).owning (stageBlocks old room out cap (front ++ [sig] ++ [num] ++ [key]) []))
          (stackBlocks altOut altCap altRows ++ mine) k (Spend.statusCode e).toNat := by
      intro w n' old' room' last' out' cap' rows' siteW r13 r15 r14 statusW stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      exact next w _ (Layout.main
          ⟨old, room, last, out, cap, front ++ [sig] ++ [num] ++ [key], altOut, altCap,
            altRows⟩
          old' room' last' out' cap' rows')
        (.inl ⟨(siteW.move rfl rfl), r13⟩) r15 r14 statusW
        (between.resumeWith (z := E.cursor) fixed exec rfl own stageU fun _ => heldW)
    cases result : checkSignature c s sig.bytes key.bytes with
    | error e =>
      rw [result] at done
      obtain ⟨failed, status⟩ := errs e result
      exact sigAddAfter (code := (Spend.statusCode e).toNat) around.services.numeric fixed2 h2
        pcV topV frameV scriptV tlsV dfV al numV smallN few'
        (fun yes => absurd (failed.symm.trans yes) (by decide)) fun _ => ⟨status, fail e done⟩
    | ok pair' =>
      obtain ⟨bit, s'⟩ := pair'
      rw [result] at done
      obtain ⟨returned_, byte, eq⟩ := oks bit s' result
      subst eq
      exact sigAddAfter (code := 0) around.services.numeric fixed2 h2 pcV topV frameV scriptV
        tlsV dfV al numV smallN few' (fun _ => ⟨bit, byte, finish _ done⟩)
        fun no => absurd (returned_.symm.trans no) (by decide)

end BtcLean.Impl.ISA.X86.Interpreter
